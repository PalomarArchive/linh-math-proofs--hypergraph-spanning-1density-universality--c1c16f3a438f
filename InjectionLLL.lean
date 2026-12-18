module

public import Defs
public import PreEmbedDefs
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.Fintype.Perm

/-!
# InjectionLLL: Swap-Bijection Injection LLL and Rooted Connected Counting (Section 4)

Formalizes Lemma 4.1 and the rooted connected sub-hypergraph count needed for Lemma B:
- `falling_factorial_inv_le` (Lemma 4.1(3)): `(n' - ν)! / n'! ≤ (e / n')^ν`.
- `injection_lll_avoid` (Lemma 4.1(1)–(2)): swap-bijection negative dependency on `U ≃ V` and
  asymmetric Lovász Local Lemma yielding a bijection avoiding all bad partial injections.
- `connected_rooted_count` (Section 4.2): Euler-tour DFS encoding showing at most `(4 k Δ)^s`
  2-section connected `s`-edge sub-hypergraphs of `H` contain a fixed vertex `z`.
-/

@[expose] public section

namespace HypergraphSpanning1DensityUniversality

open scoped BigOperators Classical

/-! ## Section 4.1(3): Falling Factorial Upper Bound -/

section FallingFactorial

private lemma one_le_exp_mul_factorial_div_pow (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) ≤ Real.exp (m : ℝ) * (m.factorial : ℝ) / (m : ℝ) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, Nat.factorial_one, pow_one, mul_one, div_one]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hpow_le : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      calc (1 + 1 / (m : ℝ)) ^ m
          ≤ (Real.exp (1 / (m : ℝ))) ^ m := by
            gcongr
            linarith [Real.add_one_le_exp (1 / (m : ℝ))]
        _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp 1 := by rw [mul_one_div_cancel hm_pos.ne']
    have hstep : Real.exp (m : ℝ) * (m.factorial : ℝ) / (m : ℝ) ^ m ≤
        Real.exp ((m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
      have h1 : (1 + 1 / (m : ℝ)) ^ m = (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m := by
        congr 1
        push_cast
        field_simp
      rw [h1, div_pow, div_le_iff₀ (pow_pos hm_pos m)] at hpow_le
      have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hexp : Real.exp ((m + 1 : ℕ) : ℝ) = Real.exp (m : ℝ) * Real.exp 1 := by
        rw [Nat.cast_add, Nat.cast_one, Real.exp_add]
      rw [hfac, hexp, pow_succ]
      rw [div_le_div_iff₀ (pow_pos hm_pos m) (mul_pos (pow_pos hm1_pos m) hm1_pos)]
      have hmul : Real.exp (m : ℝ) * (m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ≤
          Real.exp (m : ℝ) * (m.factorial : ℝ) * (Real.exp 1 * (m : ℝ) ^ m) * ((m + 1 : ℕ) : ℝ) := by
        gcongr
      linarith
    exact ih.trans hstep

private noncomputable def fallingRatio (n' ν : ℕ) : ℝ :=
  Real.exp (ν : ℝ) * (n'.factorial : ℝ) / ((n' - ν).factorial : ℝ) / (n' : ℝ) ^ ν

private lemma fallingRatio_succ {n' ν : ℕ} (hn' : 1 ≤ n') (hν : ν < n') :
    fallingRatio n' (ν + 1) =
      fallingRatio n' ν * (Real.exp 1 * ((n' - ν : ℕ) : ℝ) / (n' : ℝ)) := by
  unfold fallingRatio
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < ((n' - (ν + 1)).factorial : ℝ) := by positivity
  have hsub : n' - ν = (n' - (ν + 1)) + 1 := by omega
  have hfac : ((n' - ν).factorial : ℝ) =
      ((n' - ν : ℕ) : ℝ) * ((n' - (ν + 1)).factorial : ℝ) := by
    conv_lhs => rw [hsub, Nat.factorial_succ]
    rw [← hsub]
    push_cast
    ring
  have hexp : Real.exp ((ν + 1 : ℕ) : ℝ) = Real.exp (ν : ℝ) * Real.exp 1 := by
    rw [Nat.cast_add, Nat.cast_one, Real.exp_add]
  have hsub_ne : ((n' - ν : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n' - ν := by omega
    positivity
  rw [hexp, hfac, pow_succ]
  field_simp

private lemma fallingRatio_nonneg (n' ν : ℕ) : 0 ≤ fallingRatio n' ν := by
  unfold fallingRatio
  positivity

/-- Lemma 4.1(3): Falling factorial upper bound `(n' - ν)! / n'! ≤ (e / n')^ν`. -/
theorem falling_factorial_inv_le {n' ν : ℕ} (hn' : 1 ≤ n') (hν : ν ≤ n') :
    ((n' - ν).factorial : ℝ) / (n'.factorial : ℝ) ≤
      (Real.exp 1 / (n' : ℝ)) ^ ν := by
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by positivity
  have h1 : (1 : ℝ) ≤ fallingRatio n' ν := by
    by_cases hcase : (n' : ℝ) ≤ Real.exp 1 * ((n' - ν : ℕ) : ℝ)
    · have hmono : ∀ j ≤ ν, (1 : ℝ) ≤ fallingRatio n' j := by
        intro j hj
        induction j with
        | zero =>
          simp [fallingRatio, div_self (show (n'.factorial : ℝ) ≠ 0 by positivity)]
        | succ j ih =>
          have hjlt : j < n' := by omega
          have hge : (1 : ℝ) ≤ Real.exp 1 * ((n' - j : ℕ) : ℝ) / (n' : ℝ) := by
            rw [le_div_iff₀ hn'_pos, one_mul]
            have hle : ((n' - ν : ℕ) : ℝ) ≤ ((n' - j : ℕ) : ℝ) := by
              exact_mod_cast (by omega : n' - ν ≤ n' - j)
            exact hcase.trans (mul_le_mul_of_nonneg_left hle (Real.exp_pos 1).le)
          rw [fallingRatio_succ hn' hjlt]
          have hih := ih (by omega)
          nlinarith [fallingRatio_nonneg n' j]
      exact hmono ν le_rfl
    · push Not at hcase
      have hdesc : ∀ d, ν + d ≤ n' → fallingRatio n' (ν + d) ≤ fallingRatio n' ν := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hle
          have hlt : ν + d < n' := by omega
          have hle1 : Real.exp 1 * ((n' - (ν + d) : ℕ) : ℝ) / (n' : ℝ) ≤ 1 := by
            rw [div_le_iff₀ hn'_pos, one_mul]
            have hsub : ((n' - (ν + d) : ℕ) : ℝ) ≤ ((n' - ν : ℕ) : ℝ) := by
              exact_mod_cast (by omega : n' - (ν + d) ≤ n' - ν)
            exact (mul_le_mul_of_nonneg_left hsub (Real.exp_pos 1).le).trans hcase.le
          have hstep : fallingRatio n' (ν + d + 1) ≤ fallingRatio n' (ν + d) := by
            rw [fallingRatio_succ hn' hlt]
            nlinarith [fallingRatio_nonneg n' (ν + d)]
          exact hstep.trans (ih (by omega))
      have hfn : (1 : ℝ) ≤ fallingRatio n' n' := by
        simpa [fallingRatio] using one_le_exp_mul_factorial_div_pow n' hn'
      have hle := hdesc (n' - ν) (by omega)
      rw [Nat.add_sub_of_le hν] at hle
      exact hfn.trans hle
  rw [div_pow, ← Real.exp_nat_mul, mul_one]
  unfold fallingRatio at h1
  rw [div_div] at h1
  have hden : (0 : ℝ) < ((n' - ν).factorial : ℝ) * (n' : ℝ) ^ ν := by positivity
  rw [one_le_div hden] at h1
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (n'.factorial : ℝ)) (pow_pos hn'_pos ν)]
  linarith

end FallingFactorial

/-! ## Section 4.1(1)–(2): Swap-Bijection Negative Dependency and Asymmetric Injection LLL -/

section InjectionLLL

private lemma four_rpow_neg_le_one_sub {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    (4 : ℝ) ^ (-y) ≤ 1 - y := by
  have h1y : 0 < 1 - y := by linarith
  have hlog : -y * Real.log 4 ≤ Real.log (1 - y) := by
    have hconc := strictConcaveOn_log_Ioi.concaveOn
    have hmem1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
    have hmem2 : (1 / 2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
    have hcomb := hconc.2 hmem1 hmem2 (show 0 ≤ 1 - 2 * y by linarith)
      (show 0 ≤ 2 * y by linarith) (by ring : (1 - 2 * y) + 2 * y = 1)
    have harg : (1 - 2 * y) • (1 : ℝ) + (2 * y) • (1 / 2 : ℝ) = 1 - y := by
      simp only [smul_eq_mul]; ring
    rw [harg] at hcomb
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hcomb
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; norm_num
    have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [hloghalf] at hcomb
    rw [hlog4]
    linarith
  calc (4 : ℝ) ^ (-y)
      = Real.exp (Real.log 4 * (-y)) := Real.rpow_def_of_pos (by norm_num) (-y)
    _ = Real.exp (-y * Real.log 4) := by ring_nf
    _ ≤ Real.exp (Real.log (1 - y)) := Real.exp_le_exp.2 hlog
    _ = 1 - y := Real.exp_log h1y

private lemma four_rpow_neg_sum_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1 / 2) :
    (4 : ℝ) ^ (-(∑ j ∈ s, x j)) ≤ ∏ j ∈ s, (1 - x j) := by
  have hsum : (4 : ℝ) ^ (-(∑ j ∈ s, x j)) = ∏ j ∈ s, (4 : ℝ) ^ (-x j) := by
    rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [hsum]
  clear hsum
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact mul_le_mul (four_rpow_neg_le_one_sub (hx0 a) (hx1 a)) ih
      (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by norm_num) _)
      (by linarith [hx1 a])

private def injFibre {n : ℕ} {U V D : Finset (Fin n)} (hD : D ⊆ U)
    (h : { u : Fin n // u ∈ D } ↪ { v : Fin n // v ∈ V }) :
    Finset ({ u : Fin n // u ∈ U } ≃ { v : Fin n // v ∈ V }) :=
  Finset.univ.filter fun φ => ∀ u : { u : Fin n // u ∈ D }, φ ⟨u.1, hD u.2⟩ = h u

private lemma card_injFibre {n : ℕ} {U V D : Finset (Fin n)} (hcard : U.card = V.card)
    (hD : D ⊆ U) (h : { u : Fin n // u ∈ D } ↪ { v : Fin n // v ∈ V }) :
    (injFibre hD h).card = (U.card - D.card).factorial := by
  let R : Finset (Fin n) := Finset.univ.image (fun u : { u : Fin n // u ∈ D } => (h u).1)
  have hR_sub : R ⊆ V := by
    intro v hv
    rcases Finset.mem_image.1 hv with ⟨u, _, rfl⟩
    exact (h u).2
  have hR_card : R.card = D.card := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro u₁ u₂ heq
      exact h.injective (Subtype.ext heq)
  have hrem_card : (U \ D).card = (V \ R).card := by
    rw [Finset.card_sdiff_of_subset hD, Finset.card_sdiff_of_subset hR_sub, hcard, hR_card]
  have h_equiv :
      { φ : { u : Fin n // u ∈ U } ≃ { v : Fin n // v ∈ V } // φ ∈ injFibre hD h } ≃
      ({ u : Fin n // u ∈ U \ D } ≃ { v : Fin n // v ∈ V \ R }) :=
    { toFun := fun ⟨φ, hφ⟩ =>
        have hφ' : ∀ u : { u : Fin n // u ∈ D }, φ ⟨u.1, hD u.2⟩ = h u :=
          (Finset.mem_filter.1 hφ).2
        have hmaps : ∀ u : { u : Fin n // u ∈ U \ D },
            (φ ⟨u.1, (Finset.mem_sdiff.1 u.2).1⟩).1 ∈ V \ R := by
          intro u
          refine Finset.mem_sdiff.2 ⟨(φ _).2, fun hmem => ?_⟩
          rcases Finset.mem_image.1 hmem with ⟨u₀, _, heq⟩
          have hsub : φ ⟨u₀.1, hD u₀.2⟩ = φ ⟨u.1, (Finset.mem_sdiff.1 u.2).1⟩ := by
            rw [hφ' u₀]
            exact Subtype.ext heq
          have hu_eq := congrArg Subtype.val (φ.injective hsub)
          exact (Finset.mem_sdiff.1 u.2).2 (hu_eq ▸ u₀.2)
        Equiv.ofBijective
          (fun u => ⟨(φ ⟨u.1, (Finset.mem_sdiff.1 u.2).1⟩).1, hmaps u⟩)
          ((Fintype.bijective_iff_injective_and_card _).2 ⟨
            fun u₁ u₂ heq => by
              have hval := congrArg Subtype.val heq
              have h1 := φ.injective (Subtype.ext hval)
              exact Subtype.ext (Subtype.mk.inj h1),
            by simpa only [Fintype.card_coe] using hrem_card⟩)
      invFun := fun ψ =>
        let f : { u : Fin n // u ∈ U } → { v : Fin n // v ∈ V } := fun u =>
          if hu : u.1 ∈ D then h ⟨u.1, hu⟩
          else ⟨(ψ ⟨u.1, Finset.mem_sdiff.2 ⟨u.2, hu⟩⟩).1,
            (Finset.mem_sdiff.1 (ψ ⟨u.1, Finset.mem_sdiff.2 ⟨u.2, hu⟩⟩).2).1⟩
        have hf_inj : Function.Injective f := by
          intro u₁ u₂ heq
          by_cases h1 : u₁.1 ∈ D <;> by_cases h2 : u₂.1 ∈ D
          · simp only [f, h1, h2, ↓reduceDIte] at heq
            exact Subtype.ext (Subtype.mk.inj (h.injective heq))
          · exfalso
            simp only [f, h1, h2, ↓reduceDIte] at heq
            have hmemR : (ψ ⟨u₂.1, Finset.mem_sdiff.2 ⟨u₂.2, h2⟩⟩).1 ∈ R := by
              rw [← congrArg Subtype.val heq]
              exact Finset.mem_image.2 ⟨⟨u₁.1, h1⟩, Finset.mem_univ _, rfl⟩
            exact (Finset.mem_sdiff.1 (ψ ⟨u₂.1, Finset.mem_sdiff.2 ⟨u₂.2, h2⟩⟩).2).2 hmemR
          · exfalso
            simp only [f, h1, h2, ↓reduceDIte] at heq
            have hmemR : (ψ ⟨u₁.1, Finset.mem_sdiff.2 ⟨u₁.2, h1⟩⟩).1 ∈ R := by
              rw [congrArg Subtype.val heq]
              exact Finset.mem_image.2 ⟨⟨u₂.1, h2⟩, Finset.mem_univ _, rfl⟩
            exact (Finset.mem_sdiff.1 (ψ ⟨u₁.1, Finset.mem_sdiff.2 ⟨u₁.2, h1⟩⟩).2).2 hmemR
          · simp only [f, h1, h2, ↓reduceDIte] at heq
            have hval := congrArg Subtype.val heq
            exact Subtype.ext (Subtype.mk.inj (ψ.injective (Subtype.ext hval)))
        have hf_bij : Function.Bijective f :=
          (Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, by simp [hcard]⟩
        ⟨Equiv.ofBijective f hf_bij, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u => by
          change f ⟨u.1, hD u.2⟩ = h u
          simp [f, u.2]⟩⟩
      left_inv := fun ⟨φ, hφ⟩ => by
        apply Subtype.ext
        apply Equiv.ext
        intro u
        apply Subtype.ext
        dsimp only
        simp only [Equiv.ofBijective_apply]
        split_ifs with hu
        · exact congrArg Subtype.val ((Finset.mem_filter.1 hφ).2 ⟨u.1, hu⟩).symm
        · rfl
      right_inv := fun ψ => by
        apply Equiv.ext
        intro u
        apply Subtype.ext
        have hu : u.1 ∉ D := (Finset.mem_sdiff.1 u.2).2
        dsimp only
        simp only [Equiv.ofBijective_apply, hu, ↓reduceDIte] }
  have h1 : (injFibre hD h).card = Fintype.card ({ u : Fin n // u ∈ U \ D } ≃ { v : Fin n // v ∈ V \ R }) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr h_equiv
  rw [h1]
  let e0 : { u : Fin n // u ∈ U \ D } ≃ { v : Fin n // v ∈ V \ R } :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hrem_card)
  have h2 : Fintype.card ({ u : Fin n // u ∈ U \ D } ≃ { v : Fin n // v ∈ V \ R }) =
      Fintype.card (Equiv.Perm { u : Fin n // u ∈ U \ D }) :=
    Fintype.card_congr
      { toFun := fun ψ => ψ.trans e0.symm
        invFun := fun σ => σ.trans e0
        left_inv := fun ψ => by ext x; simp
        right_inv := fun σ => by ext x; simp }
  rw [h2, Fintype.card_perm, Fintype.card_coe, Finset.card_sdiff_of_subset hD]

private lemma card_swap_bijection_le {n : ℕ} {U V : Finset (Fin n)} (hcard : U.card = V.card)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (dom : ι → Finset (Fin n)) (val : ι → (Fin n → Fin n))
    (hdom_sub : ∀ i, dom i ⊆ U)
    (hval_inj : ∀ i, Set.InjOn (val i) (dom i : Set (Fin n)))
    (hval_sub : ∀ i, (dom i).image (val i) ⊆ V)
    (i : ι) (S : Finset ι)
    (hS : ∀ j ∈ S, Disjoint (dom i) (dom j) ∧
      Disjoint ((dom i).image (val i)) ((dom j).image (val j)))
    (h : { u : Fin n // u ∈ dom i } ↪ { v : Fin n // v ∈ V }) :
    let Ω := { u : Fin n // u ∈ U } ≃ { v : Fin n // v ∈ V }
    let badEvent := fun j : ι =>
      (Finset.univ : Finset Ω).filter fun φ => ∀ u : { u : Fin n // u ∈ U }, u.1 ∈ dom j → (φ u).1 = val j u.1
    let avoidEvent := (Finset.univ : Finset Ω).filter fun φ => ∀ j ∈ S, φ ∉ badEvent j
    (badEvent i ∩ avoidEvent).card ≤ (injFibre (hdom_sub i) h ∩ avoidEvent).card := by
  intro Ω badEvent avoidEvent
  let R₀ : Finset (Fin n) := (dom i).image (val i)
  let R₁ : Finset (Fin n) := Finset.univ.image (fun u : { u : Fin n // u ∈ dom i } => (h u).1)
  have hR₀_sub : R₀ ⊆ V := hval_sub i
  have hR₁_sub : R₁ ⊆ V := by
    intro v hv
    rcases Finset.mem_image.1 hv with ⟨u, _, rfl⟩
    exact (h u).2
  have hR₀_card : R₀.card = (dom i).card :=
    Finset.card_image_of_injOn (hval_inj i)
  have hR₁_card : R₁.card = (dom i).card := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro u₁ u₂ heq; exact h.injective (Subtype.ext heq)
  have hdiff_card : (R₁ \ R₀).card = (R₀ \ R₁).card := by
    have h1 := Finset.card_sdiff_add_card_inter R₁ R₀
    have h2 := Finset.card_sdiff_add_card_inter R₀ R₁
    rw [Finset.inter_comm] at h2
    omega
  let τ : { v : Fin n // v ∈ R₁ \ R₀ } ≃ { v : Fin n // v ∈ R₀ \ R₁ } :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hdiff_card)
  let σ : Fin n → Fin n := fun v =>
    if hv : v ∈ R₁ \ R₀ then (τ ⟨v, hv⟩).1 else v
  have hσ_mem : ∀ v ∈ V \ R₀, σ v ∈ V \ R₁ := by
    intro v hv
    rcases Finset.mem_sdiff.1 hv with ⟨hvV, hvR₀⟩
    by_cases hvR₁ : v ∈ R₁
    · have hv_diff : v ∈ R₁ \ R₀ := Finset.mem_sdiff.2 ⟨hvR₁, hvR₀⟩
      have hτ := (τ ⟨v, hv_diff⟩).2
      rcases Finset.mem_sdiff.1 hτ with ⟨hτR₀, hτR₁⟩
      simp only [σ, hv_diff, ↓reduceDIte]
      exact Finset.mem_sdiff.2 ⟨hR₀_sub hτR₀, hτR₁⟩
    · have hv_ndiff : v ∉ R₁ \ R₀ := fun h' => hvR₁ (Finset.mem_sdiff.1 h').1
      simp only [σ, hv_ndiff, ↓reduceDIte]
      exact Finset.mem_sdiff.2 ⟨hvV, hvR₁⟩
  have hσ_inj : ∀ v₁ ∈ V \ R₀, ∀ v₂ ∈ V \ R₀, σ v₁ = σ v₂ → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ heq
    by_cases h1 : v₁ ∈ R₁ \ R₀ <;> by_cases h2 : v₂ ∈ R₁ \ R₀
    · simp only [σ, h1, h2, ↓reduceDIte] at heq
      exact Subtype.mk.inj (τ.injective (Subtype.ext heq))
    · exfalso
      simp only [σ, h1, h2, ↓reduceDIte] at heq
      have hτR₀ : (τ ⟨v₁, h1⟩).1 ∈ R₀ := (Finset.mem_sdiff.1 (τ ⟨v₁, h1⟩).2).1
      rw [heq] at hτR₀
      exact (Finset.mem_sdiff.1 hv₂).2 hτR₀
    · exfalso
      simp only [σ, h1, h2, ↓reduceDIte] at heq
      have hτR₀ : (τ ⟨v₂, h2⟩).1 ∈ R₀ := (Finset.mem_sdiff.1 (τ ⟨v₂, h2⟩).2).1
      rw [← heq] at hτR₀
      exact (Finset.mem_sdiff.1 hv₁).2 hτR₀
    · simp only [σ, h1, h2, ↓reduceDIte] at heq
      exact heq
  have hσ_eq_of_not_mem : ∀ v, σ v ∉ R₀ → σ v = v := by
    intro v hnot
    by_cases hv : v ∈ R₁ \ R₀
    · exfalso
      simp only [σ, hv, ↓reduceDIte] at hnot
      exact hnot (Finset.mem_sdiff.1 (τ ⟨v, hv⟩).2).1
    · simp only [σ, hv, ↓reduceDIte]
  -- Define the map Φ on Ω (well-behaved on badEvent i)
  let mkPhi : ∀ φ : Ω, φ ∈ badEvent i → Ω := fun φ hφ =>
    have hφ' : ∀ u : { u : Fin n // u ∈ U }, u.1 ∈ dom i → (φ u).1 = val i u.1 :=
      (Finset.mem_filter.1 hφ).2
    have houtside : ∀ u : { u : Fin n // u ∈ U }, u.1 ∉ dom i → (φ u).1 ∈ V \ R₀ := by
      intro u hu
      refine Finset.mem_sdiff.2 ⟨(φ u).2, fun hmem => ?_⟩
      rcases Finset.mem_image.1 hmem with ⟨u₀, hu₀, heq⟩
      have hsub : φ ⟨u₀, hdom_sub i hu₀⟩ = φ u := by
        apply Subtype.ext
        rw [hφ' ⟨u₀, hdom_sub i hu₀⟩ hu₀, heq]
      have hu_eq := congrArg Subtype.val (φ.injective hsub)
      exact hu (hu_eq ▸ hu₀)
    let f : { u : Fin n // u ∈ U } → { v : Fin n // v ∈ V } := fun u =>
      if hu : u.1 ∈ dom i then h ⟨u.1, hu⟩
      else ⟨σ (φ u).1, (Finset.mem_sdiff.1 (hσ_mem (φ u).1 (houtside u hu))).1⟩
    have hf_inj : Function.Injective f := by
      intro u₁ u₂ heq
      by_cases h1 : u₁.1 ∈ dom i <;> by_cases h2 : u₂.1 ∈ dom i
      · simp only [f, h1, h2, ↓reduceDIte] at heq
        exact Subtype.ext (Subtype.mk.inj (h.injective heq))
      · exfalso
        simp only [f, h1, h2, ↓reduceDIte] at heq
        have hval : (h ⟨u₁.1, h1⟩).1 = σ (φ u₂).1 := congrArg Subtype.val heq
        have hmemR₁ : σ (φ u₂).1 ∈ R₁ := by
          rw [← hval]
          exact Finset.mem_image.2 ⟨⟨u₁.1, h1⟩, Finset.mem_univ _, rfl⟩
        exact (Finset.mem_sdiff.1 (hσ_mem (φ u₂).1 (houtside u₂ h2))).2 hmemR₁
      · exfalso
        simp only [f, h1, h2, ↓reduceDIte] at heq
        have hval : σ (φ u₁).1 = (h ⟨u₂.1, h2⟩).1 := congrArg Subtype.val heq
        have hmemR₁ : σ (φ u₁).1 ∈ R₁ := by
          rw [hval]
          exact Finset.mem_image.2 ⟨⟨u₂.1, h2⟩, Finset.mem_univ _, rfl⟩
        exact (Finset.mem_sdiff.1 (hσ_mem (φ u₁).1 (houtside u₁ h1))).2 hmemR₁
      · simp only [f, h1, h2, ↓reduceDIte] at heq
        have hval := congrArg Subtype.val heq
        have hφ_eq := hσ_inj _ (houtside u₁ h1) _ (houtside u₂ h2) hval
        exact φ.injective (Subtype.ext hφ_eq)
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, by simp [hcard]⟩)
  let Φ : Ω → Ω := fun φ => if hφ : φ ∈ badEvent i then mkPhi φ hφ else φ
  refine Finset.card_le_card_of_injOn Φ ?_ ?_
  · intro φ hφ_mem
    rcases Finset.mem_inter.1 (Finset.mem_coe.1 hφ_mem) with ⟨hφ_bad, hφ_av⟩
    simp only [Finset.mem_coe, Φ, hφ_bad, ↓reduceDIte]
    refine Finset.mem_inter.2 ⟨?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u => ?_⟩
      change (if hu : u.1 ∈ dom i then h ⟨u.1, hu⟩ else _) = h u
      simp [u.2]
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj hmk_bad => ?_⟩
      have hφ_notj : φ ∉ badEvent j := (Finset.mem_filter.1 hφ_av).2 j hj
      apply hφ_notj
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u hu => ?_⟩
      have hdisj_dom := (hS j hj).1
      have hdisj_img := (hS j hj).2
      have hu_ni : u.1 ∉ dom i := Finset.disjoint_right.1 hdisj_dom hu
      have hmk_eq : (mkPhi φ hφ_bad u).1 = val j u.1 :=
        (Finset.mem_filter.1 hmk_bad).2 u hu
      have hmk_val : (mkPhi φ hφ_bad u).1 = σ (φ u).1 := by
        show (if hu : u.1 ∈ dom i then h ⟨u.1, hu⟩ else ⟨σ (φ u).1, _⟩).1 = σ (φ u).1
        simp only [hu_ni, ↓reduceDIte]
      rw [hmk_val] at hmk_eq
      have hnotR₀ : σ (φ u).1 ∉ R₀ := by
        rw [hmk_eq]
        exact Finset.disjoint_right.1 hdisj_img (Finset.mem_image_of_mem _ hu)
      rw [hσ_eq_of_not_mem (φ u).1 hnotR₀] at hmk_eq
      exact hmk_eq
  · intro φ₁ hφ₁ φ₂ hφ₂ heq
    have h1 : φ₁ ∈ badEvent i := (Finset.mem_inter.1 (Finset.mem_coe.1 hφ₁)).1
    have h2 : φ₂ ∈ badEvent i := (Finset.mem_inter.1 (Finset.mem_coe.1 hφ₂)).1
    simp only [Φ, h1, h2, ↓reduceDIte] at heq
    apply Equiv.ext
    intro u
    apply Subtype.ext
    by_cases hu : u.1 ∈ dom i
    · rw [(Finset.mem_filter.1 h1).2 u hu, (Finset.mem_filter.1 h2).2 u hu]
    · have hval : (mkPhi φ₁ h1 u).1 = (mkPhi φ₂ h2 u).1 := congrArg (fun ψ => (ψ u).1) heq
      have hv1 : (mkPhi φ₁ h1 u).1 = σ (φ₁ u).1 := by
        show (if h' : u.1 ∈ dom i then h ⟨u.1, h'⟩ else ⟨σ (φ₁ u).1, _⟩).1 = σ (φ₁ u).1
        simp only [hu, ↓reduceDIte]
      have hv2 : (mkPhi φ₂ h2 u).1 = σ (φ₂ u).1 := by
        show (if h' : u.1 ∈ dom i then h ⟨u.1, h'⟩ else ⟨σ (φ₂ u).1, _⟩).1 = σ (φ₂ u).1
        simp only [hu, ↓reduceDIte]
      rw [hv1, hv2] at hval
      have hout : ∀ (φ : Ω) (hφ : φ ∈ badEvent i), (φ u).1 ∈ V \ R₀ := by
        intro φ hφ
        refine Finset.mem_sdiff.2 ⟨(φ u).2, fun hmem => ?_⟩
        rcases Finset.mem_image.1 hmem with ⟨u₀, hu₀, h0⟩
        have hsub : φ ⟨u₀, hdom_sub i hu₀⟩ = φ u := by
          apply Subtype.ext
          rw [(Finset.mem_filter.1 hφ).2 ⟨u₀, hdom_sub i hu₀⟩ hu₀, h0]
        exact hu ((congrArg Subtype.val (φ.injective hsub)) ▸ hu₀)
      exact hσ_inj _ (hout φ₁ h1) _ (hout φ₂ h2) hval

/-- Lemma 4.1(1)–(2): Swap-bijection negative dependency and asymmetric injection LLL on
bijections `U ≃ V`. -/
theorem injection_lll_avoid : InjectionLLLAvoidSpec := by
  intro n U V hcard hU ι _ _ dom val hdom_ne hdom_sub hval_inj hval_sub x hx0 hx_lt hlll
  let Ω := { u : Fin n // u ∈ U } ≃ { v : Fin n // v ∈ V }
  let badEvent : ι → Finset Ω := fun i =>
    Finset.univ.filter fun φ => ∀ u : { u : Fin n // u ∈ U }, u.1 ∈ dom i → (φ u).1 = val i u.1
  let depNbhd : ι → Finset ι := fun i =>
    Finset.univ.filter fun j =>
      j ≠ i ∧ ((dom i ∩ dom j).Nonempty ∨
        ((dom i).image (val i) ∩ (dom j).image (val j)).Nonempty)
  let avoidEvent : Finset ι → Finset Ω := fun M =>
    Finset.univ.filter fun φ => ∀ j ∈ M, φ ∉ badEvent j
  have hcard_Ω : Fintype.card Ω = U.card.factorial := by
    let e0 : { u : Fin n // u ∈ U } ≃ { v : Fin n // v ∈ V } :=
      Fintype.equivOfCardEq (by simp [hcard])
    have h1 : Fintype.card Ω = Fintype.card (Equiv.Perm { u : Fin n // u ∈ U }) :=
      Fintype.card_congr
        { toFun := fun φ => φ.trans e0.symm
          invFun := fun σ => σ.trans e0
          left_inv := fun φ => by ext u; simp
          right_inv := fun σ => by ext u; simp }
    rw [h1, Fintype.card_perm, Fintype.card_coe]
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    rw [hcard_Ω]; positivity
  let prob : Finset Ω → ℝ := fun E => (E.card : ℝ) / (Fintype.card Ω : ℝ)
  have hprob_nonneg : ∀ E : Finset Ω, 0 ≤ prob E := fun E => by
    dsimp only [prob]; positivity
  have hcard_bad : ∀ i : ι, (badEvent i).card = (U.card - (dom i).card).factorial := by
    intro i
    let g_i : { u : Fin n // u ∈ dom i } ↪ { v : Fin n // v ∈ V } :=
      ⟨fun u => ⟨val i u.1, hval_sub i (Finset.mem_image_of_mem _ u.2)⟩,
        fun u₁ u₂ heq => Subtype.ext (hval_inj i u₁.2 u₂.2 (congrArg Subtype.val heq))⟩
    have hEq : badEvent i = injFibre (hdom_sub i) g_i := by
      ext φ
      simp only [badEvent, injFibre, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hφ u
        exact Subtype.ext (hφ ⟨u.1, hdom_sub i u.2⟩ u.2)
      · intro hφ u hu
        exact congrArg Subtype.val (hφ ⟨u.1, hu⟩)
    rw [hEq, card_injFibre hcard (hdom_sub i) g_i]
  -- Negative dependency (Lemma 4.1(1))
  have hneg_dep : ∀ (i : ι) (S : Finset ι), i ∉ S → Disjoint S (depNbhd i) →
      prob (badEvent i ∩ avoidEvent S) ≤ prob (badEvent i) * prob (avoidEvent S) := by
    intro i S hiS hdisj
    have hS_disj : ∀ j ∈ S, Disjoint (dom i) (dom j) ∧
        Disjoint ((dom i).image (val i)) ((dom j).image (val j)) := by
      intro j hj
      have hj_ne : j ≠ i := fun h => hiS (h ▸ hj)
      have hj_not : j ∉ depNbhd i := Finset.disjoint_left.1 hdisj hj
      simp only [depNbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hj_not
      refine ⟨Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 fun hne =>
          hj_not ⟨hj_ne, Or.inl hne⟩),
        Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 fun hne =>
          hj_not ⟨hj_ne, Or.inr hne⟩)⟩
    let H_i := { u : Fin n // u ∈ dom i } ↪ { v : Fin n // v ∈ V }
    have hpart : ∀ E : Finset Ω,
        E.card = ∑ h : H_i, (injFibre (hdom_sub i) h ∩ E).card := by
      intro E
      let restrict : Ω → H_i := fun φ =>
        ⟨fun u => φ ⟨u.1, hdom_sub i u.2⟩,
          fun u₁ u₂ heq => Subtype.ext (Subtype.mk.inj (φ.injective heq))⟩
      have hfiber : ∀ h : H_i, injFibre (hdom_sub i) h ∩ E = E.filter (fun φ => restrict φ = h) := by
        intro h
        ext φ
        simp only [injFibre, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          DFunLike.ext_iff, restrict]
        exact and_comm
      simp_rw [hfiber]
      exact (Finset.card_eq_sum_card_fiberwise (f := restrict) (s := E) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _))
    have hΩ_eq : Fintype.card Ω = Fintype.card H_i * (badEvent i).card := by
      have h1 := hpart Finset.univ
      simp only [Finset.card_univ, Finset.inter_univ] at h1
      rw [h1]
      calc ∑ h : H_i, (injFibre (hdom_sub i) h).card
          = ∑ _h : H_i, (badEvent i).card := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [card_injFibre hcard (hdom_sub i) h, hcard_bad i]
        _ = Fintype.card H_i * (badEvent i).card := by simp
    have hsum_le : Fintype.card H_i * (badEvent i ∩ avoidEvent S).card ≤ (avoidEvent S).card := by
      calc Fintype.card H_i * (badEvent i ∩ avoidEvent S).card
          = ∑ _h : H_i, (badEvent i ∩ avoidEvent S).card := by simp
        _ ≤ ∑ h : H_i, (injFibre (hdom_sub i) h ∩ avoidEvent S).card := by
            refine Finset.sum_le_sum fun h _ => ?_
            exact card_swap_bijection_le hcard dom val hdom_sub hval_inj hval_sub i S hS_disj h
        _ = (avoidEvent S).card := (hpart (avoidEvent S)).symm
    have hnat : (badEvent i ∩ avoidEvent S).card * Fintype.card Ω ≤
        (badEvent i).card * (avoidEvent S).card := by
      calc (badEvent i ∩ avoidEvent S).card * Fintype.card Ω
          = (badEvent i).card * (Fintype.card H_i * (badEvent i ∩ avoidEvent S).card) := by
            rw [hΩ_eq]; ring
        _ ≤ (badEvent i).card * (avoidEvent S).card := Nat.mul_le_mul_left _ hsum_le
    have hreal : ((badEvent i ∩ avoidEvent S).card : ℝ) * (Fintype.card Ω : ℝ) ≤
        ((badEvent i).card : ℝ) * ((avoidEvent S).card : ℝ) := by exact_mod_cast hnat
    dsimp only [prob]
    rw [div_mul_div_comm, div_le_div_iff₀ hΩ_pos (mul_pos hΩ_pos hΩ_pos)]
    nlinarith
  -- LLL bound on prob (badEvent i)
  have hprob_bad_le : ∀ i : ι, prob (badEvent i) ≤ x i * ∏ j ∈ depNbhd i, (1 - x j) := by
    intro i
    have h1 : prob (badEvent i) = ((U.card - (dom i).card).factorial : ℝ) / (U.card.factorial : ℝ) := by
      dsimp only [prob]; rw [hcard_bad i, hcard_Ω]
    rw [h1]
    exact (hlll i).trans (mul_le_mul_of_nonneg_left
      (four_rpow_neg_sum_le_prod (depNbhd i) x hx0 (fun j => (hx_lt j).le)) (hx0 i))
  -- Helper: avoidEvent (insert a M) = avoidEvent M \ (badEvent a ∩ avoidEvent M)
  have hprob_insert : ∀ (a : ι) (M : Finset ι),
      prob (avoidEvent (insert a M)) =
        prob (avoidEvent M) - prob (badEvent a ∩ avoidEvent M) := by
    intro a M
    have hsub : badEvent a ∩ avoidEvent M ⊆ avoidEvent M := Finset.inter_subset_right
    have heq : avoidEvent (insert a M) = avoidEvent M \ (badEvent a ∩ avoidEvent M) := by
      ext φ
      simp only [avoidEvent, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_sdiff, Finset.mem_inter, forall_eq_or_imp]
      tauto
    rw [heq]
    dsimp only [prob]
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), sub_div]
  -- Strong induction on s = M.card (Lemma 4.1(2))
  have hLLL_ind : ∀ (s : ℕ) (M : Finset ι), M.card = s →
      (∏ j ∈ M, (1 - x j) ≤ prob (avoidEvent M)) ∧
      (∀ i ∉ M, prob (badEvent i ∩ avoidEvent M) ≤ x i * prob (avoidEvent M)) := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro M hMs
      have hpartA : ∏ j ∈ M, (1 - x j) ≤ prob (avoidEvent M) := by
        by_cases hM : M = ∅
        · subst hM
          simp [prob, avoidEvent, hΩ_pos.ne']
        · rcases Finset.nonempty_iff_ne_empty.2 hM with ⟨a, haM⟩
          let M' := M.erase a
          have hM'_card : M'.card < s := by
            rw [← hMs]; exact Finset.card_erase_lt_of_mem haM
          have haM' : a ∉ M' := Finset.notMem_erase a M
          have hM_eq : insert a M' = M := Finset.insert_erase haM
          have hIH := ih M'.card hM'_card M' rfl
          have hstep := hprob_insert a M'
          rw [hM_eq] at hstep
          have h1 : (1 - x a) * prob (avoidEvent M') ≤ prob (avoidEvent M) := by
            linarith [hIH.2 a haM']
          have hprod : ∏ j ∈ M, (1 - x j) = (1 - x a) * ∏ j ∈ M', (1 - x j) := by
            rw [← hM_eq, Finset.prod_insert haM']
          rw [hprod]
          exact (mul_le_mul_of_nonneg_left hIH.1 (by linarith [hx_lt a])).trans h1
      refine ⟨hpartA, ?_⟩
      intro i hiM
      let M₁ := M.filter (fun j => j ∈ depNbhd i)
      let M₂ := M.filter (fun j => j ∉ depNbhd i)
      have hM_union : M₁ ∪ M₂ = M := by
        ext j
        simp only [M₁, M₂, Finset.mem_union, Finset.mem_filter]
        tauto
      have hM₁_sub : M₁ ⊆ depNbhd i := fun j hj => (Finset.mem_filter.1 hj).2
      have hM₂_disj : Disjoint M₂ (depNbhd i) := by
        rw [Finset.disjoint_left]
        intro j hj
        exact (Finset.mem_filter.1 hj).2
      have hiM₂ : i ∉ M₂ := fun h => hiM (Finset.mem_filter.1 h).1
      have hdisj₁₂ : Disjoint M₁ M₂ := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
      -- Chain (b) across M₁ to bound prob (avoidEvent M) from below
      have hchain : ∀ T ⊆ M₁,
          (∏ j ∈ T, (1 - x j)) * prob (avoidEvent M₂) ≤ prob (avoidEvent (T ∪ M₂)) := by
        intro T
        induction T using Finset.induction with
        | empty => intro _; simp
        | insert a T haT ihT =>
          intro hsub
          have haM₁ : a ∈ M₁ := hsub (Finset.mem_insert_self a T)
          have hTsub : T ⊆ M₁ := (Finset.subset_insert a T).trans hsub
          have haM₂ : a ∉ M₂ := Finset.disjoint_left.1 hdisj₁₂ haM₁
          have haTM₂ : a ∉ T ∪ M₂ := by simp [haT, haM₂]
          have hTM₂_sub : T ∪ M₂ ⊆ M := by
            rw [← hM_union]
            exact Finset.union_subset_union_left hTsub
          have haM : a ∈ M := (Finset.mem_filter.1 haM₁).1
          have hTM₂_lt : (T ∪ M₂).card < s := by
            rw [← hMs]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
              ⟨hTM₂_sub, fun heq => haTM₂ (heq ▸ haM)⟩)
          have hIH_TM₂ := ih (T ∪ M₂).card hTM₂_lt (T ∪ M₂) rfl
          have hstep := hprob_insert a (T ∪ M₂)
          rw [← Finset.insert_union] at hstep
          have h1 : (1 - x a) * prob (avoidEvent (T ∪ M₂)) ≤ prob (avoidEvent (insert a T ∪ M₂)) := by
            linarith [hIH_TM₂.2 a haTM₂]
          rw [Finset.prod_insert haT, mul_assoc]
          exact (mul_le_mul_of_nonneg_left (ihT hTsub) (by linarith [hx_lt a])).trans h1
      have hM_low : (∏ j ∈ M₁, (1 - x j)) * prob (avoidEvent M₂) ≤ prob (avoidEvent M) := by
        have h := hchain M₁ Finset.Subset.rfl
        rwa [hM_union] at h
      have hsub_ev : badEvent i ∩ avoidEvent M ⊆ badEvent i ∩ avoidEvent M₂ := by
        intro φ hφ
        rcases Finset.mem_inter.1 hφ with ⟨h1, h2⟩
        refine Finset.mem_inter.2 ⟨h1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => ?_⟩⟩
        exact (Finset.mem_filter.1 h2).2 j (Finset.mem_filter.1 hj).1
      have hprob_mono : prob (badEvent i ∩ avoidEvent M) ≤ prob (badEvent i ∩ avoidEvent M₂) := by
        dsimp only [prob]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_ev) hΩ_pos.le
      have hprod_le : ∏ j ∈ depNbhd i, (1 - x j) ≤ ∏ j ∈ M₁, (1 - x j) := by
        rw [← Finset.prod_sdiff hM₁_sub]
        have hle1 : ∏ j ∈ depNbhd i \ M₁, (1 - x j) ≤ 1 := by
          have haux : ∀ S : Finset ι, ∏ j ∈ S, (1 - x j) ≤ 1 := by
            intro S
            induction S using Finset.induction with
            | empty => simp
            | insert a S haS ihS =>
              rw [Finset.prod_insert haS]
              have ha1 : 1 - x a ≤ 1 := by linarith [hx0 a]
              have ha0 : 0 ≤ 1 - x a := by linarith [hx_lt a]
              have hS0 : 0 ≤ ∏ j ∈ S, (1 - x j) :=
                Finset.prod_nonneg (fun j _ => by linarith [hx_lt j])
              nlinarith
          exact haux _
        have hpos : 0 ≤ ∏ j ∈ M₁, (1 - x j) :=
          Finset.prod_nonneg (fun j _ => by linarith [hx_lt j])
        nlinarith
      calc prob (badEvent i ∩ avoidEvent M)
          ≤ prob (badEvent i ∩ avoidEvent M₂) := hprob_mono
        _ ≤ prob (badEvent i) * prob (avoidEvent M₂) := hneg_dep i M₂ hiM₂ hM₂_disj
        _ ≤ (x i * ∏ j ∈ depNbhd i, (1 - x j)) * prob (avoidEvent M₂) :=
            mul_le_mul_of_nonneg_right (hprob_bad_le i) (hprob_nonneg _)
        _ ≤ (x i * ∏ j ∈ M₁, (1 - x j)) * prob (avoidEvent M₂) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le (hx0 i)) (hprob_nonneg _)
        _ = x i * ((∏ j ∈ M₁, (1 - x j)) * prob (avoidEvent M₂)) := by ring
        _ ≤ x i * prob (avoidEvent M) := mul_le_mul_of_nonneg_left hM_low (hx0 i)
  have hfinal := (hLLL_ind (Finset.univ : Finset ι).card Finset.univ rfl).1
  have hprod_pos : 0 < ∏ j ∈ (Finset.univ : Finset ι), (1 - x j) :=
    Finset.prod_pos (fun j _ => by linarith [hx_lt j])
  have hcard_pos : 0 < (avoidEvent Finset.univ).card := by
    by_contra h0
    have hzero : (avoidEvent Finset.univ).card = 0 := by omega
    have : prob (avoidEvent Finset.univ) = 0 := by simp [prob, hzero]
    linarith
  rcases Finset.card_pos.1 hcard_pos with ⟨φ, hφ⟩
  refine ⟨φ, fun i => ?_⟩
  have hnot : φ ∉ badEvent i := (Finset.mem_filter.1 hφ).2 i (Finset.mem_univ i)
  simp only [badEvent, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
  rcases hnot with ⟨u, hu⟩
  push Not at hu
  exact ⟨u, hu.1, hu.2⟩

end InjectionLLL

/-! ## Section 4.2: Connected Rooted Sub-Hypergraph Count via DFS Transcript Encoding -/

section ConnectedRootedCount

private def replaySteps {n k Δ : ℕ}
    (adjEdge : Finset (Fin n) → Fin (k * Δ) → Option (Finset (Fin n))) :
    List Bool → List (Fin (k * Δ)) → List (Finset (Fin n)) → Finset (Finset (Fin n)) →
    Finset (Finset (Fin n))
  | [], _, _, vis => vis
  | true :: bs, c :: cs, e :: stk, vis =>
      match adjEdge e c with
      | some e' => replaySteps adjEdge bs cs (e' :: e :: stk) (insert e' vis)
      | none => vis
  | false :: bs, cs, _ :: stk, vis =>
      replaySteps adjEdge bs cs stk vis
  | _, _, _, vis => vis

private lemma exists_unvisited_neighbor_of_twoSecConn {k n : ℕ} (hk : 1 ≤ k)
    {B vis : Finset (Finset (Fin n))} (hB_card : ∀ e ∈ B, e.card = k)
    (hconn : TwoSecConn B (edgeVerts B))
    (hvis_sub : vis ⊆ B) (hvis_ne : vis.Nonempty) (hrem_ne : (B \ vis).Nonempty) :
    ∃ e₁ ∈ vis, ∃ e₂ ∈ B \ vis, (e₁ ∩ e₂).Nonempty := by
  by_contra hno
  push Not at hno
  rcases hvis_ne with ⟨e_start, he_start⟩
  rcases hrem_ne with ⟨e_end, he_end⟩
  have he_start_B : e_start ∈ B := hvis_sub he_start
  have he_end_B : e_end ∈ B := (Finset.mem_sdiff.1 he_end).1
  rcases Finset.card_pos.1 (by rw [hB_card e_start he_start_B]; omega) with ⟨u, hu⟩
  rcases Finset.card_pos.1 (by rw [hB_card e_end he_end_B]; omega) with ⟨v, hv⟩
  have huV : u ∈ edgeVerts B := mem_edgeVerts.2 ⟨e_start, he_start_B, hu⟩
  have hvV : v ∈ edgeVerts B := mem_edgeVerts.2 ⟨e_end, he_end_B, hv⟩
  have hreach := hconn u huV v hvV
  have hu_vis : u ∈ edgeVerts vis := mem_edgeVerts.2 ⟨e_start, he_start, hu⟩
  have hv_nvis : v ∉ edgeVerts vis := by
    intro hv_in
    rcases mem_edgeVerts.1 hv_in with ⟨e₁, he₁, hve₁⟩
    exact Finset.not_nonempty_iff_eq_empty.2 (hno e₁ he₁ e_end he_end)
      ⟨v, Finset.mem_inter.2 ⟨hve₁, hv⟩⟩
  -- Along any walk from u ∈ edgeVerts vis to v ∉ edgeVerts vis, some step leaves edgeVerts vis
  have hpres : ∀ x y, TwoSecReach (B.filter (fun e => e ⊆ edgeVerts B)) x y →
      x ∈ edgeVerts vis → y ∈ edgeVerts vis := by
    intro x y hxy hx
    induction hxy with
    | refl => exact hx
    | tail _ hab ih =>
      rcases hab with ⟨e, he, hxe, hye⟩
      have heB : e ∈ B := (Finset.mem_filter.1 he).1
      rcases mem_edgeVerts.1 ih with ⟨e₁, he₁, hxe₁⟩
      have he_vis : e ∈ vis := by
        by_contra he_nvis
        exact Finset.not_nonempty_iff_eq_empty.2
          (hno e₁ he₁ e (Finset.mem_sdiff.2 ⟨heB, he_nvis⟩))
          ⟨_, Finset.mem_inter.2 ⟨hxe₁, hxe⟩⟩
      exact mem_edgeVerts.2 ⟨e, he_vis, hye⟩
  exact hv_nvis (hpres u v hreach hu_vis)

private lemma exists_dfs_transcript {k n Δ : ℕ} (hk : 1 ≤ k)
    (H : UniformHypergraph k (Fin n))
    (adjEdge : Finset (Fin n) → Fin (k * Δ) → Option (Finset (Fin n)))
    (hadj : ∀ e ∈ H.edges, ∀ e' ∈ H.edges, (e ∩ e').Nonempty →
      ∃ c : Fin (k * Δ), adjEdge e c = some e')
    {B : Finset (Finset (Fin n))} (hB_sub : B ⊆ H.edges)
    (hconn : TwoSecConn B (edgeVerts B)) :
    ∀ (M : ℕ) (stk : List (Finset (Fin n))) (vis : Finset (Finset (Fin n))),
      vis ⊆ B →
      stk ≠ [] →
      (∀ e ∈ stk, e ∈ vis) →
      (∀ e₁ ∈ vis, ∀ e₂ ∈ B \ vis, (e₁ ∩ e₂).Nonempty → e₁ ∈ stk) →
      2 * (B \ vis).card + (stk.length - 1) = M →
      ∃ (bs : List Bool) (cs : List (Fin (k * Δ))),
        bs.length = M ∧ cs.length = (B \ vis).card ∧
        replaySteps adjEdge bs cs stk vis = B := by
  intro M
  induction M with
  | zero =>
    intro stk vis hvis_sub _ _ _ hM
    have hrem0 : (B \ vis).card = 0 := by omega
    have hvis_eq : vis = B := by
      have h1 : B \ vis = ∅ := Finset.card_eq_zero.1 hrem0
      exact Finset.Subset.antisymm hvis_sub (Finset.sdiff_eq_empty_iff_subset.1 h1)
    exact ⟨[], [], rfl, by simp [hrem0], by simp [replaySteps, hvis_eq]⟩
  | succ M ih =>
    intro stk vis hvis_sub hstk_ne hstk_vis hinv hM
    cases stk with
    | nil => exact absurd rfl hstk_ne
    | cons e stk' =>
      by_cases hex : ∃ e' ∈ B \ vis, (e ∩ e').Nonempty
      · rcases hex with ⟨e', he', hinter⟩
        have he_vis : e ∈ vis := hstk_vis e (by simp)
        have he_H : e ∈ H.edges := hB_sub (hvis_sub he_vis)
        have he'_B : e' ∈ B := (Finset.mem_sdiff.1 he').1
        have he'_nvis : e' ∉ vis := (Finset.mem_sdiff.1 he').2
        have he'_H : e' ∈ H.edges := hB_sub he'_B
        rcases hadj e he_H e' he'_H hinter with ⟨c, hc⟩
        have hrem_pos : 1 ≤ (B \ vis).card := Finset.card_pos.2 ⟨e', he'⟩
        have hrem_new : (B \ insert e' vis).card = (B \ vis).card - 1 := by
          have heq : B \ insert e' vis = (B \ vis).erase e' := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem he']
        have hM_new : 2 * (B \ insert e' vis).card + ((e' :: e :: stk').length - 1) = M := by
          simp only [List.length_cons] at hM ⊢
          omega
        have hinv_new : ∀ e₁ ∈ insert e' vis, ∀ e₂ ∈ B \ insert e' vis,
            (e₁ ∩ e₂).Nonempty → e₁ ∈ e' :: e :: stk' := by
          intro e₁ he₁ e₂ he₂ hne
          rcases Finset.mem_insert.1 he₁ with rfl | he₁_vis
          · simp
          · have he₂_old : e₂ ∈ B \ vis := by
              rcases Finset.mem_sdiff.1 he₂ with ⟨h1, h2⟩
              exact Finset.mem_sdiff.2 ⟨h1, fun hv => h2 (Finset.mem_insert_of_mem hv)⟩
            exact List.mem_cons_of_mem e' (hinv e₁ he₁_vis e₂ he₂_old hne)
        rcases ih (e' :: e :: stk') (insert e' vis)
          (Finset.insert_subset_iff.2 ⟨he'_B, hvis_sub⟩)
          (List.cons_ne_nil _ _)
          (fun x hx => by
            rcases List.mem_cons.1 hx with rfl | hx'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hstk_vis x hx'))
          hinv_new hM_new with ⟨bs, cs, hbs, hcs, hrep⟩
        refine ⟨true :: bs, c :: cs, by simp [hbs], by simp [hcs, hrem_new]; omega, ?_⟩
        simp only [replaySteps, hc, hrep]
      · push Not at hex
        have hstk'_ne : stk' ≠ [] := by
          intro hnil
          subst hnil
          simp only [List.length_cons, List.length_nil, Nat.sub_self, add_zero] at hM
          have hrem_ne : (B \ vis).Nonempty := Finset.card_pos.1 (by omega)
          have hvis_ne : vis.Nonempty := ⟨e, hstk_vis e (by simp)⟩
          rcases exists_unvisited_neighbor_of_twoSecConn hk
            (fun x hx => H.edge_card x (hB_sub hx)) hconn hvis_sub hvis_ne hrem_ne
            with ⟨e₁, he₁, e₂, he₂, hne⟩
          have he₁_in : e₁ ∈ [e] := hinv e₁ he₁ e₂ he₂ hne
          have he₁_eq : e₁ = e := List.mem_singleton.1 he₁_in
          subst he₁_eq
          exact Finset.not_nonempty_iff_eq_empty.2 (hex e₂ he₂) hne
        have hstk'_len : 1 ≤ stk'.length := List.length_pos_of_ne_nil hstk'_ne
        have hM_new : 2 * (B \ vis).card + (stk'.length - 1) = M := by
          simp only [List.length_cons] at hM
          omega
        have hinv_new : ∀ e₁ ∈ vis, ∀ e₂ ∈ B \ vis, (e₁ ∩ e₂).Nonempty → e₁ ∈ stk' := by
          intro e₁ he₁ e₂ he₂ hne
          rcases List.mem_cons.1 (hinv e₁ he₁ e₂ he₂ hne) with rfl | hmem
          · exact absurd hne (Finset.not_nonempty_iff_eq_empty.2 (hex e₂ he₂))
          · exact hmem
        rcases ih stk' vis hvis_sub hstk'_ne
          (fun x hx => hstk_vis x (List.mem_cons_of_mem e hx))
          hinv_new hM_new with ⟨bs, cs, hbs, hcs, hrep⟩
        exact ⟨false :: bs, cs, by simp [hbs], hcs, by simp only [replaySteps, hrep]⟩

/-- Section 4.2: Connected rooted `s`-edge sub-hypergraph count via DFS transcript encoding. -/
theorem connected_rooted_count : ConnectedRootedCountSpec := by
  intro k n Δ hk hΔ_pos H hΔ z s hs
  let S_root := H.edges.powerset.filter fun B =>
    B.card = s ∧ z ∈ edgeVerts B ∧ TwoSecConn B (edgeVerts B)
  -- Index edges incident to z
  let incZ : Finset (Finset (Fin n)) := H.edges.filter (fun e => z ∈ e)
  have hincZ_card : incZ.card ≤ Δ := (vertexDegree_le_maxDegree H z).trans hΔ
  let rootEdge : Fin Δ → Option (Finset (Fin n)) := fun r =>
    if hr : r.val < incZ.card then some (incZ.equivFin.symm ⟨r.val, hr⟩).1 else none
  have hroot_surj : ∀ e ∈ incZ, ∃ r : Fin Δ, rootEdge r = some e := by
    intro e he
    let idx := incZ.equivFin ⟨e, he⟩
    refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hincZ_card⟩, ?_⟩
    simp only [rootEdge, idx.isLt, ↓reduceDIte]
    change some (incZ.equivFin.symm (incZ.equivFin ⟨e, he⟩)).1 = some e
    simp
  -- Index edges intersecting a given edge e
  let adjEdges : Finset (Fin n) → Finset (Finset (Fin n)) := fun e =>
    H.edges.filter (fun e' => (e ∩ e').Nonempty)
  have hadj_card : ∀ e ∈ H.edges, (adjEdges e).card ≤ k * Δ := by
    intro e he
    have hsub : adjEdges e ⊆ e.biUnion (fun v => H.edges.filter (fun e' => v ∈ e')) := by
      intro e' he'
      rcases Finset.mem_filter.1 he' with ⟨he'H, ⟨v, hv⟩⟩
      rcases Finset.mem_inter.1 hv with ⟨hve, hve'⟩
      exact Finset.mem_biUnion.2 ⟨v, hve, Finset.mem_filter.2 ⟨he'H, hve'⟩⟩
    calc (adjEdges e).card
        ≤ (e.biUnion (fun v => H.edges.filter (fun e' => v ∈ e'))).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ e, (H.edges.filter (fun e' => v ∈ e')).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ e, Δ := Finset.sum_le_sum fun v _ => (vertexDegree_le_maxDegree H v).trans hΔ
      _ = e.card * Δ := by simp
      _ = k * Δ := by rw [H.edge_card e he]
  let adjEdge : Finset (Fin n) → Fin (k * Δ) → Option (Finset (Fin n)) := fun e c =>
    if hc : c.val < (adjEdges e).card then some ((adjEdges e).equivFin.symm ⟨c.val, hc⟩).1 else none
  have hadj_surj : ∀ e ∈ H.edges, ∀ e' ∈ H.edges, (e ∩ e').Nonempty →
      ∃ c : Fin (k * Δ), adjEdge e c = some e' := by
    intro e he e' he' hinter
    have hmem : e' ∈ adjEdges e := Finset.mem_filter.2 ⟨he', hinter⟩
    let idx := (adjEdges e).equivFin ⟨e', hmem⟩
    refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt (hadj_card e he)⟩, ?_⟩
    simp only [adjEdge, idx.isLt, ↓reduceDIte]
    change some ((adjEdges e).equivFin.symm ((adjEdges e).equivFin ⟨e', hmem⟩)).1 = some e'
    simp
  -- Decoder from fixed-size transcript code
  let Code := Fin Δ × (Fin (2 * (s - 1)) → Bool) × (Fin (s - 1) → Fin (k * Δ))
  let replayDFS : Code → Finset (Finset (Fin n)) := fun ⟨r, bits, choices⟩ =>
    match rootEdge r with
    | some e₀ => replaySteps adjEdge (List.ofFn bits) (List.ofFn choices) [e₀] {e₀}
    | none => ∅
  have hsub_img : S_root ⊆ (Finset.univ : Finset Code).image replayDFS := by
    intro B hB
    rcases Finset.mem_filter.1 hB with ⟨hBpow, hBcard, hzB, hBconn⟩
    have hBsub : B ⊆ H.edges := Finset.mem_powerset.1 hBpow
    rcases mem_edgeVerts.1 hzB with ⟨e₀, he₀B, hze₀⟩
    have he₀_inc : e₀ ∈ incZ := Finset.mem_filter.2 ⟨hBsub he₀B, hze₀⟩
    rcases hroot_surj e₀ he₀_inc with ⟨r, hr⟩
    have hrem_card : (B \ {e₀}).card = s - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 he₀B), Finset.card_singleton,
        hBcard]
    rcases exists_dfs_transcript (by omega : 1 ≤ k) H adjEdge hadj_surj hBsub hBconn
      (2 * (s - 1)) [e₀] {e₀}
      (Finset.singleton_subset_iff.2 he₀B)
      (List.cons_ne_nil _ _)
      (fun x hx => by simp [List.mem_singleton.1 hx])
      (fun e₁ he₁ _ _ _ => by simp [Finset.mem_singleton.1 he₁])
      (by simp [hrem_card]) with ⟨bs, cs, hbs, hcs, hrep⟩
    let bits : Fin (2 * (s - 1)) → Bool := fun i => bs.get (i.cast hbs.symm)
    let choices : Fin (s - 1) → Fin (k * Δ) := fun i => cs.get (i.cast (hcs.trans hrem_card).symm)
    have hbits_eq : List.ofFn bits = bs := by
      apply List.ext_get (by simp [hbs])
      intro i h1 h2
      simp [bits]
    have hchoices_eq : List.ofFn choices = cs := by
      apply List.ext_get (by simp [hcs, hrem_card])
      intro i h1 h2
      simp [choices]
    refine Finset.mem_image.2 ⟨⟨r, bits, choices⟩, Finset.mem_univ _, ?_⟩
    simp only [replayDFS, hr, hbits_eq, hchoices_eq, hrep]
  have hcard_nat : S_root.card ≤ (4 * k * Δ) ^ s := by
    have h1 : S_root.card ≤ Fintype.card Code :=
      (Finset.card_le_card hsub_img).trans Finset.card_image_le
    have h2 : Fintype.card Code = Δ * 2 ^ (2 * (s - 1)) * (k * Δ) ^ (s - 1) := by
      simp [Code, mul_assoc]
    have h3 : 2 ^ (2 * (s - 1)) = 4 ^ (s - 1) := by
      rw [pow_mul]; norm_num
    have h4 : Δ * 4 ^ (s - 1) * (k * Δ) ^ (s - 1) ≤ (4 * k * Δ) ^ s := by
      have hs_eq : s = (s - 1) + 1 := (Nat.sub_add_cancel hs).symm
      conv_rhs => rw [hs_eq, pow_succ']
      have hmul : 4 ^ (s - 1) * (k * Δ) ^ (s - 1) = (4 * k * Δ) ^ (s - 1) := by
        rw [← mul_pow, mul_assoc]
      rw [mul_assoc, hmul]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    rw [h2, h3] at h1
    exact h1.trans h4
  exact_mod_cast hcard_nat

end ConnectedRootedCount

end HypergraphSpanning1DensityUniversality
