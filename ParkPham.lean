module

public import HardCore
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Log

/-!
# ParkPham: Elementary Uniform-Sprinkle Small-Probability Park–Pham Bound

Formalizes Lemma 2.3 (Elementary Uniform-Sprinkle Small-Probability Park–Pham Bound):
For an $r$-bounded hypergraph $\mathcal{F}$ on $V$ ($|V| = N \ge 2$, $1 \le r \le N$),
$q > 0$, and $\rho_0 \in (0, 2/3]$ with $\rho_0 / q \ge 40{,}000 (\ln N)^2 \ln(e r)$,
$$\tau_q(\mathcal{F}) \le 1.20\,\frac{q}{-\ln(1 - \rho_0)}\bigl(e^{M_{\rho_0}(\mathcal{F})} - 1\bigr).$$

## Structure
1. **Halving schedule & round densities:** `ell`, `roundRho`, and basic bounds.
2. **Product Bernoulli space & union law:** `prodSpace`, `prodWeight`, `unionAll`,
   one-step splitting via `Fin.snoc`, prefix marginalization, and `sum_prodWeight_unionAll`.
3. **Round recursion & cover validity (Part 1):** `roundStep`, `stateH`, `roundU`,
   and the expectation lower bound for `minCoverWeight`.
4. **Per-round switching (Part 2):** injective encoding `(X, T) ↦ (X ∪ T, T)` yielding
   the per-round upper bound in terms of `roundCoeff` $S_i$.
5. **Analytic & numerical bound (Part 3):** bounding $(-\ln(1 - \rho_0)) \sum_i S_i \le \frac{6}{5} q$.
6. **Main theorem:** `parkPham_smallProb_bound`.
-/

@[expose] public section

namespace HypergraphSpanning1DensityUniversality

open scoped BigOperators

section ParkPhamBound

variable {α : Type*} [DecidableEq α]

/-! ## 1. Halving Schedule and Round Densities -/

private def ell (r k : ℕ) : ℕ := r / 2 ^ k

private lemma ell_zero (r : ℕ) : ell r 0 = r := by
  simp [ell]

private lemma ell_succ (r k : ℕ) : ell r (k + 1) = ell r k / 2 := by
  simp only [ell, pow_succ, Nat.div_div_eq_div_mul]

private lemma ell_le_two_mul_succ_add_one (r k : ℕ) :
    ell r k ≤ 2 * ell r (k + 1) + 1 := by
  rw [ell_succ]
  omega

private lemma ell_log_eq_one {r : ℕ} (hr : 1 ≤ r) : ell r (Nat.log 2 r) = 1 := by
  unfold ell
  have h1 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
  have h2 : r < 2 ^ (Nat.log 2 r + 1) := Nat.lt_pow_succ_log_self (by decide) r
  have hpos : 0 < 2 ^ Nat.log 2 r := pow_pos (by decide) _
  rw [pow_succ] at h2
  have hge : 1 ≤ r / 2 ^ Nat.log 2 r := Nat.div_pos h1 hpos
  have hlt : r / 2 ^ Nat.log 2 r < 2 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
  omega

private lemma ell_log_succ_eq_zero (r : ℕ) : ell r (Nat.log 2 r + 1) = 0 := by
  unfold ell
  exact Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by decide) r)

private lemma ell_ge_two {r k : ℕ} (hr : 1 ≤ r) (hk : k < Nat.log 2 r) :
    2 ≤ ell r k := by
  unfold ell
  have h1 : 2 ^ (k + 1) ≤ 2 ^ Nat.log 2 r := Nat.pow_le_pow_right (by decide) hk
  have h2 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hpos : 0 < 2 ^ k := pow_pos (by decide) _
  have hmul : 2 * 2 ^ k ≤ r := by
    calc 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ r := h1.trans h2
  exact (Nat.le_div_iff_mul_le hpos).2 hmul

private lemma ell_strictAnti {r k₁ k₂ : ℕ} (hr : 1 ≤ r)
    (h12 : k₁ < k₂) (h2 : k₂ ≤ Nat.log 2 r) :
    ell r k₂ < ell r k₁ := by
  have hstep : ∀ k < Nat.log 2 r, ell r (k + 1) < ell r k := by
    intro k hk
    have hge := ell_ge_two hr hk
    rw [ell_succ]
    omega
  induction h12 with
  | refl => exact hstep k₁ (by omega)
  | @step b hlt ih =>
    exact lt_trans (hstep b (by omega)) (ih (by omega))

private noncomputable def roundRho (m : ℕ) (ρ₀ : ℝ) (i : Fin m) : ℝ :=
  if i.val + 1 = m then (19 / 20 : ℝ) * ρ₀
  else ρ₀ / (20 * ((m - 1 : ℕ) : ℝ))

private lemma roundRho_pos {m : ℕ} {ρ₀ : ℝ} (hρ0 : 0 < ρ₀) (i : Fin m) :
    0 < roundRho m ρ₀ i := by
  unfold roundRho
  split_ifs with h
  · positivity
  · have hm : 1 ≤ m - 1 := by omega
    have hcast : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    positivity

private lemma roundRho_lt_one {m : ℕ} {ρ₀ : ℝ} (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) (i : Fin m) :
    roundRho m ρ₀ i < 1 := by
  unfold roundRho
  split_ifs with h
  · linarith
  · have hm : 1 ≤ m - 1 := by omega
    have hcast : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hm
    have hden : (20 : ℝ) ≤ 20 * ((m - 1 : ℕ) : ℝ) := by linarith
    calc ρ₀ / (20 * ((m - 1 : ℕ) : ℝ)) ≤ ρ₀ / 20 := by
          exact div_le_div_of_nonneg_left hρ0.le (by positivity) hden
      _ < 1 := by linarith

private lemma sum_roundRho_le {m : ℕ} {ρ₀ : ℝ} (hm : 1 ≤ m) (hρ0 : 0 < ρ₀) :
    ∑ i : Fin m, roundRho m ρ₀ i ≤ ρ₀ := by
  by_cases hm1 : m = 1
  · subst hm1
    simp [roundRho]
    linarith
  · have hm2 : 2 ≤ m := by omega
    let iLast : Fin m := ⟨m - 1, by omega⟩
    have hsplit : ∑ i : Fin m, roundRho m ρ₀ i =
        roundRho m ρ₀ iLast + ∑ i ∈ Finset.univ.erase iLast, roundRho m ρ₀ i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iLast)]
    rw [hsplit]
    have hlast : roundRho m ρ₀ iLast = (19 / 20 : ℝ) * ρ₀ := by
      simp [roundRho, iLast, Nat.sub_add_cancel hm]
    have hrest : ∑ i ∈ Finset.univ.erase iLast, roundRho m ρ₀ i = ρ₀ / 20 := by
      have hcongr : ∑ i ∈ Finset.univ.erase iLast, roundRho m ρ₀ i =
          ∑ _i ∈ Finset.univ.erase iLast, (ρ₀ / (20 * ((m - 1 : ℕ) : ℝ))) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ iLast := (Finset.mem_erase.1 hi).1
        have hne_val : i.val + 1 ≠ m := by
          intro heq
          apply hne
          ext
          simp only [iLast]
          omega
        simp [roundRho, hne_val]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ iLast),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcast_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp [hcast_ne]
    rw [hlast, hrest]
    linarith

private lemma prod_one_sub_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, (1 - f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi => hf1 i (Finset.mem_insert_of_mem hi)
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - f i) :=
      Finset.prod_nonneg fun i hi => sub_nonneg.2 (hs1 i hi)
    have hP1 : ∏ i ∈ s, (1 - f i) ≤ 1 := ih hs0 hs1
    nlinarith

private lemma one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∏ i ∈ s, (1 - f i) ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi => hf1 i (Finset.mem_insert_of_mem hi)
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - f i) :=
      Finset.prod_nonneg fun i hi => sub_nonneg.2 (hs1 i hi)
    have hP1 : ∏ i ∈ s, (1 - f i) ≤ 1 := prod_one_sub_le_one s f hs0 hs1
    have hih := ih hs0 hs1
    nlinarith

/-! ## 2. Product Bernoulli Space, One-Step Splitting, and Union Law -/

private def prodSpace (V : Finset α) (n : ℕ) : Finset (Fin n → Finset α) :=
  Fintype.piFinset fun _ : Fin n => V.powerset

private noncomputable def prodWeight (V : Finset α) {n : ℕ}
    (ρ : Fin n → ℝ) (W : Fin n → Finset α) : ℝ :=
  ∏ j : Fin n, bernProb V (ρ j) (W j)

private def unionAll {n : ℕ} (W : Fin n → Finset α) : Finset α :=
  Finset.univ.biUnion W

private def prefixFun {m : ℕ} (k : ℕ) (hk : k ≤ m) (W : Fin m → Finset α) :
    Fin k → Finset α :=
  fun j => W (Fin.castLE hk j)

omit [DecidableEq α] in
private lemma mem_prodSpace {V : Finset α} {n : ℕ} {W : Fin n → Finset α} :
    W ∈ prodSpace V n ↔ ∀ j : Fin n, W j ⊆ V := by
  simp [prodSpace, Fintype.mem_piFinset]

private lemma prodWeight_nonneg (V : Finset α) {n : ℕ} {ρ : Fin n → ℝ}
    (h0 : ∀ j, 0 ≤ ρ j) (h1 : ∀ j, ρ j ≤ 1) (W : Fin n → Finset α) :
    0 ≤ prodWeight V ρ W :=
  Finset.prod_nonneg fun j _ => bernProb_nonneg V (h0 j) (h1 j) (W j)

private lemma unionAll_snoc {n : ℕ} (W' : Fin n → Finset α) (X : Finset α) :
    unionAll (Fin.snoc W' X) = unionAll W' ∪ X := by
  ext a
  simp only [unionAll, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨j, hj⟩
    refine Fin.lastCases ?_ ?_ j hj
    · intro hlast
      right
      simpa [Fin.snoc_last] using hlast
    · intro j' hj'
      left
      exact ⟨j', by simpa [Fin.snoc_castSucc] using hj'⟩
  · rintro (⟨j', hj'⟩ | hX)
    · exact ⟨j'.castSucc, by simpa [Fin.snoc_castSucc] using hj'⟩
    · exact ⟨Fin.last n, by simpa [Fin.snoc_last] using hX⟩

private lemma prodWeight_snoc (V : Finset α) {n : ℕ} (ρ : Fin (n + 1) → ℝ)
    (W' : Fin n → Finset α) (X : Finset α) :
    prodWeight V ρ (Fin.snoc W' X) =
      prodWeight V (Fin.init ρ) W' * bernProb V (ρ (Fin.last n)) X := by
  unfold prodWeight
  rw [Fin.prod_univ_castSucc]
  simp [Fin.init, Fin.snoc_castSucc, Fin.snoc_last]

omit [DecidableEq α] in
private lemma sum_prodSpace_succ (V : Finset α) {n : ℕ}
    (F : (Fin (n + 1) → Finset α) → ℝ) :
    ∑ W ∈ prodSpace V (n + 1), F W =
      ∑ W' ∈ prodSpace V n, ∑ X ∈ V.powerset, F (Fin.snoc W' X) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun W => (Fin.init W, W (Fin.last n)))
    (fun p => Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro W hW
    rw [Finset.mem_product, mem_prodSpace, Finset.mem_powerset]
    rw [mem_prodSpace] at hW
    exact ⟨fun j => hW j.castSucc, hW (Fin.last n)⟩
  · intro p hp
    rw [Finset.mem_product, mem_prodSpace, Finset.mem_powerset] at hp
    rw [mem_prodSpace]
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simpa [Fin.snoc_last] using hp.2
    · intro j'
      simpa [Fin.snoc_castSucc] using hp.1 j'
  · intro W _
    exact Fin.snoc_init_self W
  · intro p _
    ext j
    · simp [Fin.init_snoc]
    · simp [Fin.snoc_last]
  · intro W _
    rw [Fin.snoc_init_self]

private lemma sum_prodWeight_split_succ (V : Finset α) {n : ℕ} (ρ : Fin (n + 1) → ℝ)
    (F : (Fin n → Finset α) → Finset α → ℝ) :
    ∑ W ∈ prodSpace V (n + 1), prodWeight V ρ W * F (Fin.init W) (W (Fin.last n)) =
      ∑ W' ∈ prodSpace V n, prodWeight V (Fin.init ρ) W' *
        ∑ X ∈ V.powerset, bernProb V (ρ (Fin.last n)) X * F W' X := by
  rw [sum_prodSpace_succ]
  refine Finset.sum_congr rfl fun W' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [prodWeight_snoc, Fin.init_snoc, Fin.snoc_last, mul_assoc]

private lemma sum_prodWeight (V : Finset α) {n : ℕ} (ρ : Fin n → ℝ) :
    ∑ W ∈ prodSpace V n, prodWeight V ρ W = 1 := by
  induction n with
  | zero =>
    have hsp : prodSpace V 0 = {Fin.elim0} := by
      ext W
      simp only [mem_prodSpace, Finset.mem_singleton]
      constructor
      · intro _; ext j; exact j.elim0
      · intro _ j; exact j.elim0
    rw [hsp, Finset.sum_singleton]
    simp [prodWeight]
  | succ n ih =>
    have h := sum_prodWeight_split_succ V ρ (fun _ _ => (1 : ℝ))
    simp only [mul_one, sum_bernProb] at h
    rw [h, ih (Fin.init ρ)]

private lemma sum_prodWeight_prefix (V : Finset α) {m k : ℕ} (hk : k ≤ m)
    (ρ : Fin m → ℝ) (F : (Fin k → Finset α) → ℝ) :
    ∑ W ∈ prodSpace V m, prodWeight V ρ W * F (prefixFun k hk W) =
      ∑ W' ∈ prodSpace V k, prodWeight V (fun j => ρ (Fin.castLE hk j)) W' * F W' := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    refine Finset.sum_congr rfl fun W _ => ?_
    have hEq : prefixFun 0 hk W = W := by ext j; exact j.elim0
    have hρ : (fun j : Fin 0 => ρ (Fin.castLE hk j)) = ρ := by ext j; exact j.elim0
    rw [hEq, hρ]
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm
      refine Finset.sum_congr rfl fun W _ => ?_
      have hEq : prefixFun (m + 1) hk W = W := by ext j; simp [prefixFun]
      have hρ : (fun j : Fin (m + 1) => ρ (Fin.castLE hk j)) = ρ := by ext j; simp
      rw [hEq, hρ]
    · have hk' : k ≤ m := by omega
      have hpref : ∀ (W' : Fin m → Finset α) (X : Finset α),
          prefixFun k hk (Fin.snoc W' X) = prefixFun k hk' W' := by
        intro W' X
        ext j
        have hcast : Fin.castLE hk j = (Fin.castLE hk' j).castSucc := by
          ext; simp
        unfold prefixFun
        rw [hcast, Fin.snoc_castSucc]
      calc ∑ W ∈ prodSpace V (m + 1), prodWeight V ρ W * F (prefixFun k hk W)
          = ∑ W' ∈ prodSpace V m, ∑ X ∈ V.powerset,
              prodWeight V ρ (Fin.snoc W' X) * F (prefixFun k hk (Fin.snoc W' X)) :=
            sum_prodSpace_succ V _
        _ = ∑ W' ∈ prodSpace V m,
              (prodWeight V (Fin.init ρ) W' * F (prefixFun k hk' W')) *
                ∑ X ∈ V.powerset, bernProb V (ρ (Fin.last m)) X := by
            refine Finset.sum_congr rfl fun W' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun X _ => ?_
            rw [prodWeight_snoc, hpref]
            ring
        _ = ∑ W' ∈ prodSpace V m,
              prodWeight V (Fin.init ρ) W' * F (prefixFun k hk' W') := by
            refine Finset.sum_congr rfl fun W' _ => ?_
            rw [sum_bernProb, mul_one]
        _ = ∑ W' ∈ prodSpace V k,
              prodWeight V (fun j => Fin.init ρ (Fin.castLE hk' j)) W' * F W' :=
            ih hk' (Fin.init ρ)
        _ = ∑ W' ∈ prodSpace V k,
              prodWeight V (fun j => ρ (Fin.castLE hk j)) W' * F W' := by
            refine Finset.sum_congr rfl fun W' _ => ?_
            rfl

private lemma sum_prodWeight_unionAll (V : Finset α) {n : ℕ} (ρ : Fin n → ℝ)
    (f : Finset α → ℝ) :
    ∑ W ∈ prodSpace V n, prodWeight V ρ W * f (unionAll W) =
      ∑ U ∈ V.powerset, bernProb V (1 - ∏ j : Fin n, (1 - ρ j)) U * f U := by
  induction n generalizing f with
  | zero =>
    have hsp : prodSpace V 0 = {Fin.elim0} := by
      ext W
      simp only [mem_prodSpace, Finset.mem_singleton]
      constructor
      · intro _; ext j; exact j.elim0
      · intro _ j; exact j.elim0
    rw [hsp, Finset.sum_singleton]
    have hu : unionAll (Fin.elim0 : Fin 0 → Finset α) = ∅ := by
      ext a; simp [unionAll]
    have hw : prodWeight V ρ Fin.elim0 = 1 := by simp [prodWeight]
    rw [hu, hw, one_mul]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, sub_self]
    have hzero : ∀ U ∈ V.powerset, bernProb V 0 U * f U = if U = ∅ then f ∅ else 0 := by
      intro U hU
      have hUV : U ⊆ V := Finset.mem_powerset.1 hU
      by_cases hU0 : U = ∅
      · subst hU0
        simp [bernProb]
      · have hcard : U.card ≠ 0 := Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hU0)
        simp [bernProb, hUV, hU0, zero_pow hcard]
    rw [Finset.sum_congr rfl hzero, Finset.sum_ite_eq']
    simp
  | succ n ih =>
    calc ∑ W ∈ prodSpace V (n + 1), prodWeight V ρ W * f (unionAll W)
        = ∑ W' ∈ prodSpace V n, prodWeight V (Fin.init ρ) W' *
            ∑ X ∈ V.powerset, bernProb V (ρ (Fin.last n)) X * f (unionAll W' ∪ X) := by
          have h := sum_prodWeight_split_succ V ρ (fun W' X => f (unionAll W' ∪ X))
          rw [← h]
          refine Finset.sum_congr rfl fun W _ => ?_
          have hsnoc := Fin.snoc_init_self W
          have hu : unionAll W = unionAll (Fin.init W) ∪ W (Fin.last n) := by
            conv_lhs => rw [← hsnoc]
            exact unionAll_snoc (Fin.init W) (W (Fin.last n))
          rw [hu]
      _ = ∑ U₁ ∈ V.powerset,
            bernProb V (1 - ∏ j : Fin n, (1 - Fin.init ρ j)) U₁ *
              ∑ X ∈ V.powerset, bernProb V (ρ (Fin.last n)) X * f (U₁ ∪ X) :=
          ih (Fin.init ρ) (fun U₁ => ∑ X ∈ V.powerset, bernProb V (ρ (Fin.last n)) X * f (U₁ ∪ X))
      _ = ∑ U₁ ∈ V.powerset, ∑ X ∈ V.powerset,
            bernProb V (1 - ∏ j : Fin n, (1 - Fin.init ρ j)) U₁ *
              bernProb V (ρ (Fin.last n)) X * f (U₁ ∪ X) := by
          refine Finset.sum_congr rfl fun U₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun X _ => by ring
      _ = ∑ U ∈ V.powerset,
            bernProb V (1 - (1 - (1 - ∏ j : Fin n, (1 - Fin.init ρ j))) *
              (1 - ρ (Fin.last n))) U * f U :=
          bernProb_union_conv V _ _ f
      _ = ∑ U ∈ V.powerset,
            bernProb V (1 - ∏ j : Fin (n + 1), (1 - ρ j)) U * f U := by
          have hprod : (1 - (1 - (1 - ∏ j : Fin n, (1 - Fin.init ρ j))) *
              (1 - ρ (Fin.last n))) = 1 - ∏ j : Fin (n + 1), (1 - ρ j) := by
            rw [Fin.prod_univ_castSucc]
            simp only [Fin.init]
            ring
          rw [hprod]

/-! ## 3. Round Recursion and Cover Validity (Part 1) -/

private noncomputable def pickMin (ℋ : Finset (Finset α)) (W_curr S' : Finset α) : Finset α :=
  if h : S' ∈ ℋ then
    have hcands : (ℋ.filter fun H => H ⊆ W_curr ∪ S').Nonempty :=
      ⟨S', Finset.mem_filter.2 ⟨h, Finset.subset_union_right⟩⟩
    Classical.choose (Finset.exists_min_image (ℋ.filter fun H => H ⊆ W_curr ∪ S')
      (fun H => (H \ W_curr).card) hcands)
  else ∅

private noncomputable def stepT (ℋ : Finset (Finset α)) (W_curr S' : Finset α) : Finset α :=
  pickMin ℋ W_curr S' \ W_curr

private lemma pickMin_spec {ℋ : Finset (Finset α)} {W_curr S' : Finset α} (hS' : S' ∈ ℋ) :
    pickMin ℋ W_curr S' ∈ ℋ ∧
    pickMin ℋ W_curr S' ⊆ W_curr ∪ S' ∧
    ∀ H ∈ ℋ, H ⊆ W_curr ∪ S' → (stepT ℋ W_curr S').card ≤ (H \ W_curr).card := by
  have hcands : (ℋ.filter fun H => H ⊆ W_curr ∪ S').Nonempty :=
    ⟨S', Finset.mem_filter.2 ⟨hS', Finset.subset_union_right⟩⟩
  have hch := Classical.choose_spec (Finset.exists_min_image
    (ℋ.filter fun H => H ⊆ W_curr ∪ S') (fun H => (H \ W_curr).card) hcands)
  have hpm : pickMin ℋ W_curr S' = Classical.choose (Finset.exists_min_image
      (ℋ.filter fun H => H ⊆ W_curr ∪ S') (fun H => (H \ W_curr).card) hcands) := by
    simp [pickMin, hS']
  rcases hch with ⟨hmem, hmin⟩
  rcases Finset.mem_filter.1 hmem with ⟨hH, hsub⟩
  refine ⟨by rwa [hpm], by rwa [hpm], fun H hH' hsub' => ?_⟩
  unfold stepT
  rw [hpm]
  exact hmin H (Finset.mem_filter.2 ⟨hH', hsub'⟩)

private lemma stepT_subset {ℋ : Finset (Finset α)} {W_curr S' : Finset α} (hS' : S' ∈ ℋ) :
    stepT ℋ W_curr S' ⊆ S' := by
  have hsub := (pickMin_spec (W_curr := W_curr) hS').2.1
  intro x hx
  rcases Finset.mem_sdiff.1 hx with ⟨hx1, hx2⟩
  rcases Finset.mem_union.1 (hsub hx1) with hxW | hxS
  · exact absurd hxW hx2
  · exact hxS

private noncomputable def roundU_step (ℓ_next : ℕ) (ℋ : Finset (Finset α)) (W_curr : Finset α) :
    Finset (Finset α) :=
  (ℋ.image (stepT ℋ W_curr)).filter fun T => ℓ_next < T.card

private noncomputable def roundH_step (ℓ_next : ℕ) (ℋ : Finset (Finset α)) (W_curr : Finset α) :
    Finset (Finset α) :=
  (ℋ.image (stepT ℋ W_curr)).filter fun T => T.card ≤ ℓ_next

private noncomputable def stateH (ℱ : Finset (Finset α)) (r : ℕ) :
    ∀ k : ℕ, (Fin k → Finset α) → Finset (Finset α)
  | 0, _ => ℱ
  | k + 1, W => roundH_step (ell r (k + 1)) (stateH ℱ r k (Fin.init W)) (W (Fin.last k))

private noncomputable def roundU (ℱ : Finset (Finset α)) (r : ℕ) (k : ℕ)
    (W : Fin (k + 1) → Finset α) : Finset (Finset α) :=
  roundU_step (ell r (k + 1)) (stateH ℱ r k (Fin.init W)) (W (Fin.last k))

private lemma stateH_card_le {ℱ : Finset (Finset α)} {r : ℕ}
    (hbound : ∀ E ∈ ℱ, E.card ≤ r) :
    ∀ (k : ℕ) (W : Fin k → Finset α) (H : Finset α),
      H ∈ stateH ℱ r k W → H.card ≤ ell r k
  | 0, _, H, hH => by
    rw [ell_zero]
    exact hbound H hH
  | k + 1, W, H, hH => (Finset.mem_filter.1 hH).2

private lemma stateH_subset_V {V : Finset α} {ℱ : Finset (Finset α)} {r : ℕ}
    (hℱ : IsHypergraphOn V ℱ) :
    ∀ (k : ℕ) (W : Fin k → Finset α) (H : Finset α),
      H ∈ stateH ℱ r k W → H ⊆ V
  | 0, _, H, hH => (hℱ H hH).2
  | k + 1, W, H, hH => by
    rcases Finset.mem_image.1 (Finset.mem_filter.1 hH).1 with ⟨S', hS', rfl⟩
    exact (stepT_subset hS').trans (stateH_subset_V hℱ k (Fin.init W) S' hS')

private lemma stateH_witness (ℱ : Finset (Finset α)) (r : ℕ) :
    ∀ (k : ℕ) (W : Fin k → Finset α) (H : Finset α),
      H ∈ stateH ℱ r k W → ∃ E ∈ ℱ, E ⊆ H ∪ unionAll W
  | 0, W, H, hH => by
    exact ⟨H, hH, Finset.subset_union_left⟩
  | k + 1, W, H, hH => by
    rcases Finset.mem_image.1 (Finset.mem_filter.1 hH).1 with ⟨S', hS', rfl⟩
    have hpm_mem : pickMin (stateH ℱ r k (Fin.init W)) (W (Fin.last k)) S' ∈
        stateH ℱ r k (Fin.init W) := (pickMin_spec hS').1
    rcases stateH_witness ℱ r k (Fin.init W) _ hpm_mem with ⟨E, hE, hEsub⟩
    refine ⟨E, hE, ?_⟩
    have hu : unionAll W = unionAll (Fin.init W) ∪ W (Fin.last k) := by
      conv_lhs => rw [← Fin.snoc_init_self W]
      exact unionAll_snoc (Fin.init W) (W (Fin.last k))
    rw [hu]
    intro x hx
    rcases Finset.mem_union.1 (hEsub hx) with hxpm | hxinit
    · by_cases hxW : x ∈ W (Fin.last k)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hxW)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hxpm, hxW⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hxinit)

private lemma cover_or_stateH (ℱ : Finset (Finset α)) (r : ℕ) :
    ∀ (k : ℕ) (W : Fin k → Finset α) (E : Finset α), E ∈ ℱ →
      (∃ i : Fin k, ∃ T ∈ roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W),
        T.Nonempty ∧ T ⊆ E) ∨
      (∃ H ∈ stateH ℱ r k W, H ⊆ E)
  | 0, _, E, hE => Or.inr ⟨E, hE, Finset.Subset.refl E⟩
  | k + 1, W, E, hE => by
    rcases cover_or_stateH ℱ r k (Fin.init W) E hE with
      ⟨i, T, hT, hTne, hTE⟩ | ⟨S', hS', hS'E⟩
    · left
      refine ⟨i.castSucc, T, ?_, hTne, hTE⟩
      have hpref : prefixFun (i.val + 1) (Nat.lt_succ_of_lt i.isLt) W =
          prefixFun (i.val + 1) i.isLt (Fin.init W) := by
        ext j
        simp [prefixFun, Fin.init]
      simpa only [Fin.val_castSucc, hpref] using hT
    · set T := stepT (stateH ℱ r k (Fin.init W)) (W (Fin.last k)) S'
      have hTmem : T ∈ (stateH ℱ r k (Fin.init W)).image
          (stepT (stateH ℱ r k (Fin.init W)) (W (Fin.last k))) :=
        Finset.mem_image_of_mem _ hS'
      have hTE : T ⊆ E := (stepT_subset hS').trans hS'E
      by_cases hgt : ell r (k + 1) < T.card
      · left
        refine ⟨Fin.last k, T, ?_, Finset.card_pos.1 (by omega), hTE⟩
        have hpref : prefixFun (k + 1) le_rfl W = W := by
          ext j; simp [prefixFun]
        simp only [Fin.val_last, hpref, roundU, roundU_step, Finset.mem_filter]
        exact ⟨hTmem, hgt⟩
      · right
        refine ⟨T, Finset.mem_filter.2 ⟨hTmem, Nat.le_of_not_lt hgt⟩, hTE⟩

private lemma isCover_biUnion_roundU {V : Finset α} {ℱ : Finset (Finset α)} {r : ℕ}
    (hbound : ∀ E ∈ ℱ, E.card ≤ r)
    (W : Fin (Nat.log 2 r + 1) → Finset α)
    (hind : unionAll W ∈ indepSets V ℱ) :
    IsCover
      (Finset.univ.biUnion fun i : Fin (Nat.log 2 r + 1) =>
        roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W))
      ℱ := by
  intro E hE
  rcases cover_or_stateH ℱ r (Nat.log 2 r + 1) W E hE with
    ⟨i, T, hT, hTne, hTE⟩ | ⟨H, hH, _⟩
  · exact ⟨T, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hT⟩, hTne, hTE⟩
  · exfalso
    have hcard : H.card ≤ 0 := by
      simpa [ell_log_succ_eq_zero r] using stateH_card_le hbound (Nat.log 2 r + 1) W H hH
    have hH0 : H = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    rcases stateH_witness ℱ r (Nat.log 2 r + 1) W H hH with ⟨E', hE', hE'sub⟩
    rw [hH0, Finset.empty_union] at hE'sub
    exact (mem_indepSets.1 hind).2 E' hE' hE'sub

private lemma coverWeight_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Finset (Finset α))
    {q : ℝ} (hq : 0 ≤ q) :
    coverWeight q (s.biUnion f) ≤ ∑ i ∈ s, coverWeight q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coverWeight_empty]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (coverWeight_union_le hq _ _).trans (add_le_add le_rfl ih)

/-! ## 4. Per-Round Switching Bound (Part 2) -/

private noncomputable def roundCoeff (r : ℕ) (q ρ : ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc (ell r (k + 1) + 1) (ell r k),
    ((ell r k).choose t : ℝ) * (q * (1 - ρ) / ρ) ^ t

private lemma bernProb_sdiff_eq {V X Z : Finset α} {ρ : ℝ}
    (h0 : 0 < ρ) (h1 : ρ < 1) (hXZ : X ⊆ Z) (hZV : Z ⊆ V) :
    bernProb V ρ X = ((1 - ρ) / ρ) ^ (Z \ X).card * bernProb V ρ Z := by
  have hXV : X ⊆ V := hXZ.trans hZV
  have hcard : Z.card = X.card + (Z \ X).card := by
    have := Finset.card_sdiff_add_card_eq_card hXZ
    omega
  have hsub_card : V.card - X.card = (V.card - Z.card) + (Z \ X).card := by
    have hZV_card : Z.card ≤ V.card := Finset.card_le_card hZV
    omega
  simp only [bernProb, hXV, hZV, ↓reduceIte, hcard, hsub_card, div_pow, pow_add]
  have hρne : ρ ^ (Z \ X).card ≠ 0 := pow_ne_zero _ h0.ne'
  field_simp [hρne]

private lemma sum_powerset_filter_gt_le {S : Finset α} {ℓ_prev ℓ_next : ℕ} {c : ℝ}
    (hS : S.card ≤ ℓ_prev) (hc : 0 ≤ c) :
    ∑ T ∈ S.powerset.filter (fun T => ℓ_next < T.card), c ^ T.card ≤
      ∑ t ∈ Finset.Icc (ℓ_next + 1) ℓ_prev, (ℓ_prev.choose t : ℝ) * c ^ t := by
  have hpart : S.powerset.filter (fun T => ℓ_next < T.card) =
      (Finset.Icc (ℓ_next + 1) S.card).biUnion (fun t => S.powersetCard t) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hTS, hlt⟩
      exact ⟨T.card, ⟨hlt, Finset.card_le_card hTS⟩, hTS, rfl⟩
    · rintro ⟨t, ⟨hlt, _⟩, hTS, rfl⟩
      exact ⟨hTS, hlt⟩
  rw [hpart, Finset.sum_biUnion]
  · have hcongr : ∑ t ∈ Finset.Icc (ℓ_next + 1) S.card, ∑ T ∈ S.powersetCard t, c ^ T.card =
        ∑ t ∈ Finset.Icc (ℓ_next + 1) S.card, (S.card.choose t : ℝ) * c ^ t := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hinner : ∑ T ∈ S.powersetCard t, c ^ T.card = ∑ _T ∈ S.powersetCard t, c ^ t :=
        Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_powersetCard.1 hT).2]
      rw [hinner, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    rw [hcongr]
    calc ∑ t ∈ Finset.Icc (ℓ_next + 1) S.card, (S.card.choose t : ℝ) * c ^ t
        ≤ ∑ t ∈ Finset.Icc (ℓ_next + 1) S.card, (ℓ_prev.choose t : ℝ) * c ^ t := by
          refine Finset.sum_le_sum fun t _ => ?_
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.choose_le_choose t hS) (pow_nonneg hc t)
      _ ≤ ∑ t ∈ Finset.Icc (ℓ_next + 1) ℓ_prev, (ℓ_prev.choose t : ℝ) * c ^ t := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hS) ?_
          intro t _ _
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hc t)
  · intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T h1 h2
    exact hne ((Finset.mem_powersetCard.1 h1).2.symm.trans (Finset.mem_powersetCard.1 h2).2)

private lemma switching_step_bound {V : Finset α} {ℋ : Finset (Finset α)}
    {ℓ_prev ℓ_next : ℕ} {q ρ : ℝ}
    (hℋV : ∀ H ∈ ℋ, H ⊆ V) (hℋcard : ∀ H ∈ ℋ, H.card ≤ ℓ_prev)
    (hq : 0 < q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∑ X ∈ V.powerset, bernProb V ρ X * coverWeight q (roundU_step ℓ_next ℋ X) ≤
      (∑ t ∈ Finset.Icc (ℓ_next + 1) ℓ_prev,
          (ℓ_prev.choose t : ℝ) * (q * (1 - ρ) / ρ) ^ t) *
        ∑ Z ∈ V.powerset.filter (fun Z => Z ∉ indepSets V ℋ), bernProb V ρ Z := by
  classical
  let ℬ := V.powerset.filter fun Z => Z ∉ indepSets V ℋ
  -- For each Z ∈ ℬ, pick one hyperedge S*(Z) ∈ ℋ contained in Z.
  let Sstar : Finset α → Finset α := fun Z =>
    if h : ∃ H ∈ ℋ, H ⊆ Z then Classical.choose h else ∅
  have hSstar : ∀ Z ∈ ℬ, Sstar Z ∈ ℋ ∧ Sstar Z ⊆ Z := by
    intro Z hZ
    rcases Finset.mem_filter.1 hZ with ⟨hZV, hnotind⟩
    have hex : ∃ H ∈ ℋ, H ⊆ Z := by
      by_contra hno
      push Not at hno
      exact hnotind (mem_indepSets.2 ⟨Finset.mem_powerset.1 hZV, hno⟩)
    simpa [Sstar, hex] using Classical.choose_spec hex
  let S₁ := V.powerset.sigma fun X => roundU_step ℓ_next ℋ X
  let S₂ := ℬ.sigma fun Z => (Sstar Z).powerset.filter fun T => ℓ_next < T.card
  let φ : (Σ _ : Finset α, Finset α) → (Σ _ : Finset α, Finset α) :=
    fun p => ⟨p.1 ∪ p.2, p.2⟩
  have hφ_maps : ∀ p ∈ S₁, φ p ∈ S₂ := by
    intro p hp
    rcases Finset.mem_sigma.1 hp with ⟨hXV, hT⟩
    rcases Finset.mem_filter.1 hT with ⟨hTim, hTcard⟩
    rcases Finset.mem_image.1 hTim with ⟨S', hS', hTeq⟩
    have hpm := pickMin_spec (W_curr := p.1) hS'
    have hTV : p.2 ⊆ V := by
      rw [← hTeq]
      exact (stepT_subset hS').trans (hℋV S' hS')
    have hZV : p.1 ∪ p.2 ⊆ V := Finset.union_subset (Finset.mem_powerset.1 hXV) hTV
    have hpm_sub_Z : pickMin ℋ p.1 S' ⊆ p.1 ∪ p.2 := by
      intro x hx
      by_cases hx1 : x ∈ p.1
      · exact Finset.mem_union_left _ hx1
      · exact Finset.mem_union_right _ (hTeq ▸ Finset.mem_sdiff.2 ⟨hx, hx1⟩)
    have hZℬ : p.1 ∪ p.2 ∈ ℬ := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hZV, fun hind => ?_⟩
      exact (mem_indepSets.1 hind).2 _ hpm.1 hpm_sub_Z
    have hSst := hSstar (p.1 ∪ p.2) hZℬ
    have hSst_sub_XS' : Sstar (p.1 ∪ p.2) ⊆ p.1 ∪ S' := by
      refine hSst.2.trans (Finset.union_subset_union_right ?_)
      rw [← hTeq]
      exact stepT_subset hS'
    have hsdiff_sub : Sstar (p.1 ∪ p.2) \ p.1 ⊆ p.2 := by
      intro x hx
      rcases Finset.mem_sdiff.1 hx with ⟨hxS, hxn1⟩
      rcases Finset.mem_union.1 (hSst.2 hxS) with hx1 | hx2
      · exact absurd hx1 hxn1
      · exact hx2
    have hcard_le : p.2.card ≤ (Sstar (p.1 ∪ p.2) \ p.1).card := by
      calc p.2.card = (stepT ℋ p.1 S').card := by rw [← hTeq]
        _ ≤ (Sstar (p.1 ∪ p.2) \ p.1).card := hpm.2.2 _ hSst.1 hSst_sub_XS'
    have hsdiff_eq : Sstar (p.1 ∪ p.2) \ p.1 = p.2 :=
      Finset.eq_of_subset_of_card_le hsdiff_sub hcard_le
    have hTsub : p.2 ⊆ Sstar (p.1 ∪ p.2) := by
      calc p.2 = Sstar (p.1 ∪ p.2) \ p.1 := hsdiff_eq.symm
        _ ⊆ Sstar (p.1 ∪ p.2) := Finset.sdiff_subset
    exact Finset.mem_sigma.2 ⟨hZℬ, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hTsub, hTcard⟩⟩
  have hφ_inj : Set.InjOn φ ↑S₁ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hdisj : ∀ p ∈ S₁, Disjoint p.1 p.2 := by
      intro p hp
      rcases Finset.mem_sigma.1 hp with ⟨_, hT⟩
      rcases Finset.mem_image.1 (Finset.mem_filter.1 hT).1 with ⟨S', _, hTeq⟩
      rw [← hTeq]
      unfold stepT
      exact Finset.disjoint_sdiff
    have h2 : p₁.2 = p₂.2 := by
      simpa [φ] using congrArg Sigma.snd heq
    have hu : p₁.1 ∪ p₁.2 = p₂.1 ∪ p₂.2 := by
      simpa [φ] using congrArg Sigma.fst heq
    have h1 : p₁.1 = p₂.1 := by
      have d1 := hdisj p₁ hp₁
      have d2 := hdisj p₂ hp₂
      calc p₁.1 = (p₁.1 ∪ p₁.2) \ p₁.2 := (Finset.union_sdiff_cancel_right d1).symm
        _ = (p₂.1 ∪ p₂.2) \ p₂.2 := by rw [hu, h2]
        _ = p₂.1 := Finset.union_sdiff_cancel_right d2
    cases p₁; cases p₂
    simp only at h1 h2
    subst h1; subst h2; rfl
  have hc0 : 0 ≤ q * (1 - ρ) / ρ := div_nonneg (mul_nonneg hq.le (sub_nonneg.2 hρ1.le)) hρ0.le
  calc ∑ X ∈ V.powerset, bernProb V ρ X * coverWeight q (roundU_step ℓ_next ℋ X)
      = ∑ p ∈ S₁, bernProb V ρ p.1 * q ^ p.2.card := by
        dsimp only [S₁]
        rw [Finset.sum_sigma (f := fun p : (Σ _ : Finset α, Finset α) =>
          bernProb V ρ p.1 * q ^ p.2.card)]
        refine Finset.sum_congr rfl fun X _ => ?_
        unfold coverWeight
        rw [Finset.mul_sum]
    _ = ∑ p ∈ S₁, bernProb V ρ (φ p).1 * (q * (1 - ρ) / ρ) ^ (φ p).2.card := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rcases Finset.mem_sigma.1 hp with ⟨hXV, hT⟩
        rcases Finset.mem_image.1 (Finset.mem_filter.1 hT).1 with ⟨S', hS', hTeq⟩
        have hdisj : Disjoint p.1 p.2 := by
          rw [← hTeq]; unfold stepT; exact Finset.disjoint_sdiff
        have hTV : p.2 ⊆ V := by
          rw [← hTeq]; exact (stepT_subset hS').trans (hℋV S' hS')
        have hZV : p.1 ∪ p.2 ⊆ V := Finset.union_subset (Finset.mem_powerset.1 hXV) hTV
        have hsdiff : (p.1 ∪ p.2) \ p.1 = p.2 := Finset.union_sdiff_cancel_left hdisj
        have hb := bernProb_sdiff_eq hρ0 hρ1 (Finset.subset_union_left : p.1 ⊆ p.1 ∪ p.2) hZV
        rw [hsdiff] at hb
        simp only [φ]
        rw [hb, mul_div_assoc, mul_pow]
        ring
    _ = ∑ q_p ∈ S₁.image φ, bernProb V ρ q_p.1 * (q * (1 - ρ) / ρ) ^ q_p.2.card :=
        (Finset.sum_image (f := fun q_p : (Σ _ : Finset α, Finset α) =>
          bernProb V ρ q_p.1 * (q * (1 - ρ) / ρ) ^ q_p.2.card) hφ_inj).symm
    _ ≤ ∑ q_p ∈ S₂, bernProb V ρ q_p.1 * (q * (1 - ρ) / ρ) ^ q_p.2.card := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hφ_maps) ?_
        intro q_p _ _
        exact mul_nonneg (bernProb_nonneg V hρ0.le hρ1.le _) (pow_nonneg hc0 _)
    _ = ∑ Z ∈ ℬ, bernProb V ρ Z *
          ∑ T ∈ (Sstar Z).powerset.filter (fun T => ℓ_next < T.card),
            (q * (1 - ρ) / ρ) ^ T.card := by
        dsimp only [S₂]
        rw [Finset.sum_sigma (f := fun p : (Σ _ : Finset α, Finset α) =>
          bernProb V ρ p.1 * (q * (1 - ρ) / ρ) ^ p.2.card)]
        refine Finset.sum_congr rfl fun Z _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ Z ∈ ℬ, bernProb V ρ Z *
          ∑ t ∈ Finset.Icc (ℓ_next + 1) ℓ_prev,
            (ℓ_prev.choose t : ℝ) * (q * (1 - ρ) / ρ) ^ t := by
        refine Finset.sum_le_sum fun Z hZ => ?_
        exact mul_le_mul_of_nonneg_left
          (sum_powerset_filter_gt_le (hℋcard _ (hSstar Z hZ).1) hc0)
          (bernProb_nonneg V hρ0.le hρ1.le Z)
    _ = (∑ t ∈ Finset.Icc (ℓ_next + 1) ℓ_prev,
            (ℓ_prev.choose t : ℝ) * (q * (1 - ρ) / ρ) ^ t) *
          ∑ Z ∈ ℬ, bernProb V ρ Z := by
        rw [← Finset.sum_mul, mul_comm]

/-! ## 5. Analytic and Numerical Bounds (Part 3) -/

private lemma neg_log_one_sub_le {u : ℝ} (_h0 : 0 < u) (h1 : u < 1) :
    - Real.log (1 - u) ≤ u / (1 - u) := by
  have h1u : 0 < 1 - u := sub_pos.2 h1
  have hinv : 0 < (1 - u)⁻¹ := inv_pos.2 h1u
  have h := Real.log_le_sub_one_of_pos hinv
  rw [Real.log_inv] at h
  have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1u.ne']; ring
  linarith

private lemma neg_log_one_sub_div_le {ρ₀ : ℝ} (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 2 / 3) :
    - Real.log (1 - ρ₀) / ρ₀ ≤ (3 / 2 : ℝ) * Real.log 3 := by
  let f : ℝ → ℝ := fun u => - Real.log (1 - u) / u
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f ((u / (1 - u) + Real.log (1 - u)) / u ^ 2) u := by
    intro u hu
    have hu0 : u ≠ 0 := hu.1.ne'
    have h1u : 1 - u ≠ 0 := (sub_pos.2 hu.2).ne'
    have hlog : HasDerivAt (fun x => - Real.log (1 - x)) (1 / (1 - u)) u := by
      have h1 : HasDerivAt (fun x => 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
      have h2 : HasDerivAt (fun x => Real.log (1 - x)) ((-1) / (1 - u)) u := h1.log h1u
      convert h2.neg using 1
      ring
    have hdiv := hlog.div (hasDerivAt_id u) hu0
    have hfeq : ((fun x => - Real.log (1 - x)) / id) = f := by funext x; rfl
    rw [hfeq] at hdiv
    convert hdiv using 1
    simp only [id_eq]
    field_simp [hu0, h1u]
    ring
  have hmono : MonotoneOn f (Set.Ioo (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hu
      rw [(hderiv u hu').deriv]
      have hnum : 0 ≤ u / (1 - u) + Real.log (1 - u) := by
        linarith [neg_log_one_sub_le hu'.1 hu'.2]
      exact div_nonneg hnum (sq_nonneg u)
  have hle := hmono ⟨hρ0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hρ1
  have hval : f (2 / 3 : ℝ) = (3 / 2 : ℝ) * Real.log 3 := by
    have h13 : (1 : ℝ) - 2 / 3 = (3 : ℝ)⁻¹ := by norm_num
    simp only [f, h13, Real.log_inv]
    ring
  simpa only [f, hval] using hle

private lemma log_three_lt : Real.log 3 < (1.1062 : ℝ) := by
  have h81 : Real.log (81 / 64 : ℝ) ≤ 81 / 64 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have h4 : 4 * Real.log 3 = 6 * Real.log 2 + Real.log (81 / 64 : ℝ) := by
    have h1 : (81 : ℝ) = 3 ^ 4 := by norm_num
    have h2 : (64 : ℝ) = 2 ^ 6 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h1, h2, Real.log_pow, Real.log_pow]
    push_cast
    ring
  linarith [Real.log_two_lt_d9]

private lemma sum_Ico_pow_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (n : ℕ) :
    ∑ k ∈ Finset.Ico 2 n, y ^ k ≤ y ^ 2 / (1 - y) := by
  have hsub : Finset.Ico 2 n ⊆ (Finset.range n).image (· + 2) := by
    intro k hk
    rcases Finset.mem_Ico.1 hk with ⟨h2, hn⟩
    exact Finset.mem_image.2 ⟨k - 2, Finset.mem_range.2 (by omega), by omega⟩
  calc ∑ k ∈ Finset.Ico 2 n, y ^ k
      ≤ ∑ k ∈ (Finset.range n).image (· + 2), y ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => pow_nonneg hy0 k)
    _ = ∑ j ∈ Finset.range n, y ^ (j + 2) :=
        Finset.sum_image (fun a _ b _ h => by omega)
    _ = y ^ 2 * ∑ j ∈ Finset.range n, y ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [pow_add, mul_comm]
    _ = y ^ 2 * ((1 - y ^ n) / (1 - y)) := by
        rw [geom_sum_eq hy1.ne]
        have hneg : (y ^ n - 1) / (y - 1) = (1 - y ^ n) / (1 - y) := by
          field_simp [sub_ne_zero.2 hy1.ne, sub_ne_zero.2 hy1.ne']
          ring
        rw [hneg]
    _ ≤ y ^ 2 * (1 / (1 - y)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg y)
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hy0 n]) (sub_pos.2 hy1).le
    _ = y ^ 2 / (1 - y) := by ring

private lemma numerical_coeff_bound {N r : ℕ} {q ρ₀ : ℝ}
    (hN : 2 ≤ N) (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hq : 0 < q) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 2 / 3)
    (hL : 40000 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.exp 1 * (r : ℝ)) ≤ ρ₀ / q) :
    (- Real.log (1 - ρ₀)) *
      ∑ i : Fin (Nat.log 2 r + 1),
        roundCoeff r q (roundRho (Nat.log 2 r + 1) ρ₀ i) i.val ≤
      (6 / 5 : ℝ) * q := by
  set m := Nat.log 2 r + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hρ_lt1 : ρ₀ < 1 := by linarith
  have hlog_pos : 0 < - Real.log (1 - ρ₀) := by
    have := Real.log_neg (sub_pos.2 hρ_lt1) (by linarith : 1 - ρ₀ < 1)
    linarith
  have hlog_le_log3 : - Real.log (1 - ρ₀) ≤ Real.log 3 := by
    have h13 : (3 : ℝ)⁻¹ ≤ 1 - ρ₀ := by linarith
    have := Real.log_le_log (by norm_num) h13
    rw [Real.log_inv] at this
    linarith
  -- Final round bound
  let iLast : Fin m := ⟨m - 1, by omega⟩
  have hLast_bound : (- Real.log (1 - ρ₀)) *
      roundCoeff r q (roundRho m ρ₀ iLast) iLast.val ≤
      ((20 + Real.log 3) / 19 : ℝ) * q := by
    have hℓ1 : ell r iLast.val = 1 := by
      simpa [iLast, m] using ell_log_eq_one hr1
    have hℓ0 : ell r (iLast.val + 1) = 0 := by
      simpa [iLast, m] using ell_log_succ_eq_zero r
    have hρlast : roundRho m ρ₀ iLast = (19 / 20 : ℝ) * ρ₀ := by
      simp [roundRho, iLast, m]
    have hcoeff : roundCoeff r q (roundRho m ρ₀ iLast) iLast.val =
        (20 / 19 : ℝ) * ((1 - ρ₀) / ρ₀ + 1 / 20) * q := by
      unfold roundCoeff
      rw [hℓ1, hℓ0, hρlast]
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self,
        Nat.cast_one, one_mul, pow_one]
      field_simp [hρ0.ne']
      ring
    rw [hcoeff]
    have h1 : ((1 - ρ₀) / ρ₀) * (- Real.log (1 - ρ₀)) ≤ 1 := by
      have h := neg_log_one_sub_le hρ0 hρ_lt1
      have h1u : 0 < 1 - ρ₀ := sub_pos.2 hρ_lt1
      calc ((1 - ρ₀) / ρ₀) * (- Real.log (1 - ρ₀))
          ≤ ((1 - ρ₀) / ρ₀) * (ρ₀ / (1 - ρ₀)) :=
            mul_le_mul_of_nonneg_left h (div_nonneg h1u.le hρ0.le)
        _ = 1 := by field_simp [hρ0.ne', h1u.ne']
    have h2 : (- Real.log (1 - ρ₀)) * ((20 / 19 : ℝ) * ((1 - ρ₀) / ρ₀ + 1 / 20) * q) =
        (20 / 19 : ℝ) * (((1 - ρ₀) / ρ₀) * (- Real.log (1 - ρ₀)) +
          (1 / 20 : ℝ) * (- Real.log (1 - ρ₀))) * q := by ring
    rw [h2]
    have h3 : (20 / 19 : ℝ) * (((1 - ρ₀) / ρ₀) * (- Real.log (1 - ρ₀)) +
        (1 / 20 : ℝ) * (- Real.log (1 - ρ₀))) ≤ (20 + Real.log 3) / 19 := by
      linarith
    exact mul_le_mul_of_nonneg_right h3 hq.le
  -- Case m = 1 vs m ≥ 2
  by_cases hm_eq : m = 1
  · have hsum : ∑ i : Fin m, roundCoeff r q (roundRho m ρ₀ i) i.val =
        roundCoeff r q (roundRho m ρ₀ iLast) iLast.val := by
      have huniv : (Finset.univ : Finset (Fin m)) = {iLast} := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext; simp only [iLast]; omega
      rw [huniv, Finset.sum_singleton]
    rw [hsum]
    calc (- Real.log (1 - ρ₀)) * roundCoeff r q (roundRho m ρ₀ iLast) iLast.val
        ≤ ((20 + Real.log 3) / 19 : ℝ) * q := hLast_bound
      _ ≤ (6 / 5 : ℝ) * q := by
          refine mul_le_mul_of_nonneg_right ?_ hq.le
          linarith [log_three_lt]
  · -- Case m ≥ 2 (hence r ≥ 2)
    have hm2 : 2 ≤ m := by omega
    have hlogr_pos : 1 ≤ Nat.log 2 r := by omega
    have hr2 : 2 ≤ r := by
      have h := Nat.pow_log_le_self 2 (by omega : r ≠ 0)
      have h2 : 2 ^ 1 ≤ 2 ^ Nat.log 2 r := Nat.pow_le_pow_right (by decide) hlogr_pos
      omega
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2_pos hlogN_ge
    have hlog_er_ge : 1 + Real.log 2 ≤ Real.log (Real.exp 1 * (r : ℝ)) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (Nat.cast_pos.2 (by omega)).ne', Real.log_exp]
      linarith [Real.log_le_log (by norm_num) (by exact_mod_cast hr2 : (2 : ℝ) ≤ (r : ℝ))]
    have hL_low : 40000 * (Real.log (N : ℝ)) ^ 2 * (1 + Real.log 2) ≤ ρ₀ / q := by
      calc 40000 * (Real.log (N : ℝ)) ^ 2 * (1 + Real.log 2)
          ≤ 40000 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.exp 1 * (r : ℝ)) := by
            gcongr
        _ ≤ ρ₀ / q := hL
    have hL_pos : 0 < ρ₀ / q := div_pos hρ0 hq
    -- Bound m - 1 ≤ ln N / ln 2
    have hm_sub_le : ((m - 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      have hpow : (2 : ℝ) ^ (m - 1) ≤ (N : ℝ) := by
        have h1 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
        have h2 : 2 ^ (m - 1) ≤ N := by simpa [m] using h1.trans hrN
        exact_mod_cast h2
      have hlog := Real.log_le_log (pow_pos (by norm_num) _) hpow
      rw [Real.log_pow] at hlog
      exact (le_div_iff₀ hlog2_pos).2 hlog
    -- Define x := 20 * (m - 1) / (ρ₀ / q)
    let x : ℝ := 20 * ((m - 1 : ℕ) : ℝ) / (ρ₀ / q)
    have hx_pos : 0 < x := by
      have hcast : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
      positivity
    have hx_lt : x < (1 / 100 : ℝ) := by
      have h1 : x ≤ 20 * (Real.log (N : ℝ) / Real.log 2) /
          (40000 * (Real.log (N : ℝ)) ^ 2 * (1 + Real.log 2)) := by
        refine div_le_div₀ (by positivity) (by linarith) (by positivity) hL_low
      have h2 : 20 * (Real.log (N : ℝ) / Real.log 2) /
          (40000 * (Real.log (N : ℝ)) ^ 2 * (1 + Real.log 2)) =
          1 / (2000 * Real.log 2 * Real.log (N : ℝ) * (1 + Real.log 2)) := by
        field_simp [hlog2_pos.ne', hlogN_pos.ne']
        ring
      have h3 : 1 / (2000 * Real.log 2 * Real.log (N : ℝ) * (1 + Real.log 2)) ≤
          1 / (2000 * (Real.log 2) ^ 2 * (1 + Real.log 2)) := by
        have hden : 2000 * (Real.log 2) ^ 2 * (1 + Real.log 2) ≤
            2000 * Real.log 2 * Real.log (N : ℝ) * (1 + Real.log 2) := by
          nlinarith [hlog2_pos, hlogN_ge]
        exact one_div_le_one_div_of_le (by positivity) hden
      have h4 : (100 : ℝ) < 2000 * (Real.log 2) ^ 2 * (1 + Real.log 2) := by
        have hlt := Real.log_two_gt_d9
        nlinarith
      have h5 : 1 / (2000 * (Real.log 2) ^ 2 * (1 + Real.log 2)) < 1 / 100 :=
        one_div_lt_one_div_of_lt (by norm_num) h4
      linarith
    -- For every i ≠ iLast, q * (1 - roundRho i) / roundRho i ≤ x
    have hratio_le : ∀ i : Fin m, i ≠ iLast →
        q * (1 - roundRho m ρ₀ i) / roundRho m ρ₀ i ≤ x := by
      intro i hi
      have hne_val : i.val + 1 ≠ m := by
        intro heq; apply hi; ext; simp only [iLast]; omega
      have hρi : roundRho m ρ₀ i = ρ₀ / (20 * ((m - 1 : ℕ) : ℝ)) := by
        simp [roundRho, hne_val]
      have hρi_pos : 0 < roundRho m ρ₀ i := roundRho_pos hρ0 i
      have hq_div : q / roundRho m ρ₀ i = x := by
        rw [hρi]
        dsimp only [x]
        have hcast_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp [hρ0.ne', hq.ne', hcast_ne]
      calc q * (1 - roundRho m ρ₀ i) / roundRho m ρ₀ i
          ≤ q * 1 / roundRho m ρ₀ i := by
            gcongr; linarith
        _ = q / roundRho m ρ₀ i := by ring
        _ = x := hq_div
    -- Split earlier rounds into penultimate iPenult = m - 2 and early I_early = {i | i + 2 < m}
    let iPenult : Fin m := ⟨m - 2, by omega⟩
    have hiPenult_ne : iPenult ≠ iLast := by
      intro h
      have := congrArg Fin.val h
      simp only [iPenult, iLast] at this
      omega
    have hPenult_bound : roundCoeff r q (roundRho m ρ₀ iPenult) iPenult.val ≤
        3 * x ^ 2 + x ^ 3 := by
      have hℓ_next : ell r (iPenult.val + 1) = 1 := by
        have heq : iPenult.val + 1 = Nat.log 2 r := by simp [iPenult, m]; omega
        rw [heq]; exact ell_log_eq_one hr1
      have hℓ_prev_le : ell r iPenult.val ≤ 3 := by
        have h := ell_le_two_mul_succ_add_one r iPenult.val
        omega
      have hc0 : 0 ≤ q * (1 - roundRho m ρ₀ iPenult) / roundRho m ρ₀ iPenult :=
        div_nonneg (mul_nonneg hq.le (sub_nonneg.2 (roundRho_lt_one hρ0 hρ_lt1 iPenult).le))
          (roundRho_pos hρ0 iPenult).le
      have hc_le : q * (1 - roundRho m ρ₀ iPenult) / roundRho m ρ₀ iPenult ≤ x :=
        hratio_le iPenult hiPenult_ne
      calc roundCoeff r q (roundRho m ρ₀ iPenult) iPenult.val
          ≤ ∑ t ∈ Finset.Icc 2 (ell r iPenult.val), ((ell r iPenult.val).choose t : ℝ) * x ^ t := by
            unfold roundCoeff
            rw [hℓ_next]
            refine Finset.sum_le_sum fun t _ => ?_
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hc_le t) (Nat.cast_nonneg _)
        _ ≤ ∑ t ∈ Finset.Icc 2 3, ((3 : ℕ).choose t : ℝ) * x ^ t := by
            calc ∑ t ∈ Finset.Icc 2 (ell r iPenult.val), ((ell r iPenult.val).choose t : ℝ) * x ^ t
                ≤ ∑ t ∈ Finset.Icc 2 (ell r iPenult.val), ((3 : ℕ).choose t : ℝ) * x ^ t := by
                  refine Finset.sum_le_sum fun t _ => ?_
                  exact mul_le_mul_of_nonneg_right
                    (by exact_mod_cast Nat.choose_le_choose t hℓ_prev_le) (pow_nonneg hx_pos.le t)
              _ ≤ ∑ t ∈ Finset.Icc 2 3, ((3 : ℕ).choose t : ℝ) * x ^ t := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hℓ_prev_le) ?_
                  intro t _ _
                  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx_pos.le t)
        _ = 3 * x ^ 2 + x ^ 3 := by
            have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
            rw [hIcc, Finset.sum_pair (by decide)]
            norm_num
    -- Early rounds I_early = (univ.erase iLast).erase iPenult
    let I_early := (Finset.univ.erase iLast).erase iPenult
    have hEarly_bound : ∑ i ∈ I_early, roundCoeff r q (roundRho m ρ₀ i) i.val ≤ 64 * x ^ 3 := by
      have hterm : ∀ i ∈ I_early,
          roundCoeff r q (roundRho m ρ₀ i) i.val ≤
            2 * x * (4 * x) ^ (ell r (i.val + 1)) := by
        intro i hi
        have hi_ne_last : i ≠ iLast := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
        have hc0 : 0 ≤ q * (1 - roundRho m ρ₀ i) / roundRho m ρ₀ i :=
          div_nonneg (mul_nonneg hq.le (sub_nonneg.2 (roundRho_lt_one hρ0 hρ_lt1 i).le))
            (roundRho_pos hρ0 i).le
        have hc_le : q * (1 - roundRho m ρ₀ i) / roundRho m ρ₀ i ≤ x :=
          hratio_le i hi_ne_last
        have hx1 : x ≤ 1 := by linarith
        calc roundCoeff r q (roundRho m ρ₀ i) i.val
            ≤ ∑ t ∈ Finset.Icc (ell r (i.val + 1) + 1) (ell r i.val),
                ((ell r i.val).choose t : ℝ) * x ^ (ell r (i.val + 1) + 1) := by
              unfold roundCoeff
              refine Finset.sum_le_sum fun t ht => ?_
              have ht_ge : ell r (i.val + 1) + 1 ≤ t := (Finset.mem_Icc.1 ht).1
              have hpow : (q * (1 - roundRho m ρ₀ i) / roundRho m ρ₀ i) ^ t ≤
                  x ^ (ell r (i.val + 1) + 1) :=
                (pow_le_pow_left₀ hc0 hc_le t).trans (pow_le_pow_of_le_one hx_pos.le hx1 ht_ge)
              exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
          _ = (∑ t ∈ Finset.Icc (ell r (i.val + 1) + 1) (ell r i.val),
                ((ell r i.val).choose t : ℝ)) * x ^ (ell r (i.val + 1) + 1) := by
              rw [← Finset.sum_mul]
          _ ≤ (2 : ℝ) ^ (ell r i.val) * x ^ (ell r (i.val + 1) + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx_pos.le _)
              have hsub : Finset.Icc (ell r (i.val + 1) + 1) (ell r i.val) ⊆
                  Finset.range (ell r i.val + 1) := by
                intro t ht
                exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 ht).2)
              have hnat : ∑ t ∈ Finset.Icc (ell r (i.val + 1) + 1) (ell r i.val),
                  (ell r i.val).choose t ≤ 2 ^ (ell r i.val) := by
                calc ∑ t ∈ Finset.Icc (ell r (i.val + 1) + 1) (ell r i.val),
                      (ell r i.val).choose t
                    ≤ ∑ t ∈ Finset.range (ell r i.val + 1), (ell r i.val).choose t :=
                      Finset.sum_le_sum_of_subset hsub
                  _ = 2 ^ (ell r i.val) := Nat.sum_range_choose _
              exact_mod_cast hnat
          _ ≤ (2 : ℝ) ^ (2 * ell r (i.val + 1) + 1) * x ^ (ell r (i.val + 1) + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx_pos.le _)
              exact pow_le_pow_right₀ (by norm_num) (ell_le_two_mul_succ_add_one r i.val)
          _ = 2 * x * (4 * x) ^ (ell r (i.val + 1)) := by
              rw [pow_succ, pow_succ, pow_mul, mul_pow]
              norm_num
              ring
      have hinj : Set.InjOn (fun i : Fin m => ell r (i.val + 1)) ↑I_early := by
        intro i₁ hi₁ i₂ hi₂ heq
        have hlt1 : i₁.val + 1 < Nat.log 2 r := by
          have h1 : i₁ ≠ iPenult := (Finset.mem_erase.1 hi₁).1
          have h2 : i₁ ≠ iLast := (Finset.mem_erase.1 (Finset.mem_erase.1 hi₁).2).1
          have hv1 : i₁.val ≠ m - 2 := fun h => h1 (Fin.ext h)
          have hv2 : i₁.val ≠ m - 1 := fun h => h2 (Fin.ext h)
          omega
        have hlt2 : i₂.val + 1 < Nat.log 2 r := by
          have h1 : i₂ ≠ iPenult := (Finset.mem_erase.1 hi₂).1
          have h2 : i₂ ≠ iLast := (Finset.mem_erase.1 (Finset.mem_erase.1 hi₂).2).1
          have hv1 : i₂.val ≠ m - 2 := fun h => h1 (Fin.ext h)
          have hv2 : i₂.val ≠ m - 1 := fun h => h2 (Fin.ext h)
          omega
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact (ell_strictAnti hr1 (by omega) (by omega)).ne heq.symm
        · exact (ell_strictAnti hr1 (by omega) (by omega)).ne heq
      have hmaps : ∀ i ∈ I_early, ell r (i.val + 1) ∈ Finset.Ico 2 (r + 1) := by
        intro i hi
        have h1 : i ≠ iPenult := (Finset.mem_erase.1 hi).1
        have h2 : i ≠ iLast := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
        have hv1 : i.val ≠ m - 2 := fun h => h1 (Fin.ext h)
        have hv2 : i.val ≠ m - 1 := fun h => h2 (Fin.ext h)
        refine Finset.mem_Ico.2 ⟨ell_ge_two hr1 (by omega), ?_⟩
        exact Nat.lt_succ_of_le (Nat.div_le_self r _)
      calc ∑ i ∈ I_early, roundCoeff r q (roundRho m ρ₀ i) i.val
          ≤ ∑ i ∈ I_early, 2 * x * (4 * x) ^ (ell r (i.val + 1)) :=
            Finset.sum_le_sum hterm
        _ = 2 * x * ∑ i ∈ I_early, (4 * x) ^ (ell r (i.val + 1)) := by
            rw [Finset.mul_sum]
        _ = 2 * x * ∑ k ∈ I_early.image (fun i : Fin m => ell r (i.val + 1)), (4 * x) ^ k := by
            rw [Finset.sum_image hinj]
        _ ≤ 2 * x * ∑ k ∈ Finset.Ico 2 (r + 1), (4 * x) ^ k := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hmaps)
              (fun k _ _ => pow_nonneg (by positivity) k)
        _ ≤ 2 * x * ((4 * x) ^ 2 / (1 - 4 * x)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact sum_Ico_pow_le (by positivity) (by linarith) (r + 1)
        _ ≤ 64 * x ^ 3 := by
            have h14x : (1 / 2 : ℝ) ≤ 1 - 4 * x := by linarith
            have hdiv : (4 * x) ^ 2 / (1 - 4 * x) ≤ (4 * x) ^ 2 / (1 / 2 : ℝ) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) h14x
            have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 * x)
            linarith
    -- Combine penultimate + early rounds: ∑_{i ≠ iLast} S_i ≤ 4 * x^2
    have hEarlier_sum : ∑ i ∈ Finset.univ.erase iLast,
        roundCoeff r q (roundRho m ρ₀ i) i.val ≤ 4 * x ^ 2 := by
      have hmem : iPenult ∈ Finset.univ.erase iLast :=
        Finset.mem_erase.2 ⟨hiPenult_ne, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have h65 : 65 * x ^ 3 ≤ x ^ 2 := by
        have h : 65 * x ≤ 1 := by linarith
        nlinarith [sq_nonneg x]
      linarith [hPenult_bound, hEarly_bound]
    -- Multiply by (-Real.log (1 - ρ₀))
    have hEarlier_bound : (- Real.log (1 - ρ₀)) *
        ∑ i ∈ Finset.univ.erase iLast, roundCoeff r q (roundRho m ρ₀ i) i.val ≤
        (3 * Real.log 3 / (50 * (Real.log 2) ^ 2 * (1 + Real.log 2))) * q := by
      have h4x2 : 4 * x ^ 2 ≤
          (1 / (25 * (Real.log 2) ^ 2 * (1 + Real.log 2))) * (q / ρ₀) := by
        have hsq : ((m - 1 : ℕ) : ℝ) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 / (Real.log 2) ^ 2 := by
          rw [← div_pow]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hm_sub_le 2
        have h1 : 4 * x ^ 2 = 1600 * ((m - 1 : ℕ) : ℝ) ^ 2 / (ρ₀ / q) * (q / ρ₀) := by
          simp only [x]
          field_simp [hρ0.ne', hq.ne']
          ring
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hq.le hρ0.le)
        calc 1600 * ((m - 1 : ℕ) : ℝ) ^ 2 / (ρ₀ / q)
            ≤ 1600 * ((Real.log (N : ℝ)) ^ 2 / (Real.log 2) ^ 2) /
                (40000 * (Real.log (N : ℝ)) ^ 2 * (1 + Real.log 2)) := by
              refine div_le_div₀ (by positivity) ?_ (by positivity) hL_low
              exact mul_le_mul_of_nonneg_left hsq (by norm_num)
          _ = 1 / (25 * (Real.log 2) ^ 2 * (1 + Real.log 2)) := by
              field_simp [hlog2_pos.ne', hlogN_pos.ne']
              ring
      calc (- Real.log (1 - ρ₀)) *
            ∑ i ∈ Finset.univ.erase iLast, roundCoeff r q (roundRho m ρ₀ i) i.val
          ≤ (- Real.log (1 - ρ₀)) * (4 * x ^ 2) :=
            mul_le_mul_of_nonneg_left hEarlier_sum hlog_pos.le
        _ ≤ (- Real.log (1 - ρ₀)) *
              ((1 / (25 * (Real.log 2) ^ 2 * (1 + Real.log 2))) * (q / ρ₀)) :=
            mul_le_mul_of_nonneg_left h4x2 hlog_pos.le
        _ = (1 / (25 * (Real.log 2) ^ 2 * (1 + Real.log 2))) *
              (- Real.log (1 - ρ₀) / ρ₀) * q := by ring
        _ ≤ (1 / (25 * (Real.log 2) ^ 2 * (1 + Real.log 2))) *
              ((3 / 2 : ℝ) * Real.log 3) * q := by
            refine mul_le_mul_of_nonneg_right ?_ hq.le
            exact mul_le_mul_of_nonneg_left (neg_log_one_sub_div_le hρ0 hρ1) (by positivity)
        _ = (3 * Real.log 3 / (50 * (Real.log 2) ^ 2 * (1 + Real.log 2))) * q := by
            have hden : 25 * (Real.log 2) ^ 2 * (1 + Real.log 2) ≠ 0 := by positivity
            field_simp [hden]
            ring
    -- Final numeric combination
    have hsplit : ∑ i : Fin m, roundCoeff r q (roundRho m ρ₀ i) i.val =
        roundCoeff r q (roundRho m ρ₀ iLast) iLast.val +
          ∑ i ∈ Finset.univ.erase iLast, roundCoeff r q (roundRho m ρ₀ i) i.val :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ iLast)).symm
    rw [hsplit, mul_add]
    have hnum1 : (20 + Real.log 3) / 19 < (1.1109 : ℝ) := by
      linarith [log_three_lt]
    have hnum2 : 3 * Real.log 3 / (50 * (Real.log 2) ^ 2 * (1 + Real.log 2)) < (0.082 : ℝ) := by
      have hden : (40.6 : ℝ) < 50 * (Real.log 2) ^ 2 * (1 + Real.log 2) := by
        have hlt := Real.log_two_gt_d9
        nlinarith
      rw [div_lt_iff₀ (by positivity)]
      linarith [log_three_lt]
    have hcomb : ((20 + Real.log 3) / 19 +
        3 * Real.log 3 / (50 * (Real.log 2) ^ 2 * (1 + Real.log 2))) * q ≤ (6 / 5 : ℝ) * q := by
      refine mul_le_mul_of_nonneg_right ?_ hq.le
      linarith
    linarith [hLast_bound, hEarlier_bound, hcomb]

/-! ## 6. Main Theorem: Lemma 2.3 -/

/-- Lemma 2.3 (Elementary Uniform-Sprinkle Small-Probability Park–Pham Bound). -/
theorem parkPham_smallProb_bound
    {V : Finset α} {ℱ : Finset (Finset α)} {r : ℕ} {q ρ₀ : ℝ}
    (hℱ : IsHypergraphOn V ℱ)
    (hN : 2 ≤ V.card) (hr1 : 1 ≤ r) (hrN : r ≤ V.card)
    (hbound : ∀ E ∈ ℱ, E.card ≤ r)
    (hq : 0 < q) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 2 / 3)
    (hL : 40000 * (Real.log (V.card : ℝ)) ^ 2 * Real.log (Real.exp 1 * (r : ℝ)) ≤ ρ₀ / q) :
    minCoverWeight V ℱ q ≤
      (6 / 5 : ℝ) * (q / (- Real.log (1 - ρ₀))) *
        (Real.exp (negLogIndep V ℱ ρ₀) - 1) := by
  by_cases hℱ0 : ℱ = ∅
  · subst hℱ0
    simp [minCoverWeight_empty V hq.le, negLogIndep_empty]
  · set m := Nat.log 2 r + 1
    have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
    have hρ_lt1 : ρ₀ < 1 := by linarith
    let ρ : Fin m → ℝ := roundRho m ρ₀
    have hρ_pos : ∀ j : Fin m, 0 < ρ j := fun j => roundRho_pos hρ0 j
    have hρ_lt : ∀ j : Fin m, ρ j < 1 := fun j => roundRho_lt_one hρ0 hρ_lt1 j
    have hρ_sum : ∑ j : Fin m, ρ j ≤ ρ₀ := sum_roundRho_le hm1 hρ0
    have hlog_pos : 0 < - Real.log (1 - ρ₀) := by
      have := Real.log_neg (sub_pos.2 hρ_lt1) (by linarith : 1 - ρ₀ < 1)
      linarith
    -- Effective union density for any prefix length k ≤ m is in (0, ρ₀]
    have heff_bounds : ∀ (k : ℕ) (hk : k ≤ m) (hk1 : 1 ≤ k),
        0 < 1 - ∏ j : Fin k, (1 - ρ (Fin.castLE hk j)) ∧
        1 - ∏ j : Fin k, (1 - ρ (Fin.castLE hk j)) ≤ ρ₀ := by
      intro k hk hk1
      constructor
      · have hlt1 : ∏ j : Fin k, (1 - ρ (Fin.castLE hk j)) < 1 := by
          let j0 : Fin k := ⟨0, by omega⟩
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0)]
          have h1 : 1 - ρ (Fin.castLE hk j0) < 1 := by linarith [hρ_pos (Fin.castLE hk j0)]
          have h2 : ∏ j ∈ Finset.univ.erase j0, (1 - ρ (Fin.castLE hk j)) ≤ 1 :=
            prod_one_sub_le_one (Finset.univ.erase j0) (fun j => ρ (Fin.castLE hk j))
              (fun j _ => (hρ_pos _).le) (fun j _ => (hρ_lt _).le)
          have h3 : 0 ≤ ∏ j ∈ Finset.univ.erase j0, (1 - ρ (Fin.castLE hk j)) :=
            Finset.prod_nonneg fun j _ => sub_nonneg.2 (hρ_lt (Fin.castLE hk j)).le
          nlinarith [hρ_lt (Fin.castLE hk j0)]
        linarith
      · calc 1 - ∏ j : Fin k, (1 - ρ (Fin.castLE hk j))
            ≤ ∑ j : Fin k, ρ (Fin.castLE hk j) :=
              one_sub_prod_le_sum Finset.univ _
                (fun j _ => (hρ_pos _).le) (fun j _ => (hρ_lt _).le)
          _ ≤ ∑ j : Fin m, ρ j := by
              have hinj : Function.Injective (Fin.castLE hk) := Fin.castLE_injective hk
              rw [← Finset.sum_image (f := ρ) (fun a _ b _ h => hinj h)]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun j _ _ => (hρ_pos j).le)
          _ ≤ ρ₀ := hρ_sum
    -- Part 1: Cover validity gives τ_q(ℱ) * indepProb V ℱ ρ₀ ≤ ∑_i E[w_q(𝒰_i)]
    have hPart1 : minCoverWeight V ℱ q * indepProb V ℱ ρ₀ ≤
        ∑ i : Fin m, ∑ W ∈ prodSpace V m,
          prodWeight V ρ W * coverWeight q (roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W)) := by
      have hind_eq : ∑ W ∈ (prodSpace V m).filter (fun W => unionAll W ∈ indepSets V ℱ),
          prodWeight V ρ W = indepProb V ℱ (1 - ∏ j : Fin m, (1 - ρ j)) := by
        have h := sum_prodWeight_unionAll V ρ (fun U => if U ∈ indepSets V ℱ then (1 : ℝ) else 0)
        simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h
        rw [h]
        unfold indepProb
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext U
        simp only [Finset.mem_filter, Finset.mem_powerset, mem_indepSets]
        tauto
      have hind_ge : indepProb V ℱ ρ₀ ≤ indepProb V ℱ (1 - ∏ j : Fin m, (1 - ρ j)) := by
        have hb := heff_bounds m le_rfl hm1
        simp only [Fin.castLE_refl] at hb
        exact indepProb_antitone hℱ hb.1 hb.2 hρ_lt1
      calc minCoverWeight V ℱ q * indepProb V ℱ ρ₀
          ≤ minCoverWeight V ℱ q *
              ∑ W ∈ (prodSpace V m).filter (fun W => unionAll W ∈ indepSets V ℱ),
                prodWeight V ρ W := by
            rw [hind_eq]
            exact mul_le_mul_of_nonneg_left hind_ge (minCoverWeight_nonneg hq.le)
        _ = ∑ W ∈ (prodSpace V m).filter (fun W => unionAll W ∈ indepSets V ℱ),
              prodWeight V ρ W * minCoverWeight V ℱ q := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun W _ => mul_comm _ _
        _ ≤ ∑ W ∈ (prodSpace V m).filter (fun W => unionAll W ∈ indepSets V ℱ),
              prodWeight V ρ W *
                ∑ i : Fin m, coverWeight q (roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W)) := by
            refine Finset.sum_le_sum fun W hW => ?_
            have hindW : unionAll W ∈ indepSets V ℱ := (Finset.mem_filter.1 hW).2
            have hcov := isCover_biUnion_roundU hbound W hindW
            have hle : minCoverWeight V ℱ q ≤
                ∑ i : Fin m, coverWeight q (roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W)) :=
              (minCoverWeight_le_coverWeight hℱ hq.le hcov).trans
                (coverWeight_biUnion_le Finset.univ _ hq.le)
            exact mul_le_mul_of_nonneg_left hle
              (prodWeight_nonneg V (fun j => (hρ_pos j).le) (fun j => (hρ_lt j).le) W)
        _ ≤ ∑ W ∈ prodSpace V m,
              prodWeight V ρ W *
                ∑ i : Fin m, coverWeight q (roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro W _ _
            exact mul_nonneg
              (prodWeight_nonneg V (fun j => (hρ_pos j).le) (fun j => (hρ_lt j).le) W)
              (Finset.sum_nonneg fun i _ => coverWeight_nonneg hq.le _)
        _ = ∑ i : Fin m, ∑ W ∈ prodSpace V m,
              prodWeight V ρ W *
                coverWeight q (roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W)) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
    -- Part 2: Per-round switching bound
    have hPart2 : ∀ i : Fin m,
        ∑ W ∈ prodSpace V m,
          prodWeight V ρ W * coverWeight q (roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W)) ≤
        roundCoeff r q (ρ i) i.val * (1 - indepProb V ℱ ρ₀) := by
      intro i
      let ρ_pre : Fin (i.val + 1) → ℝ := fun j => ρ (Fin.castLE i.isLt j)
      have hρ_last : ρ_pre (Fin.last i.val) = ρ i := rfl
      calc ∑ W ∈ prodSpace V m,
            prodWeight V ρ W * coverWeight q (roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W))
          = ∑ W' ∈ prodSpace V (i.val + 1),
              prodWeight V ρ_pre W' * coverWeight q (roundU ℱ r i.val W') :=
            sum_prodWeight_prefix V i.isLt ρ (fun W' => coverWeight q (roundU ℱ r i.val W'))
        _ = ∑ W₀ ∈ prodSpace V i.val, prodWeight V (Fin.init ρ_pre) W₀ *
              ∑ X ∈ V.powerset, bernProb V (ρ i) X *
                coverWeight q (roundU_step (ell r (i.val + 1)) (stateH ℱ r i.val W₀) X) := by
            have h := sum_prodWeight_split_succ V ρ_pre
              (fun W₀ X => coverWeight q (roundU_step (ell r (i.val + 1)) (stateH ℱ r i.val W₀) X))
            rw [hρ_last] at h
            exact h
        _ ≤ ∑ W₀ ∈ prodSpace V i.val, prodWeight V (Fin.init ρ_pre) W₀ *
              (roundCoeff r q (ρ i) i.val *
                ∑ Z ∈ V.powerset.filter (fun Z => Z ∉ indepSets V (stateH ℱ r i.val W₀)),
                  bernProb V (ρ i) Z) := by
            refine Finset.sum_le_sum fun W₀ _ => ?_
            refine mul_le_mul_of_nonneg_left ?_
              (prodWeight_nonneg V (fun j => (hρ_pos _).le) (fun j => (hρ_lt _).le) W₀)
            exact switching_step_bound
              (stateH_subset_V hℱ i.val W₀)
              (stateH_card_le hbound i.val W₀)
              hq (hρ_pos i) (hρ_lt i)
        _ ≤ ∑ W₀ ∈ prodSpace V i.val, prodWeight V (Fin.init ρ_pre) W₀ *
              (roundCoeff r q (ρ i) i.val *
                ∑ Z ∈ V.powerset.filter (fun Z => unionAll W₀ ∪ Z ∉ indepSets V ℱ),
                  bernProb V (ρ i) Z) := by
            refine Finset.sum_le_sum fun W₀ _ => ?_
            refine mul_le_mul_of_nonneg_left ?_
              (prodWeight_nonneg V (fun j => (hρ_pos _).le) (fun j => (hρ_lt _).le) W₀)
            have hrc0 : 0 ≤ roundCoeff r q (ρ i) i.val := by
              unfold roundCoeff
              exact Finset.sum_nonneg fun t _ =>
                mul_nonneg (Nat.cast_nonneg _)
                  (pow_nonneg (div_nonneg (mul_nonneg hq.le (sub_nonneg.2 (hρ_lt i).le))
                    (hρ_pos i).le) t)
            refine mul_le_mul_of_nonneg_left ?_ hrc0
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun Z _ _ => bernProb_nonneg V (hρ_pos i).le (hρ_lt i).le Z)
            intro Z hZ
            rcases Finset.mem_filter.1 hZ with ⟨hZV, hnotH⟩
            refine Finset.mem_filter.2 ⟨hZV, fun hindF => ?_⟩
            apply hnotH
            refine mem_indepSets.2 ⟨Finset.mem_powerset.1 hZV, fun H hH hHZ => ?_⟩
            rcases stateH_witness ℱ r i.val W₀ H hH with ⟨E, hE, hEsub⟩
            exact (mem_indepSets.1 hindF).2 E hE
              (hEsub.trans (Finset.union_subset (hHZ.trans Finset.subset_union_right)
                Finset.subset_union_left))
        _ = roundCoeff r q (ρ i) i.val *
              ∑ W' ∈ (prodSpace V (i.val + 1)).filter (fun W' => unionAll W' ∉ indepSets V ℱ),
                prodWeight V ρ_pre W' := by
            have hsum_eq : ∑ W₀ ∈ prodSpace V i.val, prodWeight V (Fin.init ρ_pre) W₀ *
                ∑ Z ∈ V.powerset.filter (fun Z => unionAll W₀ ∪ Z ∉ indepSets V ℱ),
                  bernProb V (ρ i) Z =
                ∑ W' ∈ (prodSpace V (i.val + 1)).filter (fun W' => unionAll W' ∉ indepSets V ℱ),
                  prodWeight V ρ_pre W' := by
              have h := sum_prodWeight_split_succ V ρ_pre
                (fun W₀ Z => if unionAll W₀ ∪ Z ∉ indepSets V ℱ then (1 : ℝ) else 0)
              rw [hρ_last] at h
              have hlhs : ∑ W' ∈ prodSpace V (i.val + 1),
                  prodWeight V ρ_pre W' *
                    (if unionAll (Fin.init W') ∪ W' (Fin.last i.val) ∉ indepSets V ℱ then 1 else 0) =
                  ∑ W' ∈ (prodSpace V (i.val + 1)).filter (fun W' => unionAll W' ∉ indepSets V ℱ),
                    prodWeight V ρ_pre W' := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun W' _ => ?_
                have hu : unionAll W' = unionAll (Fin.init W') ∪ W' (Fin.last i.val) := by
                  conv_lhs => rw [← Fin.snoc_init_self W']
                  exact unionAll_snoc (Fin.init W') (W' (Fin.last i.val))
                rw [hu]
                split_ifs <;> ring
              rw [← hlhs, h]
              refine Finset.sum_congr rfl fun W₀ _ => ?_
              congr 1
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun Z _ => by split_ifs <;> ring
            rw [← hsum_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun W₀ _ => by ring
        _ = roundCoeff r q (ρ i) i.val *
              (1 - indepProb V ℱ (1 - ∏ j : Fin (i.val + 1), (1 - ρ_pre j))) := by
            congr 1
            have hcompl :
                ∑ W' ∈ (prodSpace V (i.val + 1)).filter (fun W' => unionAll W' ∉ indepSets V ℱ),
                  prodWeight V ρ_pre W' +
                ∑ W' ∈ (prodSpace V (i.val + 1)).filter (fun W' => unionAll W' ∈ indepSets V ℱ),
                  prodWeight V ρ_pre W' = 1 := by
              have h := Finset.sum_filter_add_sum_filter_not (prodSpace V (i.val + 1))
                (fun W' => unionAll W' ∈ indepSets V ℱ) (prodWeight V ρ_pre)
              rw [sum_prodWeight] at h
              linarith
            have hind_pre :
                ∑ W' ∈ (prodSpace V (i.val + 1)).filter (fun W' => unionAll W' ∈ indepSets V ℱ),
                  prodWeight V ρ_pre W' =
                indepProb V ℱ (1 - ∏ j : Fin (i.val + 1), (1 - ρ_pre j)) := by
              have h := sum_prodWeight_unionAll V ρ_pre
                (fun U => if U ∈ indepSets V ℱ then (1 : ℝ) else 0)
              simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h
              rw [h]
              unfold indepProb
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext U
              simp only [Finset.mem_filter, Finset.mem_powerset, mem_indepSets]
              tauto
            linarith
        _ ≤ roundCoeff r q (ρ i) i.val * (1 - indepProb V ℱ ρ₀) := by
            have hrc0 : 0 ≤ roundCoeff r q (ρ i) i.val := by
              unfold roundCoeff
              exact Finset.sum_nonneg fun t _ =>
                mul_nonneg (Nat.cast_nonneg _)
                  (pow_nonneg (div_nonneg (mul_nonneg hq.le (sub_nonneg.2 (hρ_lt i).le))
                    (hρ_pos i).le) t)
            have hb := heff_bounds (i.val + 1) i.isLt (Nat.succ_le_succ (Nat.zero_le _))
            have hanti := indepProb_antitone hℱ hb.1 hb.2 hρ_lt1
            exact mul_le_mul_of_nonneg_left (by linarith) hrc0
    -- Combine Parts 1, 2, 3
    have hCombined : minCoverWeight V ℱ q * indepProb V ℱ ρ₀ ≤
        (∑ i : Fin m, roundCoeff r q (ρ i) i.val) * (1 - indepProb V ℱ ρ₀) := by
      calc minCoverWeight V ℱ q * indepProb V ℱ ρ₀
          ≤ ∑ i : Fin m, ∑ W ∈ prodSpace V m,
              prodWeight V ρ W *
                coverWeight q (roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W)) := hPart1
        _ ≤ ∑ i : Fin m, roundCoeff r q (ρ i) i.val * (1 - indepProb V ℱ ρ₀) :=
            Finset.sum_le_sum fun i _ => hPart2 i
        _ = (∑ i : Fin m, roundCoeff r q (ρ i) i.val) * (1 - indepProb V ℱ ρ₀) := by
            rw [← Finset.sum_mul]
    have hind_pos : 0 < indepProb V ℱ ρ₀ := indepProb_pos hℱ hρ0 hρ_lt1
    have hexp_eq : (1 - indepProb V ℱ ρ₀) / indepProb V ℱ ρ₀ =
        Real.exp (negLogIndep V ℱ ρ₀) - 1 := by
      have hexp : Real.exp (negLogIndep V ℱ ρ₀) = (indepProb V ℱ ρ₀)⁻¹ := by
        unfold negLogIndep
        rw [Real.exp_neg, Real.exp_log hind_pos]
      rw [hexp]
      field_simp [hind_pos.ne']
    have hS_bound : ∑ i : Fin m, roundCoeff r q (ρ i) i.val ≤
        (6 / 5 : ℝ) * (q / (- Real.log (1 - ρ₀))) := by
      have hnum := numerical_coeff_bound hN hr1 hrN hq hρ0 hρ1 hL
      rw [mul_div_assoc', le_div_iff₀ hlog_pos]
      linarith
    have hnonneg : 0 ≤ Real.exp (negLogIndep V ℱ ρ₀) - 1 := by
      have hM := negLogIndep_nonneg hℱ hρ0 hρ_lt1
      linarith [Real.one_le_exp hM]
    calc minCoverWeight V ℱ q
        ≤ (∑ i : Fin m, roundCoeff r q (ρ i) i.val) *
            ((1 - indepProb V ℱ ρ₀) / indepProb V ℱ ρ₀) := by
          rw [mul_div_assoc', le_div_iff₀ hind_pos]
          exact hCombined
      _ = (∑ i : Fin m, roundCoeff r q (ρ i) i.val) *
            (Real.exp (negLogIndep V ℱ ρ₀) - 1) := by
          rw [hexp_eq]
      _ ≤ (6 / 5 : ℝ) * (q / (- Real.log (1 - ρ₀))) *
            (Real.exp (negLogIndep V ℱ ρ₀) - 1) :=
          mul_le_mul_of_nonneg_right hS_bound hnonneg

end ParkPhamBound

end HypergraphSpanning1DensityUniversality
