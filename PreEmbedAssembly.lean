module

public import Defs
public import PreEmbedDefs

/-!
# PreEmbedAssembly: Layered Gadget Pre-Embedding (Section 3.3, Lemma A)

Formalizes the deterministic deduction of Lemma A from `HasLayerExtEvent` (Lemma 3.7) and
`HasWellSeparatedGadgets` (Lemma 3.3):
- Section 1: Parameter inequalities and exponential layer-size growth to `n`.
- Section 2: Transport of `HasLayerExtEvent` onto an induced subset `A ⊆ B ⊆ Fin r`.
- Section 3: Step 1 (`embed_one_gadget`) — layered gadget embedding via stabilization index
  `t_*` (`t_* = 0`, `1 ≤ t_* < t`, and `t_* = t` inductive layer growth with degree/pair bounds).
- Section 4: Step 2 (`lemmaA_of_layerExt`) — round-by-round covering across slices
  `V_0, ..., V_{s-1}` and reverse-order vertex-disjoint extraction covering `X ⊆ φ₀(W_bullet)`.
-/

@[expose] public section

namespace HypergraphSpanning1DensityUniversality

open scoped BigOperators Classical

/-! ## Section 1: Parameter Inequalities and Layer-Size Growth -/

section LayerArithmetic

private lemma paramN_ge_24 {k n Δ : ℕ} {ε' : ℝ} (hn : paramN0 k Δ ε' ≤ n) : 24 ≤ n :=
  le_trans (le_max_left _ _) hn

private lemma four_mul_paramS_le_paramK {k Δ : ℕ} {ε' : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20) :
    4 * paramS ε' ≤ paramK k Δ ε' := by
  have hs_lt : (paramS ε' : ℝ) < 1 / ε' + 1 := Nat.ceil_lt_add_one (by positivity)
  have h4s_le : (4 * paramS ε' : ℝ) ≤ ((k ^ 2 * Δ : ℕ) : ℝ) / ε' := by
    have hkΔ : (9 : ℝ) ≤ ((k ^ 2 * Δ : ℕ) : ℝ) := by
      have : 9 ≤ k ^ 2 * Δ := by nlinarith
      exact_mod_cast this
    have h1 : 4 * (1 / ε' + 1) ≤ 9 / ε' := by
      have : 4 ≤ 5 / ε' := by rw [le_div_iff₀ hε0]; linarith
      have : 4 / ε' + 4 ≤ 9 / ε' := by linarith [show 4 / ε' + 5 / ε' = 9 / ε' by ring]
      linarith [show 4 * (1 / ε' + 1) = 4 / ε' + 4 by ring]
    have h2 : 9 / ε' ≤ ((k ^ 2 * Δ : ℕ) : ℝ) / ε' :=
      div_le_div_of_nonneg_right hkΔ hε0.le
    linarith
  have hbase_le : 4 * paramS ε' ≤ Nat.ceil (((k ^ 2 * Δ : ℕ) : ℝ) / ε') := by
    exact_mod_cast (h4s_le.trans (Nat.le_ceil _))
  have ht1 : 1 ≤ paramT ε' := le_trans (by omega) (paramT_ge hε0 hε1)
  have hbase_pos : 1 ≤ Nat.ceil (((k ^ 2 * Δ : ℕ) : ℝ) / ε') := by
    have := paramS_pos hε0 hε1
    omega
  unfold paramK
  calc 4 * paramS ε'
      ≤ Nat.ceil (((k ^ 2 * Δ : ℕ) : ℝ) / ε') := hbase_le
    _ = (Nat.ceil (((k ^ 2 * Δ : ℕ) : ℝ) / ε')) ^ 1 := (pow_one _).symm
    _ ≤ (Nat.ceil (((k ^ 2 * Δ : ℕ) : ℝ) / ε')) ^ (paramT ε') :=
        Nat.pow_le_pow_right hbase_pos ht1

private lemma paramK_sq_le_omega {k n Δ : ℕ} {ε' : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n) :
    ((paramK k Δ ε' : ℝ) ^ 2) ≤ (n : ℝ) ^ ε' := by
  have hω : 64 * (paramS ε' : ℝ) ^ 2 * (paramK k Δ ε' : ℝ) ^ 4 ≤ (n : ℝ) ^ ε' :=
    paramOmega0_ge_64s2K4.trans (omega_ge_paramOmega0 hε0 hn)
  have hs : (20 : ℝ) ≤ (paramS ε' : ℝ) := by exact_mod_cast paramS_ge hε0 hε1
  have hK : (2 : ℝ) ≤ (paramK k Δ ε' : ℝ) := by exact_mod_cast paramK_ge_two hk hΔ hε0 hε1
  have hK2 : (1 : ℝ) ≤ (paramK k Δ ε' : ℝ) ^ 2 := by nlinarith
  have hK4 : (paramK k Δ ε' : ℝ) ^ 2 ≤ (paramK k Δ ε' : ℝ) ^ 4 := by
    have : (paramK k Δ ε' : ℝ) ^ 4 = ((paramK k Δ ε' : ℝ) ^ 2) ^ 2 := by ring
    nlinarith
  have hs2 : (1 : ℝ) ≤ (paramS ε' : ℝ) ^ 2 := by nlinarith
  nlinarith

private lemma four_s_K_add_two_le_omega {k n Δ : ℕ} {ε' : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n) :
    4 * (paramS ε' : ℝ) * ((paramK k Δ ε' : ℝ) + 2) ≤ (n : ℝ) ^ ε' := by
  have hω : 64 * (paramS ε' : ℝ) ^ 2 * (paramK k Δ ε' : ℝ) ^ 4 ≤ (n : ℝ) ^ ε' :=
    paramOmega0_ge_64s2K4.trans (omega_ge_paramOmega0 hε0 hn)
  have hs : (20 : ℝ) ≤ (paramS ε' : ℝ) := by exact_mod_cast paramS_ge hε0 hε1
  have hK : (2 : ℝ) ≤ (paramK k Δ ε' : ℝ) := by exact_mod_cast paramK_ge_two hk hΔ hε0 hε1
  have hK4 : (paramK k Δ ε' : ℝ) ≤ (paramK k Δ ε' : ℝ) ^ 4 := by
    have : (paramK k Δ ε' : ℝ) ^ 1 ≤ (paramK k Δ ε' : ℝ) ^ 4 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    simpa using this
  have hs2 : (paramS ε' : ℝ) ≤ (paramS ε' : ℝ) ^ 2 := by nlinarith
  have h1 : 4 * (paramS ε' : ℝ) * ((paramK k Δ ε' : ℝ) + 2) ≤
      8 * (paramS ε' : ℝ) * (paramK k Δ ε' : ℝ) := by nlinarith
  have h2 : 8 * (paramS ε' : ℝ) * (paramK k Δ ε' : ℝ) ≤
      64 * (paramS ε' : ℝ) ^ 2 * (paramK k Δ ε' : ℝ) ^ 4 := by
    nlinarith [mul_le_mul hs2 hK4 (by positivity) (by positivity)]
  linarith

/-- Layer multiplicity sequence `a_0 = u_0`, `a_{i+1} = min (⌊ω · a_i⌋) n`. -/
private noncomputable def layerSize (ω : ℝ) (u0 n : ℕ) : ℕ → ℕ
  | 0 => u0
  | i + 1 => min (Nat.floor (ω * (layerSize ω u0 n i : ℝ))) n

private lemma layerSize_le_n {ω : ℝ} {u0 n : ℕ} (hu : u0 ≤ n) (i : ℕ) :
    layerSize ω u0 n i ≤ n := by
  cases i with
  | zero => exact hu
  | succ i => exact Nat.min_le_right _ _

private lemma layerSize_pos {ω : ℝ} {u0 n : ℕ} (hω : 1 ≤ ω) (hu1 : 1 ≤ u0) (hun : u0 ≤ n)
    (i : ℕ) : 1 ≤ layerSize ω u0 n i := by
  induction i with
  | zero => exact hu1
  | succ i ih =>
    simp only [layerSize]
    refine le_min ?_ (le_trans hu1 hun)
    have h1 : (1 : ℝ) ≤ ω * (layerSize ω u0 n i : ℝ) := by
      have : (1 : ℝ) ≤ (layerSize ω u0 n i : ℝ) := by exact_mod_cast ih
      nlinarith
    exact Nat.le_floor (by simpa using h1)

private lemma layerSize_mono_step {ω : ℝ} {u0 n : ℕ} (hω : 1 ≤ ω) (hun : u0 ≤ n) (i : ℕ) :
    layerSize ω u0 n i ≤ layerSize ω u0 n (i + 1) := by
  simp only [layerSize]
  refine le_min ?_ (layerSize_le_n hun i)
  refine Nat.le_floor ?_
  have : (0 : ℝ) ≤ (layerSize ω u0 n i : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma layerSize_mono {ω : ℝ} {u0 n : ℕ} (hω : 1 ≤ ω) (hun : u0 ≤ n)
    {i j : ℕ} (hij : i ≤ j) : layerSize ω u0 n i ≤ layerSize ω u0 n j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (layerSize_mono_step hω hun _)

private lemma layerSize_succ_le_mul {ω : ℝ} {u0 n : ℕ} (hω : 0 ≤ ω) (i : ℕ) :
    (layerSize ω u0 n (i + 1) : ℝ) ≤ ω * (layerSize ω u0 n i : ℝ) := by
  have hle : layerSize ω u0 n (i + 1) ≤ Nat.floor (ω * (layerSize ω u0 n i : ℝ)) :=
    Nat.min_le_left _ _
  calc (layerSize ω u0 n (i + 1) : ℝ)
      ≤ (Nat.floor (ω * (layerSize ω u0 n i : ℝ)) : ℝ) := by exact_mod_cast hle
    _ ≤ ω * (layerSize ω u0 n i : ℝ) := Nat.floor_le (by positivity)

private lemma layerSize_saturates {k n Δ u0 : ℕ} {ε' : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n) (hu1 : 1 ≤ u0) (hun : u0 ≤ n) :
    layerSize ((n : ℝ) ^ ε') u0 n (paramT ε' - 1) = n := by
  set ω : ℝ := (n : ℝ) ^ ε'
  have hω4 : (4 : ℝ) ≤ ω := by
    have hK2 : (4 : ℝ) ≤ (paramK k Δ ε' : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (paramK k Δ ε' : ℝ) := by exact_mod_cast paramK_ge_two hk hΔ hε0 hε1
      nlinarith
    exact hK2.trans (paramK_sq_le_omega hk hΔ hε0 hε1 hn)
  have hω_pos : 0 < ω := by linarith
  have hle : layerSize ω u0 n (paramT ε' - 1) ≤ n := layerSize_le_n hun _
  by_contra hne
  have hlt : layerSize ω u0 n (paramT ε' - 1) < n := lt_of_le_of_ne hle hne
  have hsqrt_le : ω ^ (1 / 2 : ℝ) ≤ ω / 2 := by
    have h1 : (2 : ℝ) ≤ ω ^ (1 / 2 : ℝ) := by
      have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ ω ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hω4 (by norm_num)
      have h4eq : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hsq : ω ^ (1 / 2 : ℝ) * ω ^ (1 / 2 : ℝ) = ω := by
      rw [← Real.rpow_add hω_pos]
      norm_num
    nlinarith
  have hgrow : ∀ i ≤ paramT ε' - 1,
      (ω ^ (1 / 2 : ℝ)) ^ i * (u0 : ℝ) ≤ (layerSize ω u0 n i : ℝ) := by
    intro i hi
    induction i with
    | zero => simp [layerSize]
    | succ i ih =>
      have hi' : i ≤ paramT ε' - 1 := by omega
      have hih := ih hi'
      have hnext_lt : layerSize ω u0 n (i + 1) < n :=
        lt_of_le_of_lt (layerSize_mono (by linarith) hun hi) hlt
      have heq_floor : layerSize ω u0 n (i + 1) = Nat.floor (ω * (layerSize ω u0 n i : ℝ)) := by
        simp only [layerSize] at hnext_lt ⊢
        exact min_eq_left (by omega)
      have hai1 : (1 : ℝ) ≤ (layerSize ω u0 n i : ℝ) := by
        exact_mod_cast layerSize_pos (by linarith) hu1 hun i
      have hstep : ω ^ (1 / 2 : ℝ) * (layerSize ω u0 n i : ℝ) ≤
          (layerSize ω u0 n (i + 1) : ℝ) := by
        rw [heq_floor]
        have hfl : ω * (layerSize ω u0 n i : ℝ) - 1 <
            (Nat.floor (ω * (layerSize ω u0 n i : ℝ)) : ℝ) :=
          Nat.sub_one_lt_floor _
        have hhalf : (ω / 2) * (layerSize ω u0 n i : ℝ) ≤
            ω * (layerSize ω u0 n i : ℝ) - 1 := by nlinarith
        have hmul : ω ^ (1 / 2 : ℝ) * (layerSize ω u0 n i : ℝ) ≤
            (ω / 2) * (layerSize ω u0 n i : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt_le (by linarith)
        linarith
      calc (ω ^ (1 / 2 : ℝ)) ^ (i + 1) * (u0 : ℝ)
          = ω ^ (1 / 2 : ℝ) * ((ω ^ (1 / 2 : ℝ)) ^ i * (u0 : ℝ)) := by ring
        _ ≤ ω ^ (1 / 2 : ℝ) * (layerSize ω u0 n i : ℝ) :=
            mul_le_mul_of_nonneg_left hih (Real.rpow_nonneg hω_pos.le _)
        _ ≤ (layerSize ω u0 n (i + 1) : ℝ) := hstep
  have hfinal := hgrow (paramT ε' - 1) le_rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := paramN_ge_24 hn; positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have := paramN_ge_24 hn; exact_mod_cast (by omega : 1 ≤ n)
  have hpow_ge : (n : ℝ) ≤ (ω ^ (1 / 2 : ℝ)) ^ (paramT ε' - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hω_pos.le]
    simp only [ω]
    rw [← Real.rpow_mul hn_pos.le]
    have hexp : (1 : ℝ) ≤ ε' * ((1 / 2 : ℝ) * ((paramT ε' - 1 : ℕ) : ℝ)) := by
      have ht := two_div_le_paramT_sub_one (ε' := ε')
      have : (2 : ℝ) ≤ ε' * ((paramT ε' - 1 : ℕ) : ℝ) := by
        rwa [div_le_iff₀ hε0, mul_comm] at ht
      linarith
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (ε' * ((1 / 2 : ℝ) * ((paramT ε' - 1 : ℕ) : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le hn1 hexp
  have hu0_ge : (1 : ℝ) ≤ (u0 : ℝ) := by exact_mod_cast hu1
  have hcontra : (n : ℝ) ≤ (layerSize ω u0 n (paramT ε' - 1) : ℝ) := by
    calc (n : ℝ) ≤ (ω ^ (1 / 2 : ℝ)) ^ (paramT ε' - 1) := hpow_ge
      _ = (ω ^ (1 / 2 : ℝ)) ^ (paramT ε' - 1) * 1 := (mul_one _).symm
      _ ≤ (ω ^ (1 / 2 : ℝ)) ^ (paramT ε' - 1) * (u0 : ℝ) :=
          mul_le_mul_of_nonneg_left hu0_ge (pow_nonneg (Real.rpow_nonneg hω_pos.le _) _)
      _ ≤ (layerSize ω u0 n (paramT ε' - 1) : ℝ) := hfinal
  have hcontra_nat : n ≤ layerSize ω u0 n (paramT ε' - 1) := by exact_mod_cast hcontra
  omega

end LayerArithmetic

/-! ## Section 2: Transport of `HasLayerExtEvent` onto an Induced Subset -/

section SubsetTransport

private lemma twoSecReach_image {V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : Finset (Finset V)} (f : V → W) {u v : V} (h : TwoSecReach F u v) :
    TwoSecReach (F.image (Finset.image f)) (f u) (f v) := by
  induction h with
  | refl => exact twoSecReach_refl _ _
  | tail _ hab ih =>
    rcases hab with ⟨e, he, ha, hb⟩
    refine Relation.ReflTransGen.tail ih ?_
    exact ⟨e.image f, Finset.mem_image_of_mem _ he,
      Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩

private lemma edgeVerts_image {V W : Type*} [DecidableEq V] [DecidableEq W]
    (F : Finset (Finset V)) (f : V → W) :
    edgeVerts (F.image (Finset.image f)) = (edgeVerts F).image f := by
  ext y
  simp only [mem_edgeVerts, Finset.mem_image]
  constructor
  · rintro ⟨e', ⟨e, he, rfl⟩, hy⟩
    rcases Finset.mem_image.1 hy with ⟨x, hxe, rfl⟩
    exact ⟨x, ⟨e, he, hxe⟩, rfl⟩
  · rintro ⟨x, ⟨e, he, hxe⟩, rfl⟩
    exact ⟨e.image f, ⟨e, he, rfl⟩, Finset.mem_image_of_mem f hxe⟩

/-- Transport `HasLayerExtEvent` from `Fin (B.card)` onto an induced pair `A ⊆ B ⊆ Fin r`. -/
private lemma layerExt_on_subset
    {k n Δ r : ℕ} {ε' p₁ : ℝ}
    {G₁ : Finset (Finset (Fin n))}
    (hExt : HasLayerExtEvent k n Δ ε' p₁ G₁)
    (hrK : r ≤ paramK k Δ ε')
    (J : UniformHypergraph k (Fin r))
    (hJ_legal : IsLegal n ε' p₁ J.edges)
    (j : Fin (paramS ε'))
    (A B : Finset (Fin r))
    (hAB : A ⊆ B)
    (hA_ne : A.Nonempty)
    (hA_ne_B : A ≠ B)
    (hedge_lt : (inducedEdges J A).card < (inducedEdges J B).card)
    (hA_noHard : NoHardExt n ε' p₁ J.edges A)
    (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (ψs : Fin m → (Fin r → Fin n))
    (hinj : ∀ α : Fin m, Set.InjOn (ψs α) (A : Set (Fin r)))
    (hdeg1 : ∀ x : Fin n,
      (tupleDeg1 ψs (relBoundary (inducedEdges J B) (inducedEdges J A) A) x : ℝ) ≤
        ((paramK k Δ ε' ^ 2 * m : ℕ) : ℝ) / (n : ℝ) + 1)
    (hdeg2 : ∀ x y : Fin n, x ≠ y →
      tupleDeg2 ψs (relBoundary (inducedEdges J B) (inducedEdges J A) A) x y ≤ 1)
    (S : Finset (Fin n)) (Y : Finset (Finset (Fin n)))
    (hY2 : ∀ e ∈ Y, e.card = 2)
    (hS_le : (S.card : ℝ) ≤ (n : ℝ) / (2 * (paramS ε' : ℝ)))
    (hSY_le : ((S.card + Y.card : ℕ) : ℝ) ≤ ((n : ℝ) ^ ε') ^ 3 * (m : ℝ))
    (hY_le : (Y.card : ℝ) ≤ ((paramK k Δ ε' ^ 2 * n : ℕ) : ℝ)) :
    ∃ (α : Fin m) (ψ' : Fin r → Fin n),
      Set.InjOn ψ' (B : Set (Fin r)) ∧
      (∀ u ∈ A, ψ' u = ψs α u) ∧
      (∀ u ∈ B, u ∉ A → ψ' u ∈ partSlice n (paramS ε') j \ S) ∧
      (∀ u ∈ B, ∀ v ∈ B, u ∉ A → v ∉ A → u ≠ v → ({ψ' u, ψ' v} : Finset (Fin n)) ∉ Y) ∧
      (∀ e ∈ inducedEdges J B \ inducedEdges J A, e.image ψ' ∈ G₁) := by
  let r' := B.card
  let eB : B ≃ Fin r' := B.equivFin
  let ι : Fin r' → Fin r := fun x => (eB.symm x).1
  have hι_mem : ∀ x : Fin r', ι x ∈ B := fun x => (eB.symm x).2
  have hι_inj : Function.Injective ι := fun x y hxy =>
    eB.symm.injective (Subtype.ext hxy)
  let pull : Finset (Fin r) → Finset (Fin r') :=
    fun s => Finset.univ.filter (fun x : Fin r' => ι x ∈ s)
  have hpull_image : ∀ s ⊆ B, (pull s).image ι = s := by
    intro s hs
    ext u
    simp only [pull, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hu
      refine ⟨eB ⟨u, hs hu⟩, ?_, ?_⟩
      · simp [ι, hu]
      · simp [ι]
  have himage_pull : ∀ s' : Finset (Fin r'), pull (s'.image ι) = s' := by
    intro s'
    ext x
    simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rw [← hι_inj hyx]; exact hy
    · intro hx; exact ⟨x, hx, rfl⟩
  have hpull_card : ∀ s ⊆ B, (pull s).card = s.card := by
    intro s hs
    calc (pull s).card = ((pull s).image ι).card := (Finset.card_image_of_injective _ hι_inj).symm
      _ = s.card := by rw [hpull_image s hs]
  let L' : UniformHypergraph k (Fin r') :=
    { edges := (inducedEdges J B).image pull
      edge_card := by
        intro e' he'
        rcases Finset.mem_image.1 he' with ⟨e, he, rfl⟩
        rcases mem_inducedEdges.1 he with ⟨heJ, heB⟩
        rw [hpull_card e heB, J.edge_card e heJ] }
  let V_J' : Finset (Fin r') := pull A
  have hL'_mem : ∀ e' : Finset (Fin r'), e' ∈ L'.edges ↔ e'.image ι ∈ inducedEdges J B := by
    intro e'
    constructor
    · intro he'
      rcases Finset.mem_image.1 he' with ⟨e, he, rfl⟩
      rw [hpull_image e (mem_inducedEdges.1 he).2]
      exact he
    · intro he
      refine Finset.mem_image.2 ⟨e'.image ι, he, himage_pull e'⟩
  have hL'_ind_mem : ∀ e' : Finset (Fin r'),
      e' ∈ inducedEdges L' V_J' ↔ e'.image ι ∈ inducedEdges J A := by
    intro e'
    rw [mem_inducedEdges, hL'_mem, mem_inducedEdges, mem_inducedEdges]
    constructor
    · rintro ⟨⟨heJ, _⟩, heV⟩
      refine ⟨heJ, fun u hu => ?_⟩
      rcases Finset.mem_image.1 hu with ⟨x, hxe', rfl⟩
      exact (Finset.mem_filter.1 (heV hxe')).2
    · rintro ⟨heJ, heA⟩
      refine ⟨⟨heJ, heA.trans hAB⟩, fun x hxe' => ?_⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, heA (Finset.mem_image_of_mem ι hxe')⟩
  have hL'_card : L'.edges.card = (inducedEdges J B).card := by
    have hbij : L'.edges.image (Finset.image ι) = inducedEdges J B := by
      ext e
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨e', he', rfl⟩; exact (hL'_mem e').1 he'
      · intro he
        exact ⟨pull e, Finset.mem_image_of_mem _ he, hpull_image e (mem_inducedEdges.1 he).2⟩
    rw [← hbij, Finset.card_image_of_injective _ (Finset.image_injective hι_inj)]
  have hL'_ind_card : (inducedEdges L' V_J').card = (inducedEdges J A).card := by
    have hbij : (inducedEdges L' V_J').image (Finset.image ι) = inducedEdges J A := by
      ext e
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨e', he', rfl⟩; exact (hL'_ind_mem e').1 he'
      · intro he
        have heA : e ⊆ A := (mem_inducedEdges.1 he).2
        have hpe : (pull e).image ι = e := hpull_image e (heA.trans hAB)
        exact ⟨pull e, (hL'_ind_mem (pull e)).2 (by rwa [hpe]), hpe⟩
    rw [← hbij, Finset.card_image_of_injective _ (Finset.image_injective hι_inj)]
  have hAdm : IsAdmissiblePair k n (paramK k Δ ε') ε' p₁ L' V_J' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact le_trans (Finset.card_pos.2 hA_ne) (Finset.card_le_card hAB)
    · exact le_trans (by simpa [r'] using Finset.card_le_univ B) hrK
    · intro F' hF' hF'ne
      let F := F'.image (Finset.image ι)
      have hFsub : F ⊆ J.edges := by
        intro e he
        rcases Finset.mem_image.1 he with ⟨e', he', rfl⟩
        exact (mem_inducedEdges.1 ((hL'_mem e').1 (hF' he'))).1
      have hFcard : F.card = F'.card :=
        Finset.card_image_of_injective _ (Finset.image_injective hι_inj)
      have hFVcard : (edgeVerts F).card = (edgeVerts F').card := by
        rw [edgeVerts_image, Finset.card_image_of_injective _ hι_inj]
      have hleg := hJ_legal F hFsub (hF'ne.image _)
      rwa [hFcard, hFVcard] at hleg
    · rcases hA_ne with ⟨a, ha⟩
      exact ⟨eB ⟨a, hAB ha⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [ι, ha]⟩⟩
    · intro hEq
      change pull A = Finset.univ at hEq
      apply hA_ne_B
      rw [← hpull_image A hAB, hEq]
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩; exact hι_mem x
      · intro hu; exact ⟨eB ⟨u, hu⟩, by simp [ι]⟩
    · rw [hL'_ind_card, hL'_card]; exact hedge_lt
    · intro F' ⟨hF'sub, hF'ne, hF'notA, hF'reach⟩
      let F := F'.image (Finset.image ι)
      have hF_ext : IsExtension J.edges A F := by
        refine ⟨?_, hF'ne.image _, ?_, ?_⟩
        · intro e he
          rcases Finset.mem_image.1 he with ⟨e', he', rfl⟩
          exact (mem_inducedEdges.1 ((hL'_mem e').1 (hF'sub he'))).1
        · intro e he hsubA
          rcases Finset.mem_image.1 he with ⟨e', he', rfl⟩
          apply hF'notA e' he'
          intro x hxe'
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsubA (Finset.mem_image_of_mem ι hxe')⟩
        · intro v hv
          rw [edgeVerts_image] at hv
          rcases Finset.mem_image.1 hv with ⟨v', hv', rfl⟩
          rcases hF'reach v' hv' with ⟨a', ha', hreach⟩
          exact ⟨ι a', (Finset.mem_filter.1 ha').2, twoSecReach_image ι hreach⟩
      have heasy := hA_noHard F hF_ext
      unfold IsEasyExt at heasy ⊢
      have hFcard : F.card = F'.card :=
        Finset.card_image_of_injective _ (Finset.image_injective hι_inj)
      have hsdiff : (edgeVerts F) \ A = ((edgeVerts F') \ V_J').image ι := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_image]
        have hEV : edgeVerts F = (edgeVerts F').image ι := edgeVerts_image F' ι
        rw [hEV, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hxA⟩
          refine ⟨x, ⟨hx, fun hxV => hxA (Finset.mem_filter.1 hxV).2⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hxV⟩, rfl⟩
          refine ⟨⟨x, hx, rfl⟩, fun hxA => hxV (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxA⟩)⟩
      have hsdiff_card : ((edgeVerts F) \ A).card = ((edgeVerts F') \ V_J').card := by
        rw [hsdiff, Finset.card_image_of_injective _ hι_inj]
      rwa [hFcard, hsdiff_card] at heasy
  -- Pull back boundary and ψs
  have hBnd_eq : (extBoundary L' V_J').image ι =
      relBoundary (inducedEdges J B) (inducedEdges J A) A := by
    ext u
    simp only [extBoundary, mem_relBoundary, Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨hxV, e', he'L, he'notA, hxe'⟩, rfl⟩
      refine ⟨(Finset.mem_filter.1 hxV).2, e'.image ι, (hL'_mem e').1 he'L, ?_,
        Finset.mem_image_of_mem ι hxe'⟩
      intro hmem
      exact he'notA ((hL'_ind_mem e').2 hmem)
    · rintro ⟨huA, e, heB, henotA, hue⟩
      have huB : u ∈ B := hAB huA
      let x := eB ⟨u, huB⟩
      have hιx : ι x = u := by simp [ι, x]
      refine ⟨x, ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [hιx]⟩, pull e,
        Finset.mem_image_of_mem _ heB, ?_, ?_⟩, hιx⟩
      · intro hmem
        have := (hL'_ind_mem (pull e)).1 hmem
        rw [hpull_image e (mem_inducedEdges.1 heB).2] at this
        exact henotA this
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [hιx]⟩
  let ψs' : Fin m → (Fin r' → Fin n) := fun α x => ψs α (ι x)
  have hImg_bnd : ∀ α : Fin m,
      (extBoundary L' V_J').image (ψs' α) =
        (relBoundary (inducedEdges J B) (inducedEdges J A) A).image (ψs α) := by
    intro α
    rw [← hBnd_eq, Finset.image_image]
    rfl
  have hdeg1' : ∀ x : Fin n,
      (tupleDeg1 ψs' (extBoundary L' V_J') x : ℝ) ≤
        ((paramK k Δ ε' ^ 2 * m : ℕ) : ℝ) / (n : ℝ) + 1 := by
    intro x
    have : tupleDeg1 ψs' (extBoundary L' V_J') x =
        tupleDeg1 ψs (relBoundary (inducedEdges J B) (inducedEdges J A) A) x := by
      simp only [tupleDeg1, hImg_bnd]
    rw [this]
    exact hdeg1 x
  have hdeg2' : ∀ x y : Fin n, x ≠ y →
      tupleDeg2 ψs' (extBoundary L' V_J') x y ≤ 1 := by
    intro x y hxy
    have : tupleDeg2 ψs' (extBoundary L' V_J') x y =
        tupleDeg2 ψs (relBoundary (inducedEdges J B) (inducedEdges J A) A) x y := by
      simp only [tupleDeg2, hImg_bnd]
    rw [this]
    exact hdeg2 x y hxy
  have hinj' : ∀ α : Fin m, Set.InjOn (ψs' α) (V_J' : Set (Fin r')) := by
    intro α x hx y hy hxy
    have hxA : ι x ∈ (A : Set (Fin r)) := (Finset.mem_filter.1 hx).2
    have hyA : ι y ∈ (A : Set (Fin r)) := (Finset.mem_filter.1 hy).2
    exact hι_inj (hinj α hxA hyA hxy)
  obtain ⟨α, φ', hφ'_inj, hφ'_ext, hφ'_slice, hφ'_Y, hφ'_edges⟩ :=
    hExt j r' L' V_J' hAdm m hm1 hmn ψs' hinj' hdeg1' hdeg2' S Y hY2 hS_le hSY_le hY_le
  let ψ' : Fin r → Fin n := fun u =>
    if hu : u ∈ B then φ' (eB ⟨u, hu⟩) else ψs α u
  refine ⟨α, ψ', ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    simp only [Finset.mem_coe] at hu hv
    simp only [ψ', dite_eq_left, hu, hv] at huv
    have heq := eB.injective (hφ'_inj huv)
    exact congrArg Subtype.val heq
  · intro u huA
    have huB : u ∈ B := hAB huA
    simp only [ψ', dite_eq_left, huB]
    have hxV : eB ⟨u, huB⟩ ∈ V_J' :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [ι, huA]⟩
    rw [hφ'_ext _ hxV]
    simp [ψs', ι]
  · intro u huB huA
    simp only [ψ', dite_eq_left, huB]
    have hxnotV : eB ⟨u, huB⟩ ∉ V_J' := by
      intro hmem
      have := (Finset.mem_filter.1 hmem).2
      simp [ι] at this
      exact huA this
    exact hφ'_slice _ hxnotV
  · intro u huB v hvB huA hvA huv
    simp only [ψ', dite_eq_left, huB, hvB]
    have hux : eB ⟨u, huB⟩ ∉ V_J' := by
      intro hmem; have := (Finset.mem_filter.1 hmem).2; simp [ι] at this; exact huA this
    have hvx : eB ⟨v, hvB⟩ ∉ V_J' := by
      intro hmem; have := (Finset.mem_filter.1 hmem).2; simp [ι] at this; exact hvA this
    have hne : eB ⟨u, huB⟩ ≠ eB ⟨v, hvB⟩ := fun h =>
      huv (congrArg Subtype.val (eB.injective h))
    exact hφ'_Y _ _ hux hvx hne
  · intro e he
    rcases Finset.mem_sdiff.1 he with ⟨heB, henotA⟩
    have hesubB : e ⊆ B := (mem_inducedEdges.1 heB).2
    have hpe_mem : pull e ∈ L'.edges \ inducedEdges L' V_J' := by
      refine Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ heB, fun hmem => henotA ?_⟩
      have := (hL'_ind_mem (pull e)).1 hmem
      rwa [hpull_image e hesubB] at this
    have hG := hφ'_edges (pull e) hpe_mem
    have himg : (pull e).image φ' = e.image ψ' := by
      ext y
      simp only [Finset.mem_image, pull, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨ι x, hx, ?_⟩
        simp only [ψ', dite_eq_left, hι_mem x]
        congr 1
        exact eB.apply_symm_apply x
      · rintro ⟨u, hue, rfl⟩
        have huB : u ∈ B := hesubB hue
        refine ⟨eB ⟨u, huB⟩, by simp [ι, hue], ?_⟩
        simp only [ψ', dite_eq_left, huB]
    rwa [← himg]

end SubsetTransport

/-! ## Section 3: Step 1 — Layered Gadget Embedding (`embed_one_gadget`) -/

section EmbedOneGadget

private lemma tupleDeg1_snoc {m r n : ℕ}
    (ψs : Fin m → (Fin r → Fin n)) (ψ' : Fin r → Fin n)
    (B : Finset (Fin r)) (x : Fin n) :
    tupleDeg1 (Fin.snoc ψs ψ') B x =
      tupleDeg1 ψs B x + if x ∈ B.image ψ' then 1 else 0 := by
  simp only [tupleDeg1, Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private lemma tupleDeg2_snoc {m r n : ℕ}
    (ψs : Fin m → (Fin r → Fin n)) (ψ' : Fin r → Fin n)
    (B : Finset (Fin r)) (x y : Fin n) :
    tupleDeg2 (Fin.snoc ψs ψ') B x y =
      tupleDeg2 ψs B x y + if x ∈ B.image ψ' ∧ y ∈ B.image ψ' then 1 else 0 := by
  simp only [tupleDeg2, Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private lemma sum_tupleDeg1_le {m r n : ℕ}
    (ψs : Fin m → (Fin r → Fin n)) (B : Finset (Fin r)) :
    ∑ x : Fin n, tupleDeg1 ψs B x ≤ m * B.card := by
  have h1 : ∑ x : Fin n, tupleDeg1 ψs B x =
      ∑ x : Fin n, ∑ α : Fin m, if x ∈ B.image (ψs α) then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [tupleDeg1, Finset.card_filter]
  rw [h1, Finset.sum_comm]
  calc ∑ α : Fin m, ∑ x : Fin n, (if x ∈ B.image (ψs α) then (1 : ℕ) else 0)
      = ∑ α : Fin m, (B.image (ψs α)).card := by
          refine Finset.sum_congr rfl fun α _ => ?_
          simp only [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ ∑ _α : Fin m, B.card := Finset.sum_le_sum fun α _ => Finset.card_image_le
    _ = m * B.card := by simp

/-- One layer step (`i → i + 1`, `i ≤ t - 2`) in the `t_* = t` branch of Step 1. -/
private lemma build_layer_step
    {k n Δ r a0 a1 : ℕ} {ε' p₁ : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n)
    {G₁ : Finset (Finset (Fin n))}
    (hExt : HasLayerExtEvent k n Δ ε' p₁ G₁)
    (hrK : r ≤ paramK k Δ ε')
    (J : UniformHypergraph k (Fin r))
    (hJ_legal : IsLegal n ε' p₁ J.edges)
    (v₀ : Fin r)
    (T₀ T₁ T₂ : Finset (Fin r))
    (hv₀ : v₀ ∈ T₀)
    (hT01 : T₀ ⊆ T₁)
    (hT01_ne : T₀ ≠ T₁)
    (hT01_nbhd : closedNbhd J T₀ ⊆ T₁)
    (hT01_edges : (inducedEdges J T₀).card < (inducedEdges J T₁).card)
    (hT0_noHard : NoHardExt n ε' p₁ J.edges T₀)
    (j : Fin (paramS ε'))
    (U S : Finset (Fin n))
    (hU_le_a : U.card ≤ a0)
    (ha0_pos : 1 ≤ a0) (ha0_le : a0 ≤ n)
    (ha1_pos : 1 ≤ a1) (ha1_le : a1 ≤ n)
    (ha1_mul : (a1 : ℝ) ≤ (n : ℝ) ^ ε' * (a0 : ℝ))
    (hS_le_U : (S.card : ℝ) ≤ ((n : ℝ) ^ ε') ^ 2 * (U.card : ℝ))
    (hS_le_n : (S.card : ℝ) ≤ (n : ℝ) / (4 * (paramS ε' : ℝ)))
    (ψs : Fin a0 → (Fin r → Fin n))
    (hψ_inj : ∀ α : Fin a0, Set.InjOn (ψs α) (T₀ : Set (Fin r)))
    (hψ_root : ∀ α : Fin a0, ψs α v₀ ∈ U)
    (hψ_slice : ∀ α : Fin a0, ∀ u ∈ T₀, u ≠ v₀ → ψs α u ∈ partSlice n (paramS ε') j \ S)
    (hψ_edges : ∀ α : Fin a0, ∀ e ∈ inducedEdges J T₀, e.image (ψs α) ∈ G₁)
    (hψ_deg1 : ∀ x : Fin n,
      (tupleDeg1 ψs (relBoundary (inducedEdges J T₁) (inducedEdges J T₀) T₀) x : ℝ) ≤
        ((paramK k Δ ε' ^ 2 * a0 : ℕ) : ℝ) / (n : ℝ) + 1)
    (hψ_deg2 : ∀ x y : Fin n, x ≠ y →
      tupleDeg2 ψs (relBoundary (inducedEdges J T₁) (inducedEdges J T₀) T₀) x y ≤ 1) :
    ∃ ψs_next : Fin a1 → (Fin r → Fin n),
      (∀ α : Fin a1, Set.InjOn (ψs_next α) (T₁ : Set (Fin r))) ∧
      (∀ α : Fin a1, ψs_next α v₀ ∈ U) ∧
      (∀ α : Fin a1, ∀ u ∈ T₁, u ≠ v₀ → ψs_next α u ∈ partSlice n (paramS ε') j \ S) ∧
      (∀ α : Fin a1, ∀ e ∈ inducedEdges J T₁, e.image (ψs_next α) ∈ G₁) ∧
      (∀ x : Fin n,
        (tupleDeg1 ψs_next (relBoundary (inducedEdges J T₂) (inducedEdges J T₁) T₁) x : ℝ) ≤
          ((paramK k Δ ε' ^ 2 * a1 : ℕ) : ℝ) / (n : ℝ) + 1) ∧
      (∀ x y : Fin n, x ≠ y →
        tupleDeg2 ψs_next (relBoundary (inducedEdges J T₂) (inducedEdges J T₁) T₁) x y ≤ 1) := by
  let s := paramS ε'
  let K := paramK k Δ ε'
  let ω : ℝ := (n : ℝ) ^ ε'
  let B_next := relBoundary (inducedEdges J T₂) (inducedEdges J T₁) T₁
  have hB_sub : B_next ⊆ T₁ \ T₀ := filtration_relBoundary_subset J hT01_nbhd
  have hB_card : B_next.card ≤ K :=
    (Finset.card_le_univ B_next).trans (by simpa using hrK)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := paramN_ge_24 hn; positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast paramS_pos hε0 hε1
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast paramK_ge_two hk hΔ hε0 hε1
  have hω_ge2 : (2 : ℝ) ≤ ω := omega_ge_two hε0 hε1 hn
  have hK2_le_ω : (K : ℝ) ^ 2 ≤ ω := paramK_sq_le_omega hk hΔ hε0 hε1 hn
  -- Inner induction: build m copies for all m ≤ a1
  suffices hbuild : ∀ m ≤ a1,
      ∃ cur : Fin m → (Fin r → Fin n),
        (∀ α : Fin m, Set.InjOn (cur α) (T₁ : Set (Fin r))) ∧
        (∀ α : Fin m, cur α v₀ ∈ U) ∧
        (∀ α : Fin m, ∀ u ∈ T₁, u ≠ v₀ → cur α u ∈ partSlice n s j \ S) ∧
        (∀ α : Fin m, ∀ e ∈ inducedEdges J T₁, e.image (cur α) ∈ G₁) ∧
        (∀ x : Fin n, (tupleDeg1 cur B_next x : ℝ) ≤ ((K ^ 2 * a1 : ℕ) : ℝ) / (n : ℝ) + 1) ∧
        (∀ x y : Fin n, x ≠ y → tupleDeg2 cur B_next x y ≤ 1) from
    hbuild a1 le_rfl
  intro m hm
  induction m with
  | zero =>
    refine ⟨Fin.elim0, fun α => α.elim0, fun α => α.elim0, fun α => α.elim0, fun α => α.elim0,
      ?_, ?_⟩
    · intro x
      simp only [tupleDeg1, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty,
        Nat.cast_zero]
      positivity
    · intro x y _
      simp [tupleDeg2]
  | succ m ih =>
    obtain ⟨cur, hcur_inj, hcur_root, hcur_slice, hcur_edges, hcur_deg1, hcur_deg2⟩ :=
      ih (by omega)
    let S_star : Finset (Fin n) := Finset.univ.filter fun x : Fin n =>
      ((K ^ 2 * a1 : ℕ) : ℝ) / (n : ℝ) < (tupleDeg1 cur B_next x : ℝ)
    let Y' : Finset (Finset (Fin n)) :=
      (Finset.univ : Finset (Fin m)).biUnion fun α => (B_next.image (cur α)).powersetCard 2
    have hY'2 : ∀ e ∈ Y', e.card = 2 := by
      intro e he
      rcases Finset.mem_biUnion.1 he with ⟨α, _, heα⟩
      exact (Finset.mem_powersetCard.1 heα).2
    have hY'_card_nat : Y'.card ≤ m * K ^ 2 := by
      calc Y'.card
          ≤ ∑ α : Fin m, ((B_next.image (cur α)).powersetCard 2).card := Finset.card_biUnion_le
        _ = ∑ α : Fin m, ((B_next.image (cur α)).card).choose 2 := by
            refine Finset.sum_congr rfl fun α _ => Finset.card_powersetCard _ _
        _ ≤ ∑ _α : Fin m, K ^ 2 := by
            refine Finset.sum_le_sum fun α _ => ?_
            have h1 : (B_next.image (cur α)).card ≤ K := Finset.card_image_le.trans hB_card
            have h2 : ((B_next.image (cur α)).card).choose 2 ≤ K.choose 2 :=
              Nat.choose_le_choose 2 h1
            have h3 : K.choose 2 ≤ K ^ 2 := by
              rw [Nat.choose_two_right]
              calc K * (K - 1) / 2 ≤ K * (K - 1) := Nat.div_le_self _ _
                _ ≤ K * K := Nat.mul_le_mul_left K (Nat.sub_le K 1)
                _ = K ^ 2 := (sq K).symm
            exact h2.trans h3
        _ = m * K ^ 2 := by simp
    have hsum_deg : ∑ x : Fin n, tupleDeg1 cur B_next x ≤ m * K :=
      (sum_tupleDeg1_le cur B_next).trans (Nat.mul_le_mul_left m hB_card)
    have hSstar_le_mK : S_star.card ≤ m * K := by
      have h1 : S_star.card ≤ ∑ x ∈ S_star, tupleDeg1 cur B_next x := by
        calc S_star.card = ∑ _x ∈ S_star, (1 : ℕ) := by simp
          _ ≤ ∑ x ∈ S_star, tupleDeg1 cur B_next x := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hpos : (0 : ℝ) < (tupleDeg1 cur B_next x : ℝ) := by
                have hgt := (Finset.mem_filter.1 hx).2
                have hnn : (0 : ℝ) ≤ ((K ^ 2 * a1 : ℕ) : ℝ) / (n : ℝ) := by positivity
                linarith
              exact_mod_cast hpos
      exact h1.trans ((Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans hsum_deg)
    have hSstar_le_nK : (S_star.card : ℝ) ≤ (n : ℝ) / (K : ℝ) := by
      have hthresh_pos : (0 : ℝ) < ((K ^ 2 * a1 : ℕ) : ℝ) / (n : ℝ) := by
        have : (0 : ℝ) < (K ^ 2 * a1 : ℕ) := by
          have hK0 : 0 < K := by have := paramK_ge_two hk hΔ hε0 hε1; omega
          exact_mod_cast Nat.mul_pos (pow_pos hK0 2) ha1_pos
        exact div_pos this hn_pos
      have hmul : (S_star.card : ℝ) * (((K ^ 2 * a1 : ℕ) : ℝ) / (n : ℝ)) ≤
          (m : ℝ) * (K : ℝ) := by
        calc (S_star.card : ℝ) * (((K ^ 2 * a1 : ℕ) : ℝ) / (n : ℝ))
            = ∑ _x ∈ S_star, ((K ^ 2 * a1 : ℕ) : ℝ) / (n : ℝ) := by simp
          _ ≤ ∑ x ∈ S_star, (tupleDeg1 cur B_next x : ℝ) :=
              Finset.sum_le_sum fun x hx => le_of_lt (Finset.mem_filter.1 hx).2
          _ ≤ ∑ x : Fin n, (tupleDeg1 cur B_next x : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
          _ ≤ (m : ℝ) * (K : ℝ) := by
              have : (∑ x : Fin n, tupleDeg1 cur B_next x : ℕ) ≤ m * K := hsum_deg
              exact_mod_cast this
      have hm_le_a1 : (m : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast (show m ≤ a1 by omega)
      have ha1_pos' : (0 : ℝ) < (a1 : ℝ) := by exact_mod_cast ha1_pos
      have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
      have hmul2 : (S_star.card : ℝ) * ((K : ℝ) * (a1 : ℝ)) ≤ (n : ℝ) * (a1 : ℝ) := by
        have h1 : (S_star.card : ℝ) * (((K : ℝ) ^ 2 * (a1 : ℝ)) / (n : ℝ)) ≤
            (a1 : ℝ) * (K : ℝ) := by
          have : ((K ^ 2 * a1 : ℕ) : ℝ) = (K : ℝ) ^ 2 * (a1 : ℝ) := by push_cast; ring
          rw [← this]
          exact hmul.trans (mul_le_mul_of_nonneg_right hm_le_a1 hK_pos.le)
        have h2 : (S_star.card : ℝ) * ((K : ℝ) ^ 2 * (a1 : ℝ)) ≤
            (a1 : ℝ) * (K : ℝ) * (n : ℝ) := by
          have := (mul_le_mul_of_nonneg_right h1 hn_pos.le)
          rwa [mul_assoc, div_mul_cancel₀ _ hn_pos.ne'] at this
        have h3 : ((S_star.card : ℝ) * ((K : ℝ) * (a1 : ℝ))) * (K : ℝ) ≤
            ((n : ℝ) * (a1 : ℝ)) * (K : ℝ) := by linarith
        exact le_of_mul_le_mul_right h3 hK_pos
      rw [le_div_iff₀ hK_pos]
      have h3 : ((S_star.card : ℝ) * (K : ℝ)) * (a1 : ℝ) ≤ (n : ℝ) * (a1 : ℝ) := by linarith
      exact le_of_mul_le_mul_right h3 ha1_pos'
    have hSSstar_le : ((S ∪ S_star).card : ℝ) ≤ (n : ℝ) / (2 * (s : ℝ)) := by
      have h4sK : (4 * (s : ℝ)) ≤ (K : ℝ) := by
        exact_mod_cast four_mul_paramS_le_paramK hk hΔ hε0 hε1
      have hdiv : (n : ℝ) / (K : ℝ) ≤ (n : ℝ) / (4 * (s : ℝ)) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity) h4sK
      have hcard : ((S ∪ S_star).card : ℝ) ≤ (S.card : ℝ) + (S_star.card : ℝ) := by
        exact_mod_cast Finset.card_union_le S S_star
      linarith [show (n : ℝ) / (4 * (s : ℝ)) + (n : ℝ) / (4 * (s : ℝ)) =
        (n : ℝ) / (2 * (s : ℝ)) by ring]
    have hSY_le : (((S ∪ S_star).card + Y'.card : ℕ) : ℝ) ≤ ω ^ 3 * (a0 : ℝ) := by
      have hm_le_a1 : (m : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast (show m ≤ a1 by omega)
      have hU_le : (U.card : ℝ) ≤ (a0 : ℝ) := by exact_mod_cast hU_le_a
      have hS_a0 : (S.card : ℝ) ≤ ω ^ 2 * (a0 : ℝ) :=
        hS_le_U.trans (mul_le_mul_of_nonneg_left hU_le (by positivity))
      have hSs_a0 : (S_star.card : ℝ) ≤ (K : ℝ) * ω * (a0 : ℝ) := by
        have h1 : (S_star.card : ℝ) ≤ (m : ℝ) * (K : ℝ) := by exact_mod_cast hSstar_le_mK
        calc (S_star.card : ℝ) ≤ (m : ℝ) * (K : ℝ) := h1
          _ ≤ (a1 : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_right hm_le_a1 (by positivity)
          _ ≤ (ω * (a0 : ℝ)) * (K : ℝ) := mul_le_mul_of_nonneg_right ha1_mul (by positivity)
          _ = (K : ℝ) * ω * (a0 : ℝ) := by ring
      have hY_a0 : (Y'.card : ℝ) ≤ (K : ℝ) ^ 2 * ω * (a0 : ℝ) := by
        have h1 : (Y'.card : ℝ) ≤ (m : ℝ) * (K : ℝ) ^ 2 := by exact_mod_cast hY'_card_nat
        calc (Y'.card : ℝ) ≤ (m : ℝ) * (K : ℝ) ^ 2 := h1
          _ ≤ (a1 : ℝ) * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hm_le_a1 (by positivity)
          _ ≤ (ω * (a0 : ℝ)) * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_right ha1_mul (by positivity)
          _ = (K : ℝ) ^ 2 * ω * (a0 : ℝ) := by ring
      have hcard : (((S ∪ S_star).card + Y'.card : ℕ) : ℝ) ≤
          (S.card : ℝ) + (S_star.card : ℝ) + (Y'.card : ℝ) := by
        push_cast
        have : ((S ∪ S_star).card : ℝ) ≤ (S.card : ℝ) + (S_star.card : ℝ) := by
          exact_mod_cast Finset.card_union_le S S_star
        linarith
      have hK_le_ω : (K : ℝ) ≤ ω := by nlinarith
      have hω_ge3 : (3 : ℝ) ≤ ω := by nlinarith
      have hsum_coeff : ω ^ 2 + (K : ℝ) * ω + (K : ℝ) ^ 2 * ω ≤ ω ^ 3 := by
        have h1 : (K : ℝ) * ω ≤ ω ^ 2 := by nlinarith
        have h2 : (K : ℝ) ^ 2 * ω ≤ ω ^ 2 := by nlinarith
        have h3 : 3 * ω ^ 2 ≤ ω ^ 3 := by nlinarith
        linarith
      calc (((S ∪ S_star).card + Y'.card : ℕ) : ℝ)
          ≤ (S.card : ℝ) + (S_star.card : ℝ) + (Y'.card : ℝ) := hcard
        _ ≤ (ω ^ 2 + (K : ℝ) * ω + (K : ℝ) ^ 2 * ω) * (a0 : ℝ) := by linarith
        _ ≤ ω ^ 3 * (a0 : ℝ) := mul_le_mul_of_nonneg_right hsum_coeff (Nat.cast_nonneg _)
    have hY_le_n : (Y'.card : ℝ) ≤ ((K ^ 2 * n : ℕ) : ℝ) := by
      have : Y'.card ≤ K ^ 2 * n := by
        calc Y'.card ≤ m * K ^ 2 := hY'_card_nat
          _ ≤ n * K ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = K ^ 2 * n := Nat.mul_comm _ _
      exact_mod_cast this
    obtain ⟨α, ψ', hψ'_inj, hψ'_ext, hψ'_slice, hψ'_Y, hψ'_edges⟩ :=
      layerExt_on_subset hExt hrK J hJ_legal j T₀ T₁ hT01 ⟨v₀, hv₀⟩ hT01_ne hT01_edges
        hT0_noHard a0 ha0_pos ha0_le ψs hψ_inj hψ_deg1 hψ_deg2 (S ∪ S_star) Y' hY'2
        hSSstar_le hSY_le hY_le_n
    refine ⟨Fin.snoc cur ψ', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro β
      refine Fin.lastCases ?_ ?_ β
      · simpa using hψ'_inj
      · intro β'; simpa [Fin.snoc_castSucc] using hcur_inj β'
    · intro β
      refine Fin.lastCases ?_ ?_ β
      · simp only [Fin.snoc_last, hψ'_ext v₀ hv₀]; exact hψ_root α
      · intro β'; simpa [Fin.snoc_castSucc] using hcur_root β'
    · intro β u hu hu_ne
      refine Fin.lastCases ?_ ?_ β
      · simp only [Fin.snoc_last]
        by_cases hu0 : u ∈ T₀
        · rw [hψ'_ext u hu0]; exact hψ_slice α u hu0 hu_ne
        · have hmem := hψ'_slice u hu hu0
          rw [Finset.mem_sdiff] at hmem ⊢
          exact ⟨hmem.1, fun hS => hmem.2 (Finset.mem_union_left _ hS)⟩
      · intro β'; simpa [Fin.snoc_castSucc] using hcur_slice β' u hu hu_ne
    · intro β e he
      refine Fin.lastCases ?_ ?_ β
      · simp only [Fin.snoc_last]
        by_cases he0 : e ∈ inducedEdges J T₀
        · have hsub0 : e ⊆ T₀ := (mem_inducedEdges.1 he0).2
          have himg : e.image ψ' = e.image (ψs α) :=
            Finset.image_congr fun u hu => hψ'_ext u (hsub0 hu)
          rw [himg]; exact hψ_edges α e he0
        · exact hψ'_edges e (Finset.mem_sdiff.2 ⟨he, he0⟩)
      · intro β'; simpa [Fin.snoc_castSucc] using hcur_edges β' e he
    · intro x
      rw [tupleDeg1_snoc]
      split_ifs with hx
      · rcases Finset.mem_image.1 hx with ⟨u, huB, rfl⟩
        rcases Finset.mem_sdiff.1 (hB_sub huB) with ⟨hu1, hu0⟩
        have hnotSstar : ψ' u ∉ S_star := by
          have := (Finset.mem_sdiff.1 (hψ'_slice u hu1 hu0)).2
          exact fun h => this (Finset.mem_union_right _ h)
        have hle : (tupleDeg1 cur B_next (ψ' u) : ℝ) ≤ ((K ^ 2 * a1 : ℕ) : ℝ) / (n : ℝ) := by
          simp only [S_star, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotSstar
          exact hnotSstar
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      · simp only [Nat.add_zero]
        exact hcur_deg1 x
    · intro x y hxy
      rw [tupleDeg2_snoc]
      split_ifs with hmem
      · rcases hmem with ⟨hx, hy⟩
        rcases Finset.mem_image.1 hx with ⟨u, huB, rfl⟩
        rcases Finset.mem_image.1 hy with ⟨v, hvB, rfl⟩
        rcases Finset.mem_sdiff.1 (hB_sub huB) with ⟨hu1, hu0⟩
        rcases Finset.mem_sdiff.1 (hB_sub hvB) with ⟨hv1, hv0⟩
        have huv : u ≠ v := fun h => hxy (congrArg ψ' h)
        have hnotY : ({ψ' u, ψ' v} : Finset (Fin n)) ∉ Y' :=
          hψ'_Y u hu1 v hv1 hu0 hv0 huv
        have hdeg0 : tupleDeg2 cur B_next (ψ' u) (ψ' v) = 0 := by
          rw [tupleDeg2, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro β _ hboth
          apply hnotY
          refine Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _, Finset.mem_powersetCard.2 ⟨?_, ?_⟩⟩
          · intro z hz
            rcases Finset.mem_insert.1 hz with rfl | hz
            · exact hboth.1
            · rw [Finset.mem_singleton.1 hz]; exact hboth.2
          · exact Finset.card_pair hxy
        omega
      · simp only [Nat.add_zero]
        exact hcur_deg2 x y hxy

/-- Step 1 of Lemma A: embed a single copy of `J` with root in `U`, non-root vertices in
`V_j \ S`, and outer layer `T_t \ T_{t-1}` avoiding `X`. -/
private lemma embed_one_gadget
    {k n Δ r : ℕ} {ε' p₁ : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n) (hp0 : 0 < p₁)
    {G₁ : Finset (Finset (Fin n))}
    (hExt : HasLayerExtEvent k n Δ ε' p₁ G₁)
    (hr1 : 1 ≤ r) (hrK : r ≤ paramK k Δ ε')
    (J : UniformHypergraph k (Fin r))
    (v₀ : Fin r)
    (T : Fin (paramT ε' + 1) → Finset (Fin r))
    (t_star : ℕ) (ht_star : t_star ≤ paramT ε')
    (hJ_legal : IsLegal n ε' p₁ J.edges)
    (hT0 : T ⟨0, Nat.zero_lt_succ _⟩ = {v₀})
    (hTt : T ⟨paramT ε', Nat.lt_succ_self _⟩ = Finset.univ)
    (hT_mono : ∀ i (hi : i < paramT ε'), T ⟨i, by omega⟩ ⊆ T ⟨i + 1, by omega⟩)
    (hT_nbhd : ∀ i (hi : i < paramT ε'), closedNbhd J (T ⟨i, by omega⟩) ⊆ T ⟨i + 1, by omega⟩)
    (hT_noHard : ∀ i : Fin (paramT ε' + 1), NoHardExt n ε' p₁ J.edges (T i))
    (hT_stab : ∀ i (hi : i ≤ paramT ε'), t_star ≤ i → T ⟨i, by omega⟩ = Finset.univ)
    (hT_strict : ∀ i (hi : i < t_star),
      T ⟨i, by omega⟩ ≠ T ⟨i + 1, by omega⟩ ∧
      (inducedEdges J (T ⟨i, by omega⟩)).card < (inducedEdges J (T ⟨i + 1, by omega⟩)).card ∧
      (relBoundary (inducedEdges J (T ⟨i + 1, by omega⟩))
        (inducedEdges J (T ⟨i, by omega⟩)) (T ⟨i, by omega⟩)).Nonempty)
    (j : Fin (paramS ε'))
    (U S X : Finset (Fin n))
    (hU_ne : U.Nonempty)
    (hS_le : (S.card : ℝ) ≤ ((n : ℝ) ^ ε') ^ 2 * (U.card : ℝ))
    (hSX_le : ((S.card + X.card : ℕ) : ℝ) ≤ (n : ℝ) / (4 * (paramS ε' : ℝ))) :
    ∃ ψ : Fin r → Fin n,
      Function.Injective ψ ∧
      ψ v₀ ∈ U ∧
      (∀ u : Fin r, u ≠ v₀ → ψ u ∈ partSlice n (paramS ε') j \ S) ∧
      (∀ u : Fin r, u ∉ T ⟨paramT ε' - 1, by omega⟩ → ψ u ∉ X) ∧
      (∀ e ∈ J.edges, e.image ψ ∈ G₁) := by
  let s := paramS ε'
  let t := paramT ε'
  let K := paramK k Δ ε'
  let ω : ℝ := (n : ℝ) ^ ε'
  have ht_ge : 41 ≤ t := paramT_ge hε0 hε1
  have hn24 : 24 ≤ n := paramN_ge_24 hn
  have hω_ge2 : (2 : ℝ) ≤ ω := omega_ge_two hε0 hε1 hn
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast paramS_pos hε0 hε1
  have hS_le_n4s : (S.card : ℝ) ≤ (n : ℝ) / (4 * (s : ℝ)) := by
    have : (S.card : ℝ) ≤ ((S.card + X.card : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    linarith
  have hS_le_n2s : (S.card : ℝ) ≤ (n : ℝ) / (2 * (s : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have : (n : ℝ) / (4 * (s : ℝ)) ≤ (n : ℝ) / (2 * (s : ℝ)) := by
      have : (n : ℝ) / (2 * (s : ℝ)) = 2 * ((n : ℝ) / (4 * (s : ℝ))) := by ring
      linarith [div_pos hn_pos (show (0 : ℝ) < 4 * (s : ℝ) by positivity)]
    linarith
  -- Split on stabilization index t_star: 0, 1 ≤ t_star < t, or t_star = t
  by_cases ht0 : t_star = 0
  · -- Case t_star = 0: r = 1, J.edges = ∅, T (t - 1) = univ
    have hT0_univ : T ⟨0, Nat.zero_lt_succ t⟩ = Finset.univ :=
      hT_stab 0 (by omega) (by omega)
    have hTprev_univ : T ⟨t - 1, by omega⟩ = Finset.univ :=
      hT_stab (t - 1) (by omega) (by omega)
    have hall_v0 : ∀ u : Fin r, u = v₀ := by
      intro u
      have hu : u ∈ ({v₀} : Finset (Fin r)) := by
        rw [← hT0, hT0_univ]; exact Finset.mem_univ u
      exact Finset.mem_singleton.1 hu
    rcases hU_ne with ⟨u₀, hu₀⟩
    refine ⟨fun _ => u₀, fun u₁ u₂ _ => (hall_v0 u₁).trans (hall_v0 u₂).symm, hu₀,
      fun u hu => (hu (hall_v0 u)).elim,
      fun u hu => (hu (by rw [hTprev_univ]; exact Finset.mem_univ u)).elim, ?_⟩
    intro e he
    exfalso
    have hcard : e.card ≤ 1 := by
      calc e.card ≤ ({v₀} : Finset (Fin r)).card :=
            Finset.card_le_card (by rw [← hT0, hT0_univ]; exact Finset.subset_univ e)
        _ = 1 := Finset.card_singleton v₀
    rw [J.edge_card e he] at hcard
    omega
  · by_cases ht_lt : t_star < t
    · -- Case 1 ≤ t_star < t: T (t - 1) = univ, (J, {v₀}) is admissible
      have hTprev_univ : T ⟨t - 1, by omega⟩ = Finset.univ :=
        hT_stab (t - 1) (by omega) (by omega)
      have hstrict0 := hT_strict 0 (by omega)
      have hr_gt1 : 1 < r := by
        by_contra hle
        have hr_eq1 : r = 1 := by omega
        have hT0_univ : T ⟨0, Nat.zero_lt_succ t⟩ = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [hT0, Finset.card_singleton, Fintype.card_fin, hr_eq1]
        have hT1_univ : T ⟨1, by omega⟩ = Finset.univ :=
          Finset.eq_univ_iff_forall.2 fun x =>
            hT_mono 0 (by omega) (by rw [hT0_univ]; exact Finset.mem_univ x)
        exact hstrict0.1 (hT0_univ.trans hT1_univ.symm)
      have hJ_ne : J.edges.Nonempty := by
        rw [← Finset.card_pos]
        exact lt_of_le_of_lt (Nat.zero_le _)
          (lt_of_lt_of_le hstrict0.2.1 (Finset.card_le_card (inducedEdges_subset J _)))
      have hAdm : IsAdmissiblePair k n K ε' p₁ J {v₀} :=
        admissiblePair_singleton hk (by omega) hε0 hp0.le hr_gt1 hrK J hJ_legal hJ_ne v₀
      let ψs : Fin U.card → (Fin r → Fin n) := fun α _ => (U.equivFin.symm α).1
      have hU_pos : 1 ≤ U.card := Finset.card_pos.2 hU_ne
      have hU_le_n : U.card ≤ n := by simpa using Finset.card_le_univ U
      have hinj : ∀ α : Fin U.card, Set.InjOn (ψs α) (({v₀} : Finset (Fin r)) : Set (Fin r)) := by
        intro α u hu v hv _
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
        rw [hu, hv]
      have hdeg1 : ∀ x : Fin n,
          (tupleDeg1 ψs (extBoundary J {v₀}) x : ℝ) ≤
            ((K ^ 2 * U.card : ℕ) : ℝ) / (n : ℝ) + 1 := by
        intro x
        have hle1 : tupleDeg1 ψs (extBoundary J {v₀}) x ≤ 1 := by
          by_cases hxU : x ∈ U
          · have hsub : (Finset.univ.filter fun α : Fin U.card =>
                x ∈ (extBoundary J {v₀}).image (ψs α)) ⊆ {U.equivFin ⟨x, hxU⟩} := by
              intro α hα
              rcases Finset.mem_image.1 (Finset.mem_filter.1 hα).2 with ⟨_, _, hEq⟩
              rw [Finset.mem_singleton]
              have : U.equivFin.symm α = ⟨x, hxU⟩ := Subtype.ext hEq
              rw [← this, Equiv.apply_symm_apply]
            exact (Finset.card_le_card hsub).trans (by simp)
          · have hempty : (Finset.univ.filter fun α : Fin U.card =>
                x ∈ (extBoundary J {v₀}).image (ψs α)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro α _ hx
              rcases Finset.mem_image.1 hx with ⟨_, _, hEq⟩
              exact hxU (hEq ▸ (U.equivFin.symm α).2)
            rw [tupleDeg1, hempty, Finset.card_empty]; omega
        have hle1' : (tupleDeg1 ψs (extBoundary J {v₀}) x : ℝ) ≤ 1 := by exact_mod_cast hle1
        have hnn : (0 : ℝ) ≤ ((K ^ 2 * U.card : ℕ) : ℝ) / (n : ℝ) := by positivity
        linarith
      have hdeg2 : ∀ x y : Fin n, x ≠ y → tupleDeg2 ψs (extBoundary J {v₀}) x y ≤ 1 := by
        intro x y hxy
        have hempty : (Finset.univ.filter fun α : Fin U.card =>
            x ∈ (extBoundary J {v₀}).image (ψs α) ∧
            y ∈ (extBoundary J {v₀}).image (ψs α)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro α _ ⟨hx, hy⟩
          rcases Finset.mem_image.1 hx with ⟨_, _, hxEq⟩
          rcases Finset.mem_image.1 hy with ⟨_, _, hyEq⟩
          exact hxy (hxEq.symm.trans hyEq)
        rw [tupleDeg2, hempty, Finset.card_empty]; omega
      have hS_le_ω3 : ((S.card + (∅ : Finset (Finset (Fin n))).card : ℕ) : ℝ) ≤
          ω ^ 3 * (U.card : ℝ) := by
        simp only [Finset.card_empty, Nat.add_zero]
        have hω23 : ω ^ 2 ≤ ω ^ 3 := by nlinarith
        exact hS_le.trans (mul_le_mul_of_nonneg_right hω23 (Nat.cast_nonneg _))
      obtain ⟨α, ψ', hψ'_inj, hψ'_ext, hψ'_slice, _, hψ'_edges⟩ :=
        hExt j r J {v₀} hAdm U.card hU_pos hU_le_n ψs hinj hdeg1 hdeg2 S ∅
          (fun _ h => (Finset.notMem_empty _ h).elim) hS_le_n2s hS_le_ω3 (by simp; positivity)
      refine ⟨ψ', hψ'_inj, ?_, ?_, ?_, ?_⟩
      · rw [hψ'_ext v₀ (Finset.mem_singleton_self v₀)]
        exact (U.equivFin.symm α).2
      · intro u hu
        exact hψ'_slice u (by simp [hu])
      · intro u hu
        exact (hu (by rw [hTprev_univ]; exact Finset.mem_univ u)).elim
      · intro e he
        refine hψ'_edges e (Finset.mem_sdiff.2 ⟨he, fun hmem => ?_⟩)
        have hcard : e.card ≤ 1 :=
          (Finset.card_le_card (mem_inducedEdges.1 hmem).2).trans (by simp)
        rw [J.edge_card e he] at hcard
        omega
    · -- Case t_star = t: inductive layer growth from i = 0 to t - 1, then final step to t
      have ht_eq : t_star = t := by omega
      have hT_mono' : ∀ {a b : ℕ} (ha : a ≤ t) (hb : b ≤ t), a ≤ b →
          T ⟨a, by omega⟩ ⊆ T ⟨b, by omega⟩ := by
        intro a b ha hb hab
        induction hab with
        | refl => exact Finset.Subset.refl _
        | @step m hle ih =>
          exact (ih (by omega)).trans (hT_mono m (by omega))
      have hv0_in : ∀ i (hi : i ≤ t), v₀ ∈ T ⟨i, by omega⟩ := fun i hi =>
        hT_mono' (by omega) hi (Nat.zero_le i) (by rw [hT0]; exact Finset.mem_singleton_self v₀)
      have hU_pos : 1 ≤ U.card := Finset.card_pos.2 hU_ne
      have hU_le_n : U.card ≤ n := by simpa using Finset.card_le_univ U
      -- Induction on i ≤ t - 1
      have hind : ∀ i (hi : i ≤ t - 1),
          ∃ ψs : Fin (layerSize ω U.card n i) → (Fin r → Fin n),
            (∀ α, Set.InjOn (ψs α) (T ⟨i, by omega⟩ : Set (Fin r))) ∧
            (∀ α, ψs α v₀ ∈ U) ∧
            (∀ α, ∀ u ∈ T ⟨i, by omega⟩, u ≠ v₀ → ψs α u ∈ partSlice n s j \ S) ∧
            (∀ α, ∀ e ∈ inducedEdges J (T ⟨i, by omega⟩), e.image (ψs α) ∈ G₁) ∧
            (∀ x : Fin n,
              (tupleDeg1 ψs (relBoundary (inducedEdges J (T ⟨i + 1, by omega⟩))
                (inducedEdges J (T ⟨i, by omega⟩)) (T ⟨i, by omega⟩)) x : ℝ) ≤
                ((K ^ 2 * layerSize ω U.card n i : ℕ) : ℝ) / (n : ℝ) + 1) ∧
            (∀ x y : Fin n, x ≠ y →
              tupleDeg2 ψs (relBoundary (inducedEdges J (T ⟨i + 1, by omega⟩))
                (inducedEdges J (T ⟨i, by omega⟩)) (T ⟨i, by omega⟩)) x y ≤ 1) := by
        intro i hi
        induction i with
        | zero =>
          let B0 := relBoundary (inducedEdges J (T ⟨0 + 1, by omega⟩))
            (inducedEdges J (T ⟨0, by omega⟩)) (T ⟨0, by omega⟩)
          let ψs0 : Fin (layerSize ω U.card n 0) → (Fin r → Fin n) :=
            fun α _ => (U.equivFin.symm α).1
          refine ⟨ψs0, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro α u hu v hv _
            rw [hT0] at hu hv
            simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
            rw [hu, hv]
          · intro α; exact (U.equivFin.symm α).2
          · intro α u hu hu_ne
            rw [hT0] at hu
            exact (hu_ne (Finset.mem_singleton.1 hu)).elim
          · intro α e he
            rcases mem_inducedEdges.1 he with ⟨heJ, he0⟩
            rw [hT0] at he0
            have hcard : e.card ≤ 1 := (Finset.card_le_card he0).trans (by simp)
            rw [J.edge_card e heJ] at hcard
            omega
          · intro x
            have hle1 : tupleDeg1 ψs0 B0 x ≤ 1 := by
              by_cases hxU : x ∈ U
              · let α₀ : Fin (layerSize ω U.card n 0) := U.equivFin ⟨x, hxU⟩
                have hsub : (Finset.univ.filter fun α : Fin (layerSize ω U.card n 0) =>
                    x ∈ B0.image (ψs0 α)) ⊆ {α₀} := by
                  intro α hα
                  rcases Finset.mem_image.1 (Finset.mem_filter.1 hα).2 with ⟨_, _, hEq⟩
                  rw [Finset.mem_singleton]
                  have : U.equivFin.symm α = ⟨x, hxU⟩ := Subtype.ext hEq
                  have hα' : α = α₀ := by
                    change α = U.equivFin ⟨x, hxU⟩
                    rw [← this]
                    exact (U.equivFin.apply_symm_apply α).symm
                  exact hα'
                exact (Finset.card_le_card hsub).trans (by simp)
              · have hempty : (Finset.univ.filter fun α : Fin (layerSize ω U.card n 0) =>
                    x ∈ B0.image (ψs0 α)) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro α _ hx
                  rcases Finset.mem_image.1 hx with ⟨_, _, hEq⟩
                  exact hxU (hEq ▸ (U.equivFin.symm α).2)
                rw [tupleDeg1, hempty, Finset.card_empty]; omega
            have hle1' : (tupleDeg1 ψs0 B0 x : ℝ) ≤ 1 := by exact_mod_cast hle1
            have hnn : (0 : ℝ) ≤ ((K ^ 2 * layerSize ω U.card n 0 : ℕ) : ℝ) / (n : ℝ) := by
              positivity
            linarith
          · intro x y hxy
            have hempty : (Finset.univ.filter fun α : Fin (layerSize ω U.card n 0) =>
                x ∈ B0.image (ψs0 α) ∧ y ∈ B0.image (ψs0 α)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro α _ ⟨hx, hy⟩
              rcases Finset.mem_image.1 hx with ⟨_, _, hxEq⟩
              rcases Finset.mem_image.1 hy with ⟨_, _, hyEq⟩
              exact hxy (hxEq.symm.trans hyEq)
            change (Finset.univ.filter fun α : Fin (layerSize ω U.card n 0) =>
              x ∈ B0.image (ψs0 α) ∧ y ∈ B0.image (ψs0 α)).card ≤ 1
            rw [hempty, Finset.card_empty]; omega
        | succ i ih =>
          obtain ⟨ψs, h1, h2, h3, h4, h5, h6⟩ := ih (by omega)
          have hstrict := hT_strict i (by omega)
          exact build_layer_step hk hΔ hε0 hε1 hn hExt hrK J hJ_legal v₀
            (T ⟨i, by omega⟩) (T ⟨i + 1, by omega⟩) (T ⟨i + 2, by omega⟩)
            (hv0_in i (by omega)) (hT_mono i (by omega)) hstrict.1
            (hT_nbhd i (by omega)) hstrict.2.1 (hT_noHard ⟨i, by omega⟩) j U S
            (layerSize_mono (by linarith) hU_le_n (Nat.zero_le i))
            (layerSize_pos (by linarith) hU_pos hU_le_n i) (layerSize_le_n hU_le_n i)
            (layerSize_pos (by linarith) hU_pos hU_le_n (i + 1)) (layerSize_le_n hU_le_n (i + 1))
            (layerSize_succ_le_mul (by linarith) i) hS_le hS_le_n4s
            ψs h1 h2 h3 h4 h5 h6
      -- Extract at i = t - 1, where layerSize = n
      obtain ⟨ψs_last, h1, h2, h3, h4, h5, h6⟩ := hind (t - 1) le_rfl
      have hsat : layerSize ω U.card n (t - 1) = n :=
        layerSize_saturates hk hΔ hε0 hε1 hn hU_pos hU_le_n
      have hstrict_last := hT_strict (t - 1) (by omega)
      have hidx_eq : (⟨t - 1 + 1, by omega⟩ : Fin (t + 1)) = ⟨t, Nat.lt_succ_self t⟩ :=
        Fin.ext (by dsimp; omega)
      have hTt' : T ⟨t - 1 + 1, by omega⟩ = Finset.univ := by rw [hidx_eq, hTt]
      have hSX_le_n2s : ((S ∪ X).card : ℝ) ≤ (n : ℝ) / (2 * (s : ℝ)) := by
        have hcard : ((S ∪ X).card : ℝ) ≤ ((S.card + X.card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_union_le S X
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have : (n : ℝ) / (2 * (s : ℝ)) = 2 * ((n : ℝ) / (4 * (s : ℝ))) := by ring
        linarith [div_pos hn_pos (show (0 : ℝ) < 4 * (s : ℝ) by positivity)]
      have hSX_le_ω3 : (((S ∪ X).card + (∅ : Finset (Finset (Fin n))).card : ℕ) : ℝ) ≤
          ω ^ 3 * (layerSize ω U.card n (t - 1) : ℝ) := by
        simp only [Finset.card_empty, Nat.add_zero, hsat]
        have hcard : ((S ∪ X).card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by simpa using Finset.card_le_univ (S ∪ X))
        have hω3 : (1 : ℝ) ≤ ω ^ 3 := by nlinarith
        nlinarith
      obtain ⟨α, ψ', hψ'_inj, hψ'_ext, hψ'_slice, _, hψ'_edges⟩ :=
        layerExt_on_subset hExt hrK J hJ_legal j (T ⟨t - 1, by omega⟩)
          (T ⟨t - 1 + 1, by omega⟩) (hT_mono (t - 1) (by omega))
          ⟨v₀, hv0_in (t - 1) (by omega)⟩ hstrict_last.1 hstrict_last.2.1
          (hT_noHard ⟨t - 1, by omega⟩) (layerSize ω U.card n (t - 1))
          (by omega) (by omega) ψs_last h1 h5 h6 (S ∪ X) ∅
          (fun _ h => (Finset.notMem_empty _ h).elim) hSX_le_n2s hSX_le_ω3 (by simp; positivity)
      refine ⟨ψ', ?_, ?_, ?_, ?_, ?_⟩
      · intro u v huv
        exact hψ'_inj (by rw [hTt']; exact Finset.mem_univ u)
          (by rw [hTt']; exact Finset.mem_univ v) huv
      · rw [hψ'_ext v₀ (hv0_in (t - 1) (by omega))]
        exact h2 α
      · intro u hu_ne
        by_cases hu : u ∈ T ⟨t - 1, by omega⟩
        · rw [hψ'_ext u hu]; exact h3 α u hu hu_ne
        · have hmem := hψ'_slice u (by rw [hTt']; exact Finset.mem_univ u) hu
          rw [Finset.mem_sdiff] at hmem ⊢
          exact ⟨hmem.1, fun hS => hmem.2 (Finset.mem_union_left _ hS)⟩
      · intro u hu
        have hmem := hψ'_slice u (by rw [hTt']; exact Finset.mem_univ u) hu
        exact fun hX => (Finset.mem_sdiff.1 hmem).2 (Finset.mem_union_right _ hX)
      · intro e he
        by_cases he_prev : e ∈ inducedEdges J (T ⟨t - 1, by omega⟩)
        · have himg : e.image ψ' = e.image (ψs_last α) :=
            Finset.image_congr fun u hu => hψ'_ext u ((mem_inducedEdges.1 he_prev).2 hu)
          rw [himg]; exact h4 α e he_prev
        · refine hψ'_edges e (Finset.mem_sdiff.2 ⟨?_, he_prev⟩)
          exact mem_inducedEdges.2 ⟨he, by rw [hTt']; exact Finset.subset_univ e⟩

end EmbedOneGadget

/-! ## Section 4: Step 2 — Round-by-Round Covering, Reverse Extraction & Lemma A -/

section RoundCovering

/-- Valid copy of `(J, v₀, T)` in `G₁` for slice `j`, active root set `R`, and target set `X`. -/
private def IsValidRoundCopy {k n r s : ℕ}
    (G₁ : Finset (Finset (Fin n)))
    (J : UniformHypergraph k (Fin r))
    (v₀ : Fin r) (Tprev : Finset (Fin r))
    (j : Fin s) (R X : Finset (Fin n)) (ψ : Fin r → Fin n) : Prop :=
  Function.Injective ψ ∧
  ψ v₀ ∈ R ∧
  (∀ u : Fin r, u ≠ v₀ → ψ u ∈ partSlice n s j \ R) ∧
  (∀ u : Fin r, u ∉ Tprev → ψ u ∉ X) ∧
  (∀ e ∈ J.edges, e.image ψ ∈ G₁)

/-- A pairwise vertex-disjoint family of valid copies for slice `j` and root set `R`. -/
private def IsValidRoundFamily {k n r s : ℕ}
    (G₁ : Finset (Finset (Fin n)))
    (J : UniformHypergraph k (Fin r))
    (v₀ : Fin r) (Tprev : Finset (Fin r))
    (j : Fin s) (R X : Finset (Fin n)) (ℱ : Finset (Fin r → Fin n)) : Prop :=
  (∀ ψ ∈ ℱ, IsValidRoundCopy G₁ J v₀ Tprev j R X ψ) ∧
  (∀ ψ₁ ∈ ℱ, ∀ ψ₂ ∈ ℱ, ψ₁ ≠ ψ₂ →
    Disjoint (Finset.univ.image ψ₁) (Finset.univ.image ψ₂))

private lemma validRoundFamily_card_le {k n r s : ℕ}
    {G₁ : Finset (Finset (Fin n))} {J : UniformHypergraph k (Fin r)}
    {v₀ : Fin r} {Tprev : Finset (Fin r)} {j : Fin s} {R X : Finset (Fin n)}
    {ℱ : Finset (Fin r → Fin n)}
    (hℱ : IsValidRoundFamily G₁ J v₀ Tprev j R X ℱ) :
    ℱ.card ≤ R.card := by
  refine Finset.card_le_card_of_injOn (fun ψ => ψ v₀) ?_ ?_
  · intro ψ hψ; exact (hℱ.1 ψ hψ).2.1
  · intro ψ₁ hψ₁ ψ₂ hψ₂ heq
    change ψ₁ v₀ = ψ₂ v₀ at heq
    by_contra hne
    exact Finset.disjoint_left.1 (hℱ.2 ψ₁ hψ₁ ψ₂ hψ₂ hne)
      (Finset.mem_image_of_mem ψ₁ (Finset.mem_univ v₀))
      (heq ▸ Finset.mem_image_of_mem ψ₂ (Finset.mem_univ v₀))

/-- One round of greedy maximal vertex-disjoint covering shrinks `R` by a factor of `ω`. -/
private lemma round_cover_step
    {k n Δ r : ℕ} {ε' p₁ : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n) (hp0 : 0 < p₁)
    {G₁ : Finset (Finset (Fin n))}
    (hExt : HasLayerExtEvent k n Δ ε' p₁ G₁)
    (hr1 : 1 ≤ r) (hrK : r ≤ paramK k Δ ε')
    (J : UniformHypergraph k (Fin r))
    (v₀ : Fin r)
    (T : Fin (paramT ε' + 1) → Finset (Fin r))
    (t_star : ℕ) (ht_star : t_star ≤ paramT ε')
    (hJ_legal : IsLegal n ε' p₁ J.edges)
    (hT0 : T ⟨0, Nat.zero_lt_succ _⟩ = {v₀})
    (hTt : T ⟨paramT ε', Nat.lt_succ_self _⟩ = Finset.univ)
    (hT_mono : ∀ i (hi : i < paramT ε'), T ⟨i, by omega⟩ ⊆ T ⟨i + 1, by omega⟩)
    (hT_nbhd : ∀ i (hi : i < paramT ε'), closedNbhd J (T ⟨i, by omega⟩) ⊆ T ⟨i + 1, by omega⟩)
    (hT_noHard : ∀ i : Fin (paramT ε' + 1), NoHardExt n ε' p₁ J.edges (T i))
    (hT_stab : ∀ i (hi : i ≤ paramT ε'), t_star ≤ i → T ⟨i, by omega⟩ = Finset.univ)
    (hT_strict : ∀ i (hi : i < t_star),
      T ⟨i, by omega⟩ ≠ T ⟨i + 1, by omega⟩ ∧
      (inducedEdges J (T ⟨i, by omega⟩)).card < (inducedEdges J (T ⟨i + 1, by omega⟩)).card ∧
      (relBoundary (inducedEdges J (T ⟨i + 1, by omega⟩))
        (inducedEdges J (T ⟨i, by omega⟩)) (T ⟨i, by omega⟩)).Nonempty)
    (j : Fin (paramS ε'))
    (R X : Finset (Fin n))
    (hRX : R ⊆ X)
    (hX_le : (X.card : ℝ) ≤ (n : ℝ) ^ (-ε') * (n : ℝ)) :
    ∃ ℱ : Finset (Fin r → Fin n),
      IsValidRoundFamily G₁ J v₀ (T ⟨paramT ε' - 1, by omega⟩) j R X ℱ ∧
      (((R \ ℱ.image (fun ψ => ψ v₀)).card : ℝ) ≤ (R.card : ℝ) / (n : ℝ) ^ ε') := by
  let s := paramS ε'
  let t := paramT ε'
  let K := paramK k Δ ε'
  let ω : ℝ := (n : ℝ) ^ ε'
  let Tprev := T ⟨t - 1, by omega⟩
  have hvalid_ne : (Finset.univ.filter fun ℱ : Finset (Fin r → Fin n) =>
      IsValidRoundFamily G₁ J v₀ Tprev j R X ℱ).Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro _ h; exact (Finset.notMem_empty _ h).elim
    · intro _ h; exact (Finset.notMem_empty _ h).elim
  obtain ⟨ℱ, hℱ_mem, hℱ_max⟩ := Finset.exists_max_image _ Finset.card hvalid_ne
  have hℱ : IsValidRoundFamily G₁ J v₀ Tprev j R X ℱ :=
    (Finset.mem_filter.1 hℱ_mem).2
  refine ⟨ℱ, hℱ, ?_⟩
  by_contra hgt
  push Not at hgt
  set R' := R \ ℱ.image (fun ψ => ψ v₀)
  have hω_pos : (0 : ℝ) < ω := by
    have := omega_ge_two hε0 hε1 hn; linarith
  have hR'_pos : (0 : ℝ) < (R'.card : ℝ) := lt_of_le_of_lt (by positivity) hgt
  have hR'_ne : R'.Nonempty := Finset.card_pos.1 (by exact_mod_cast hR'_pos)
  let S : Finset (Fin n) := R ∪ ℱ.biUnion (fun ψ => Finset.univ.image ψ)
  have hS_card_nat : S.card ≤ (K + 1) * R.card := by
    have hℱ_le : ℱ.card ≤ R.card := validRoundFamily_card_le hℱ
    calc S.card
        ≤ R.card + (ℱ.biUnion (fun ψ => Finset.univ.image ψ)).card := Finset.card_union_le _ _
      _ ≤ R.card + ∑ ψ ∈ ℱ, (Finset.univ.image ψ).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ R.card + ∑ _ψ ∈ ℱ, K :=
          Nat.add_le_add_left (Finset.sum_le_sum fun ψ _ =>
            Finset.card_image_le.trans (by simpa using hrK)) _
      _ = R.card + ℱ.card * K := by simp
      _ ≤ R.card + R.card * K := Nat.add_le_add_left (Nat.mul_le_mul_right K hℱ_le) _
      _ = (K + 1) * R.card := by ring
  have hS_le_U : (S.card : ℝ) ≤ ω ^ 2 * (R'.card : ℝ) := by
    have hR_lt : (R.card : ℝ) < ω * (R'.card : ℝ) := by
      rwa [div_lt_iff₀ hω_pos, mul_comm] at hgt
    have hK1_le_ω : ((K + 1 : ℕ) : ℝ) ≤ ω := by
      have hK2 := paramK_sq_le_omega hk hΔ hε0 hε1 hn
      have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast paramK_ge_two hk hΔ hε0 hε1
      push_cast; nlinarith
    calc (S.card : ℝ)
        ≤ ((K + 1 : ℕ) : ℝ) * (R.card : ℝ) := by exact_mod_cast hS_card_nat
      _ ≤ ω * (ω * (R'.card : ℝ)) :=
          mul_le_mul hK1_le_ω hR_lt.le (Nat.cast_nonneg _) hω_pos.le
      _ = ω ^ 2 * (R'.card : ℝ) := by ring
  have hSX_le : ((S.card + X.card : ℕ) : ℝ) ≤ (n : ℝ) / (4 * (s : ℝ)) := by
    have hR_le_X : R.card ≤ X.card := Finset.card_le_card hRX
    have hSX_nat : S.card + X.card ≤ (K + 2) * X.card := by
      calc S.card + X.card ≤ (K + 1) * R.card + X.card := Nat.add_le_add_right hS_card_nat _
        _ ≤ (K + 1) * X.card + X.card :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hR_le_X) _
        _ = (K + 2) * X.card := by ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have := paramN_ge_24 hn; positivity
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast paramS_pos hε0 hε1
    have hX_div : (X.card : ℝ) ≤ (n : ℝ) / ω := by
      rwa [Real.rpow_neg hn_pos.le, inv_mul_eq_div] at hX_le
    have h4s : 4 * (s : ℝ) * ((K : ℝ) + 2) ≤ ω := four_s_K_add_two_le_omega hk hΔ hε0 hε1 hn
    calc ((S.card + X.card : ℕ) : ℝ)
        ≤ ((K : ℝ) + 2) * (X.card : ℝ) := by
            have : ((S.card + X.card : ℕ) : ℝ) ≤ (((K + 2) * X.card : ℕ) : ℝ) := by
              exact_mod_cast hSX_nat
            push_cast at this ⊢; linarith
      _ ≤ ((K : ℝ) + 2) * ((n : ℝ) / ω) :=
            mul_le_mul_of_nonneg_left hX_div (by positivity)
      _ ≤ (n : ℝ) / (4 * (s : ℝ)) := by
            rw [mul_div_assoc', div_le_div_iff₀ hω_pos (by positivity)]
            nlinarith
  obtain ⟨ψ_new, hnew_inj, hnew_root, hnew_slice, hnew_X, hnew_edges⟩ :=
    embed_one_gadget hk hΔ hε0 hε1 hn hp0 hExt hr1 hrK J v₀ T t_star ht_star
      hJ_legal hT0 hTt hT_mono hT_nbhd hT_noHard hT_stab hT_strict j R' S X
      hR'_ne hS_le_U hSX_le
  have hnew_not_mem : ψ_new ∉ ℱ := by
    intro hmem
    have h1 := (Finset.mem_sdiff.1 hnew_root).2
    exact h1 (Finset.mem_image_of_mem (fun ψ => ψ v₀) hmem)
  have hnew_disj : ∀ ψ ∈ ℱ, Disjoint (Finset.univ.image ψ_new) (Finset.univ.image ψ) := by
    intro ψ hψ
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.1 hx1 with ⟨u1, _, rfl⟩
    rcases Finset.mem_image.1 hx2 with ⟨u2, _, hEq⟩
    by_cases hu1 : u1 = v₀
    · rw [hu1] at hEq
      by_cases hu2 : u2 = v₀
      · rw [hu2] at hEq
        exact (Finset.mem_sdiff.1 hnew_root).2 (Finset.mem_image.2 ⟨ψ, hψ, hEq⟩)
      · have hnotR : ψ u2 ∉ R := (Finset.mem_sdiff.1 ((hℱ.1 ψ hψ).2.2.1 u2 hu2)).2
        exact hnotR (hEq.symm ▸ (Finset.mem_sdiff.1 hnew_root).1)
    · have hnotS : ψ_new u1 ∉ S := (Finset.mem_sdiff.1 (hnew_slice u1 hu1)).2
      exact hnotS (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨ψ, hψ, hEq ▸ Finset.mem_image_of_mem ψ (Finset.mem_univ u2)⟩))
  have hnew_valid : IsValidRoundCopy G₁ J v₀ Tprev j R X ψ_new :=
    ⟨hnew_inj, (Finset.mem_sdiff.1 hnew_root).1,
      fun u hu => by
        have hmem := hnew_slice u hu
        rw [Finset.mem_sdiff] at hmem ⊢
        exact ⟨hmem.1, fun hR => hmem.2 (Finset.mem_union_left _ hR)⟩,
      hnew_X, hnew_edges⟩
  have hins_valid : IsValidRoundFamily G₁ J v₀ Tprev j R X (insert ψ_new ℱ) := by
    refine ⟨?_, ?_⟩
    · intro ψ hψ
      rcases Finset.mem_insert.1 hψ with rfl | hψ
      · exact hnew_valid
      · exact hℱ.1 ψ hψ
    · intro ψ₁ hψ₁ ψ₂ hψ₂ hne
      rcases Finset.mem_insert.1 hψ₁ with rfl | hψ₁'
      · rcases Finset.mem_insert.1 hψ₂ with rfl | hψ₂'
        · exact (hne rfl).elim
        · exact hnew_disj ψ₂ hψ₂'
      · rcases Finset.mem_insert.1 hψ₂ with rfl | hψ₂'
        · exact (hnew_disj ψ₁ hψ₁').symm
        · exact hℱ.2 ψ₁ hψ₁' ψ₂ hψ₂' hne
  have hmax := hℱ_max (insert ψ_new ℱ) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hins_valid⟩)
  rw [Finset.card_insert_of_notMem hnew_not_mem] at hmax
  omega

/-- Full `s`-round covering followed by reverse-order vertex-disjoint extraction. -/
private lemma extract_disjoint_cover
    {k n Δ r : ℕ} {ε' p₁ : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n) (hp0 : 0 < p₁)
    {G₁ : Finset (Finset (Fin n))}
    (hExt : HasLayerExtEvent k n Δ ε' p₁ G₁)
    (hr1 : 1 ≤ r) (hrK : r ≤ paramK k Δ ε')
    (J : UniformHypergraph k (Fin r))
    (v₀ : Fin r)
    (T : Fin (paramT ε' + 1) → Finset (Fin r))
    (t_star : ℕ) (ht_star : t_star ≤ paramT ε')
    (hJ_legal : IsLegal n ε' p₁ J.edges)
    (hT0 : T ⟨0, Nat.zero_lt_succ _⟩ = {v₀})
    (hTt : T ⟨paramT ε', Nat.lt_succ_self _⟩ = Finset.univ)
    (hT_mono : ∀ i (hi : i < paramT ε'), T ⟨i, by omega⟩ ⊆ T ⟨i + 1, by omega⟩)
    (hT_nbhd : ∀ i (hi : i < paramT ε'), closedNbhd J (T ⟨i, by omega⟩) ⊆ T ⟨i + 1, by omega⟩)
    (hT_noHard : ∀ i : Fin (paramT ε' + 1), NoHardExt n ε' p₁ J.edges (T i))
    (hT_stab : ∀ i (hi : i ≤ paramT ε'), t_star ≤ i → T ⟨i, by omega⟩ = Finset.univ)
    (hT_strict : ∀ i (hi : i < t_star),
      T ⟨i, by omega⟩ ≠ T ⟨i + 1, by omega⟩ ∧
      (inducedEdges J (T ⟨i, by omega⟩)).card < (inducedEdges J (T ⟨i + 1, by omega⟩)).card ∧
      (relBoundary (inducedEdges J (T ⟨i + 1, by omega⟩))
        (inducedEdges J (T ⟨i, by omega⟩)) (T ⟨i, by omega⟩)).Nonempty)
    (X : Finset (Fin n))
    (hX_le : (X.card : ℝ) ≤ (n : ℝ) ^ (-ε') * (n : ℝ)) :
    ∃ ℱ_tot : Finset (Fin r → Fin n),
      ℱ_tot.card ≤ X.card ∧
      (∀ ψ ∈ ℱ_tot, Function.Injective ψ ∧ ∀ e ∈ J.edges, e.image ψ ∈ G₁) ∧
      (∀ ψ₁ ∈ ℱ_tot, ∀ ψ₂ ∈ ℱ_tot, ψ₁ ≠ ψ₂ →
        Disjoint (Finset.univ.image ψ₁) (Finset.univ.image ψ₂)) ∧
      (∀ x ∈ X, ∃ ψ ∈ ℱ_tot, x ∈ (T ⟨paramT ε' - 1, by omega⟩).image ψ) := by
  let s := paramS ε'
  let t := paramT ε'
  let ω : ℝ := (n : ℝ) ^ ε'
  let Tprev := T ⟨t - 1, by omega⟩
  have hω_ge2 : (2 : ℝ) ≤ ω := omega_ge_two hε0 hε1 hn
  have hω_pos : (0 : ℝ) < ω := by linarith
  have hv0_Tprev : v₀ ∈ Tprev := by
    have hmono : ∀ a (ha : a ≤ t), v₀ ∈ T ⟨a, by omega⟩ := by
      intro a ha
      induction a with
      | zero => rw [hT0]; exact Finset.mem_singleton_self v₀
      | succ a ih => exact hT_mono a (by omega) (ih (by omega))
    exact hmono (t - 1) (by omega)
  -- Build rounds 0..s by induction
  have hrounds : ∀ d (hd : d ≤ s),
      ∃ (R : Fin (d + 1) → Finset (Fin n)) (ℱ : Fin d → Finset (Fin r → Fin n)),
        R ⟨0, Nat.zero_lt_succ d⟩ = X ∧
        (∀ i : Fin (d + 1), R i ⊆ X) ∧
        (∀ i (hi : i < d),
          IsValidRoundFamily G₁ J v₀ Tprev ⟨i, lt_of_lt_of_le hi hd⟩
            (R ⟨i, by omega⟩) X (ℱ ⟨i, hi⟩) ∧
          R ⟨i + 1, by omega⟩ = R ⟨i, by omega⟩ \ (ℱ ⟨i, hi⟩).image (fun ψ => ψ v₀) ∧
          ((R ⟨i + 1, by omega⟩).card : ℝ) ≤ ((R ⟨i, by omega⟩).card : ℝ) / ω) := by
    intro d hd
    induction d with
    | zero =>
      refine ⟨fun _ => X, Fin.elim0, rfl, fun _ => Finset.Subset.refl _, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ d ih =>
      obtain ⟨R, ℱ, hR0, hRX, hstep⟩ := ih (by omega)
      obtain ⟨ℱd, hℱd_valid, hℱd_shrink⟩ :=
        round_cover_step hk hΔ hε0 hε1 hn hp0 hExt hr1 hrK J v₀ T t_star ht_star
          hJ_legal hT0 hTt hT_mono hT_nbhd hT_noHard hT_stab hT_strict
          ⟨d, by omega⟩ (R ⟨d, Nat.lt_succ_self d⟩) X (hRX ⟨d, Nat.lt_succ_self d⟩) hX_le
      let R' : Fin (d + 2) → Finset (Fin n) := fun i =>
        if h : i.val < d + 1 then R ⟨i.val, h⟩
        else R ⟨d, Nat.lt_succ_self d⟩ \ ℱd.image (fun ψ => ψ v₀)
      let ℱ' : Fin (d + 1) → Finset (Fin r → Fin n) := fun i =>
        if h : i.val < d then ℱ ⟨i.val, h⟩ else ℱd
      refine ⟨R', ℱ', ?_, ?_, ?_⟩
      · simp only [R', Nat.zero_lt_succ, dite_eq_left, hR0]
      · intro i
        simp only [R']
        split_ifs with h
        · exact hRX ⟨i.val, h⟩
        · exact Finset.sdiff_subset.trans (hRX ⟨d, Nat.lt_succ_self d⟩)
      · intro i hi
        by_cases hid : i < d
        · have hR_i : R' ⟨i, by omega⟩ = R ⟨i, by omega⟩ := by
            simp only [R', show i < d + 1 by omega, dite_eq_left]
          have hR_i1 : R' ⟨i + 1, by omega⟩ = R ⟨i + 1, by omega⟩ := by
            simp only [R', show i + 1 < d + 1 by omega, dite_eq_left]
          have hF_i : ℱ' ⟨i, hi⟩ = ℱ ⟨i, hid⟩ := by
            simp only [ℱ', hid, dite_eq_left]
          rw [hR_i, hR_i1, hF_i]
          exact hstep i hid
        · have heq : i = d := by omega
          have hR_i : R' ⟨i, by omega⟩ = R ⟨d, Nat.lt_succ_self d⟩ := by
            simp only [R', show i < d + 1 by omega, dite_eq_left]
            congr 1; exact Fin.ext heq
          have hR_i1 : R' ⟨i + 1, by omega⟩ =
              R ⟨d, Nat.lt_succ_self d⟩ \ ℱd.image (fun ψ => ψ v₀) := by
            simp only [R', show ¬ (i + 1 < d + 1) by omega, dite_eq_right, not_false_eq_true]
          have hF_i : ℱ' ⟨i, hi⟩ = ℱd := by
            simp only [ℱ', hid, dite_eq_right, not_false_eq_true]
          have hidx_eq : (⟨i, lt_of_lt_of_le hi hd⟩ : Fin s) = ⟨d, by omega⟩ := Fin.ext heq
          rw [hR_i, hR_i1, hF_i, hidx_eq]
          exact ⟨hℱd_valid, rfl, hℱd_shrink⟩
  obtain ⟨R, ℱ, hR0, hRX, hstep⟩ := hrounds s le_rfl
  -- Monotonicity of R
  have hR_antitone : ∀ {a b : ℕ} (ha : a ≤ s) (hb : b ≤ s), a ≤ b →
      R ⟨b, by omega⟩ ⊆ R ⟨a, by omega⟩ := by
    intro a b ha hb hab
    induction hab with
    | refl => exact Finset.Subset.refl _
    | @step m hle ih =>
      have hm := (hstep m (by omega)).2.1
      rw [hm]
      exact Finset.sdiff_subset.trans (ih (by omega))
  -- Show R s = ∅
  have hRs_card : ∀ d (hd : d ≤ s), ((R ⟨d, by omega⟩).card : ℝ) ≤ (X.card : ℝ) / ω ^ d := by
    intro d hd
    induction d with
    | zero =>
      simp only [pow_zero, div_one]
      rw [hR0]
    | succ d ih =>
      have h1 := (hstep d (by omega)).2.2
      have h2 := ih (by omega)
      calc ((R ⟨d + 1, by omega⟩).card : ℝ)
          ≤ ((R ⟨d, by omega⟩).card : ℝ) / ω := h1
        _ ≤ ((X.card : ℝ) / ω ^ d) / ω := div_le_div_of_nonneg_right h2 hω_pos.le
        _ = (X.card : ℝ) / ω ^ (d + 1) := by rw [div_div, pow_succ]
  have hRs_empty : R ⟨s, Nat.lt_succ_self s⟩ = ∅ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have := paramN_ge_24 hn; positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have := paramN_ge_24 hn; exact_mod_cast (by omega : 1 ≤ n)
    have hωs_ge_n : (n : ℝ) ≤ ω ^ s := by
      rw [← Real.rpow_natCast]
      simp only [ω]
      rw [← Real.rpow_mul hn_pos.le]
      have hexp : (1 : ℝ) ≤ ε' * (s : ℝ) := by
        have := one_div_le_paramS (ε' := ε')
        rwa [div_le_iff₀ hε0, mul_comm] at this
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (ε' * (s : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 hexp
    have hX_div : (X.card : ℝ) ≤ (n : ℝ) / ω := by
      rwa [Real.rpow_neg hn_pos.le, inv_mul_eq_div] at hX_le
    have hlt1 : ((R ⟨s, Nat.lt_succ_self s⟩).card : ℝ) < 1 := by
      calc ((R ⟨s, Nat.lt_succ_self s⟩).card : ℝ)
          ≤ (X.card : ℝ) / ω ^ s := hRs_card s le_rfl
        _ ≤ ((n : ℝ) / ω) / ω ^ s := div_le_div_of_nonneg_right hX_div (pow_nonneg hω_pos.le s)
        _ = (n : ℝ) / (ω * ω ^ s) := by rw [div_div]
        _ ≤ (n : ℝ) / (ω * (n : ℝ)) :=
            div_le_div_of_nonneg_left hn_pos.le (by positivity)
              (mul_le_mul_of_nonneg_left hωs_ge_n hω_pos.le)
        _ = 1 / ω := by field_simp
        _ < 1 := by rw [div_lt_one hω_pos]; linarith
    have hcard0 : (R ⟨s, Nat.lt_succ_self s⟩).card = 0 := by
      have : (R ⟨s, Nat.lt_succ_self s⟩).card < 1 := by exact_mod_cast hlt1
      omega
    exact Finset.card_eq_zero.1 hcard0
  -- Reverse-order extraction on suffix length d = 0..s
  have hextract : ∀ d ≤ s,
      ∃ ℱ_suf : Finset (Fin r → Fin n),
        (∀ ψ ∈ ℱ_suf, ∃ j : Fin s, s - d ≤ j.val ∧ ψ ∈ ℱ j) ∧
        (∀ ψ₁ ∈ ℱ_suf, ∀ ψ₂ ∈ ℱ_suf, ψ₁ ≠ ψ₂ →
          Disjoint (Finset.univ.image ψ₁) (Finset.univ.image ψ₂)) ∧
        (∀ x ∈ R ⟨s - d, by omega⟩, ∃ ψ ∈ ℱ_suf, x ∈ Tprev.image ψ) := by
    intro d hd
    induction d with
    | zero =>
      refine ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim, ?_⟩
      intro x hx
      have : R ⟨s - 0, by omega⟩ = ∅ := by simpa using hRs_empty
      rw [this] at hx
      exact (Finset.notMem_empty _ hx).elim
    | succ d ih =>
      obtain ⟨prev, hprev_orig, hprev_disj, hprev_cov⟩ := ih (by omega)
      let idx := s - (d + 1)
      have hidx_lt : idx < s := by omega
      let j : Fin s := ⟨idx, hidx_lt⟩
      let U_prev : Finset (Fin n) := prev.biUnion (fun ψ => Finset.univ.image ψ)
      let ℱ_cur : Finset (Fin r → Fin n) := (ℱ j).filter (fun ψ => ψ v₀ ∉ U_prev)
      have hstep_j := hstep idx hidx_lt
      refine ⟨prev ∪ ℱ_cur, ?_, ?_, ?_⟩
      · intro ψ hψ
        rcases Finset.mem_union.1 hψ with hψ | hψ
        · rcases hprev_orig ψ hψ with ⟨j', hj', hmem⟩
          exact ⟨j', by omega, hmem⟩
        · exact ⟨j, by dsimp [j, idx]; omega, (Finset.mem_filter.1 hψ).1⟩
      · intro ψ₁ hψ₁ ψ₂ hψ₂ hne
        have hcross : ∀ ψ_a ∈ ℱ_cur, ∀ ψ_b ∈ prev,
            Disjoint (Finset.univ.image ψ_a) (Finset.univ.image ψ_b) := by
          intro ψ_a hψa ψ_b hψb
          rcases hprev_orig ψ_b hψb with ⟨j₂, hj₂, hψb_mem⟩
          have hstep_j₂ := hstep j₂.val j₂.isLt
          have hvalid_a := hstep_j.1.1 ψ_a (Finset.mem_filter.1 hψa).1
          have hvalid_b := hstep_j₂.1.1 ψ_b hψb_mem
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.1 hx1 with ⟨u1, _, rfl⟩
          rcases Finset.mem_image.1 hx2 with ⟨u2, _, hEq⟩
          by_cases hu1 : u1 = v₀
          · rw [hu1] at hEq
            have hnotU := (Finset.mem_filter.1 hψa).2
            exact hnotU (Finset.mem_biUnion.2
              ⟨ψ_b, hψb, hEq ▸ Finset.mem_image_of_mem ψ_b (Finset.mem_univ u2)⟩)
          · by_cases hu2 : u2 = v₀
            · rw [hu2] at hEq
              have hnotR : ψ_a u1 ∉ R ⟨idx, by omega⟩ :=
                (Finset.mem_sdiff.1 (hvalid_a.2.2.1 u1 hu1)).2
              have hidx_le : idx ≤ j₂.val := by change s - (d + 1) ≤ j₂.val; omega
              have hinR : ψ_b v₀ ∈ R ⟨idx, by omega⟩ :=
                hR_antitone (by omega) (by omega) hidx_le hvalid_b.2.1
              exact hnotR (hEq ▸ hinR)
            · have hslice_a : ψ_a u1 ∈ partSlice n s j :=
                (Finset.mem_sdiff.1 (hvalid_a.2.2.1 u1 hu1)).1
              have hslice_b : ψ_b u2 ∈ partSlice n s j₂ :=
                (Finset.mem_sdiff.1 (hvalid_b.2.2.1 u2 hu2)).1
              have hj_ne : j ≠ j₂ := fun h => by
                have := congrArg Fin.val h; simp [j, idx] at this; omega
              exact Finset.disjoint_left.1 (partSlice_disjoint hj_ne) hslice_a (hEq ▸ hslice_b)
        rcases Finset.mem_union.1 hψ₁ with hψ₁ | hψ₁ <;>
          rcases Finset.mem_union.1 hψ₂ with hψ₂ | hψ₂
        · exact hprev_disj ψ₁ hψ₁ ψ₂ hψ₂ hne
        · exact (hcross ψ₂ hψ₂ ψ₁ hψ₁).symm
        · exact hcross ψ₁ hψ₁ ψ₂ hψ₂
        · exact hstep_j.1.2 ψ₁ (Finset.mem_filter.1 hψ₁).1 ψ₂ (Finset.mem_filter.1 hψ₂).1 hne
      · intro x hx
        by_cases hx_next : x ∈ R ⟨s - d, by omega⟩
        · rcases hprev_cov x hx_next with ⟨ψ, hψ, hxψ⟩
          exact ⟨ψ, Finset.mem_union_left _ hψ, hxψ⟩
        · have hR_eq : R ⟨s - d, by omega⟩ =
              R ⟨idx, by omega⟩ \ (ℱ j).image (fun ψ => ψ v₀) := by
            have : (⟨s - d, by omega⟩ : Fin (s + 1)) = ⟨idx + 1, by omega⟩ :=
              Fin.ext (by dsimp [idx]; omega)
            rw [this]
            exact hstep_j.2.1
          rw [hR_eq, Finset.mem_sdiff] at hx_next
          have hx_img : x ∈ (ℱ j).image (fun ψ => ψ v₀) := by
            by_contra hnot; exact hx_next ⟨hx, hnot⟩
          rcases Finset.mem_image.1 hx_img with ⟨ψ, hψ, hψx⟩
          by_cases hnotU : ψ v₀ ∉ U_prev
          · refine ⟨ψ, Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hψ, hnotU⟩), ?_⟩
            exact Finset.mem_image.2 ⟨v₀, hv0_Tprev, hψx⟩
          · push Not at hnotU
            rcases Finset.mem_biUnion.1 hnotU with ⟨ψ', hψ', hxψ'⟩
            rcases Finset.mem_image.1 hxψ' with ⟨u, _, hu_eq⟩
            rcases hprev_orig ψ' hψ' with ⟨j', _, hψ'_mem⟩
            have hvalid' := (hstep j'.val j'.isLt).1.1 ψ' hψ'_mem
            have hu_in : u ∈ Tprev := by
              by_contra hu_not
              exact hvalid'.2.2.2.1 u hu_not (hu_eq ▸ hψx ▸ hRX ⟨idx, by omega⟩ hx)
            refine ⟨ψ', Finset.mem_union_left _ hψ', ?_⟩
            exact Finset.mem_image.2 ⟨u, hu_in, hu_eq.trans hψx⟩
  obtain ⟨ℱ_tot, htot_orig, htot_disj, htot_cov⟩ := hextract s le_rfl
  refine ⟨ℱ_tot, ?_, ?_, htot_disj, ?_⟩
  · refine Finset.card_le_card_of_injOn (fun ψ => ψ v₀) ?_ ?_
    · intro ψ hψ
      rcases htot_orig ψ hψ with ⟨j, _, hmem⟩
      exact hRX ⟨j.val, by omega⟩ ((hstep j.val j.isLt).1.1 ψ hmem).2.1
    · intro ψ₁ hψ₁ ψ₂ hψ₂ heq
      change ψ₁ v₀ = ψ₂ v₀ at heq
      by_contra hne
      exact Finset.disjoint_left.1 (htot_disj ψ₁ hψ₁ ψ₂ hψ₂ hne)
        (Finset.mem_image_of_mem ψ₁ (Finset.mem_univ v₀))
        (heq ▸ Finset.mem_image_of_mem ψ₂ (Finset.mem_univ v₀))
  · intro ψ hψ
    rcases htot_orig ψ hψ with ⟨j, _, hmem⟩
    have hv := (hstep j.val j.isLt).1.1 ψ hmem
    exact ⟨hv.1, hv.2.2.2.2⟩
  · intro x hx
    have hx0 : x ∈ R ⟨s - s, by omega⟩ := by
      have : (⟨s - s, by omega⟩ : Fin (s + 1)) = ⟨0, Nat.zero_lt_succ s⟩ := Fin.ext (by simp)
      rw [this, hR0]; exact hx
    exact htot_cov x hx0

end RoundCovering

/-- Lemma A (Deterministic Layered-Gadget Pre-Embedding):
on `HasLayerExtEvent`, every `H ∈ ℋ_n^(k)(Δ, ε', p₁)` with well-separated `t`-gadgets
satisfies `IsPreEmbedGood` up to `s₀ = δ n`. -/
theorem lemmaA_of_layerExt
    {k n Δ : ℕ} {ε' p₁ : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n) (hp0 : 0 < p₁) (hp1 : p₁ < 1)
    (G₁ : Finset (Finset (Fin n)))
    (hExt : HasLayerExtEvent k n Δ ε' p₁ G₁)
    (H : UniformHypergraph k (Fin n))
    (hH : InFamilyH k n Δ ε' p₁ H)
    (hGad : HasWellSeparatedGadgets k n Δ ε' p₁ H) :
    IsPreEmbedGood k n (paramK k Δ ε') (paramD k Δ ε') ε' p₁
      ((n : ℝ) ^ (-ε') * (n : ℝ)) H G₁ := by
  let _ := hp1
  let _ := hH
  let K := paramK k Δ ε'
  let D := paramD k Δ ε'
  let t := paramT ε'
  let m := Nat.ceil ((n : ℝ) ^ (-ε') * (n : ℝ))
  rcases hGad with
    ⟨r, hr1, hrK, J, v₀, T, t_star, ht_star, hJ_legal, hT0, hTt, hT_mono, hT_nbhd,
      hT_noHard, hT_stab, hT_strict, τ, hτ_inj, hτ_noHard, hτ_iso, hτ_int, hτ_dist⟩
  have hD3 : 3 ≤ D := paramD_ge_three hk hΔ hε0 hε1
  intro X hX_le
  obtain ⟨ℱ_tot, hℱ_card, hℱ_valid, hℱ_disj, hℱ_cov⟩ :=
    extract_disjoint_cover hk hΔ hε0 hε1 hn hp0 hExt hr1 hrK J v₀ T t_star ht_star
      hJ_legal hT0 hTt hT_mono hT_nbhd hT_noHard hT_stab hT_strict X hX_le
  let ℓ := ℱ_tot.card
  have hX_le_m : X.card ≤ m := by
    exact_mod_cast (hX_le.trans (Nat.le_ceil _))
  have hℓ_le_m : ℓ ≤ m := hℱ_card.trans hX_le_m
  let eF : Fin ℓ ≃ ℱ_tot := ℱ_tot.equivFin.symm
  let idxM : Fin ℓ → Fin m := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hℓ_le_m⟩
  let partOf : Fin ℓ → Finset (Fin n) := fun i => Finset.univ.image (τ (idxM i))
  let parts : Finset (Finset (Fin n)) := Finset.univ.image partOf
  let W : Finset (Fin n) := parts.biUnion id
  have hpart_card : ∀ i : Fin ℓ, (partOf i).card = r := fun i => by
    simp [partOf, Finset.card_image_of_injective _ (hτ_inj (idxM i))]
  have hpart_dist : ∀ i₁ i₂ : Fin ℓ, i₁ ≠ i₂ → DistAtLeast H D (partOf i₁) (partOf i₂) := by
    intro i₁ i₂ hne
    refine hτ_dist (idxM i₁) (idxM i₂) (fun h => hne (Fin.ext (congrArg (fun x : Fin m => x.val) h)))
  have hpart_disj : ∀ i₁ i₂ : Fin ℓ, i₁ ≠ i₂ → Disjoint (partOf i₁) (partOf i₂) :=
    fun i₁ i₂ hne => distAtLeast_disjoint (by omega) (hpart_dist i₁ i₂ hne)
  have hparts_dist : ∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → DistAtLeast H D P Q := by
    intro P hP Q hQ hPQ
    rcases Finset.mem_image.1 hP with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.1 hQ with ⟨i₂, _, rfl⟩
    exact hpart_dist i₁ i₂ (fun h => hPQ (congrArg partOf h))
  have hW_suit : IsSuitable k n K D ε' p₁ H W := by
    refine ⟨parts, ?_, hparts_dist, rfl⟩
    intro P hP
    rcases Finset.mem_image.1 hP with ⟨i, _, rfl⟩
    rw [hpart_card i]
    exact ⟨hr1, hrK, hτ_noHard (idxM i)⟩
  have hW_card : W.card ≤ K * X.card := by
    calc W.card
        ≤ ∑ P ∈ parts, P.card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ parts, K := Finset.sum_le_sum fun P hP => by
          rcases Finset.mem_image.1 hP with ⟨i, _, rfl⟩
          rw [hpart_card i]; exact hrK
      _ = parts.card * K := by simp
      _ ≤ ℓ * K := Nat.mul_le_mul_right K (Finset.card_image_le.trans (by simp))
      _ ≤ X.card * K := Nat.mul_le_mul_right K hℱ_card
      _ = K * X.card := Nat.mul_comm _ _
  -- Glue φ₀ on W via φ₀ (τ (idxM i) u) = (eF i).1 u
  let φ₀ : Fin n → Fin n := fun w =>
    if hw : ∃ i : Fin ℓ, w ∈ partOf i then
      let i := Classical.choose hw
      let hi := Classical.choose_spec hw
      let u := Classical.choose (Finset.mem_image.1 hi)
      (eF i).1 u
    else w
  have hφ₀_apply : ∀ (i : Fin ℓ) (u : Fin r), φ₀ (τ (idxM i) u) = (eF i).1 u := by
    intro i u
    have hw : ∃ i' : Fin ℓ, τ (idxM i) u ∈ partOf i' :=
      ⟨i, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
    simp only [φ₀, dite_eq_left, hw]
    set i' := Classical.choose hw
    have hi' : τ (idxM i) u ∈ partOf i' := Classical.choose_spec hw
    have hi_eq : i' = i := by
      by_contra hne
      exact Finset.disjoint_left.1 (hpart_disj i' i hne) hi'
        (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    set u' := Classical.choose (Finset.mem_image.1 hi')
    have hu' : u' ∈ Finset.univ ∧ τ (idxM i') u' = τ (idxM i) u :=
      Classical.choose_spec (Finset.mem_image.1 hi')
    have hτ_eq : τ (idxM i') u' = τ (idxM i') u := hu'.2.trans (by rw [hi_eq])
    have hu_eq : u' = u := hτ_inj (idxM i') hτ_eq
    change (eF i').1 u' = (eF i).1 u
    rw [hi_eq, hu_eq]
  have hdecomp := disjoint_parts_decomp (by omega : 1 ≤ k) H parts
    (fun P hP Q hQ hne => distAtLeast_mono (by omega : 2 ≤ D) (hparts_dist P hP Q hQ hne))
  refine ⟨W, hW_suit, hW_card, φ₀, ?_, ?_, ?_⟩
  · -- Set.InjOn φ₀ W
    intro w₁ hw₁ w₂ hw₂ hEq
    rcases Finset.mem_biUnion.1 hw₁ with ⟨P₁, hP₁, hwP₁⟩
    rcases Finset.mem_image.1 hP₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.1 hwP₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_biUnion.1 hw₂ with ⟨P₂, hP₂, hwP₂⟩
    rcases Finset.mem_image.1 hP₂ with ⟨i₂, _, rfl⟩
    rcases Finset.mem_image.1 hwP₂ with ⟨u₂, _, rfl⟩
    rw [hφ₀_apply i₁ u₁, hφ₀_apply i₂ u₂] at hEq
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      have hneF : (eF i₁).1 ≠ (eF i₂).1 := fun h => hne (eF.injective (Subtype.ext h))
      exact Finset.disjoint_left.1 (hℱ_disj (eF i₁).1 (eF i₁).2 (eF i₂).1 (eF i₂).2 hneF)
        (Finset.mem_image_of_mem _ (Finset.mem_univ u₁))
        (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u₂))
    subst hi_eq
    have hu_eq : u₁ = u₂ := (hℱ_valid (eF i₁).1 (eF i₁).2).1 hEq
    rw [hu_eq]
  · -- ∀ e ∈ inducedEdges H W, e.image φ₀ ∈ G₁
    intro e he
    rcases (hdecomp.2.1 e).1 he with ⟨P, hP, heP⟩
    rcases Finset.mem_image.1 hP with ⟨i, _, rfl⟩
    rw [hτ_iso (idxM i)] at heP
    rcases Finset.mem_image.1 heP with ⟨eJ, heJ, rfl⟩
    rw [Finset.image_image]
    have himg : eJ.image (φ₀ ∘ τ (idxM i)) = eJ.image (eF i).1 :=
      Finset.image_congr fun u _ => hφ₀_apply i u
    rw [himg]
    exact (hℱ_valid (eF i).1 (eF i).2).2 eJ heJ
  · -- X ⊆ (interiorVerts H W).image φ₀
    intro x hx
    rcases hℱ_cov x hx with ⟨ψ, hψ, hxψ⟩
    rcases Finset.mem_image.1 hxψ with ⟨u, huT, rfl⟩
    let i : Fin ℓ := eF.symm ⟨ψ, hψ⟩
    have hψ_eq : (eF i).1 = ψ := congrArg Subtype.val (eF.apply_symm_apply ⟨ψ, hψ⟩)
    refine Finset.mem_image.2 ⟨τ (idxM i) u, ?_, ?_⟩
    · rw [hdecomp.2.2.1]
      refine Finset.mem_biUnion.2 ⟨partOf i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      exact hτ_int (idxM i) (Finset.mem_image_of_mem _ huT)
    · rw [hφ₀_apply i u, hψ_eq]

end HypergraphSpanning1DensityUniversality
