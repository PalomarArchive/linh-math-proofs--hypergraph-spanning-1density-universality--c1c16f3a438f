module

public import HypergraphBase
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# HardCore: Hard-Core Calculus, Russo Identity, KL Upper Bound, and Bernoulli Helpers

Formalizes Lemma 2.1 (Hard-Core Calculus, Russo Identity, KL Upper Bound, and Slope Monotonicity):
1. Detailed balance (`blockProb_eq_one_sub_marg_div`, `hcMarg_singleton_le`,
   `expectedBlocked_eq_card_sub_expected_card_div`).
2. Russo identity and $u$-derivative (`hasDerivAt_negLogIndep`, `hasDerivAt_negLogIndep_u`).
3. KL upper bound via 1-vertex induction (`negLogIndep_le_neg_log_one_sub_mul_expectedBlocked`,
   `hcSlack_nonneg`, `hcSlack_le_expectedBlocked`) and slope monotonicity
   (`monotoneOn_negLogIndep_div_neg_log`).
4. Auxiliary Bernoulli subset lemmas (`indepProb_antitone`, `negLogIndep_activeVerts`,
   `bernProb_union_conv`, `sum_bernProb_filter_mono`) reused by `ParkPham`, `MainCover`,
   and `Universality`.
-/

@[expose] public section

namespace HypergraphSpanning1DensityUniversality

open scoped BigOperators

section HardCoreCalculus

variable {α : Type*} [DecidableEq α]

/-! ## Part 1: Detailed Balance & Expected Blocked Vertices -/

/-- Lemma 2.1(1) (vertex detailed balance): $b_v(\mathcal{H}, \rho) = 1 - p_{\{v\}}^{\mathcal{H}, \rho} / \rho$. -/
theorem blockProb_eq_one_sub_marg_div
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) {v : α} (hv : v ∈ V) :
    blockProb V ℋ ρ v = 1 - hcMarg V ℋ ρ {v} / ρ := by
  let I := indepSets V ℋ
  let I_in := I.filter (fun Y => v ∈ Y)
  let I_free := I.filter (fun Y => v ∉ Y ∧ insert v Y ∈ I)
  let I_blk := I.filter (fun Y => v ∈ blockedSet V ℋ Y)
  have hI_in_eq : ∑ Y ∈ I_in, hcProb V ℋ ρ Y = hcMarg V ℋ ρ {v} := by
    unfold hcMarg
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext Y
    simp [I_in, I]
  have hI_blk_eq : ∑ Y ∈ I_blk, hcProb V ℋ ρ Y = blockProb V ℋ ρ v := rfl
  have hdisj1 : Disjoint I_in I_free := by
    rw [Finset.disjoint_left]
    intro Y h1Y h2Y
    exact (Finset.mem_filter.1 h2Y).2.1 (Finset.mem_filter.1 h1Y).2
  have hdisj2 : Disjoint (I_in ∪ I_free) I_blk := by
    rw [Finset.disjoint_left]
    intro Y h1Y h2Y
    have hblk := (Finset.mem_filter.1 h2Y).2
    simp only [blockedSet, Finset.mem_filter, Finset.mem_sdiff] at hblk
    rcases Finset.mem_union.1 h1Y with hin | hfr
    · exact hblk.1.2 (Finset.mem_filter.1 hin).2
    · exact hblk.2 (Finset.mem_filter.1 hfr).2.2
  have hunion : I_in ∪ I_free ∪ I_blk = I := by
    ext Y
    simp only [I_in, I_free, I_blk, Finset.mem_union, Finset.mem_filter, blockedSet,
      Finset.mem_sdiff]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hY
      by_cases hvY : v ∈ Y
      · exact Or.inl (Or.inl ⟨hY, hvY⟩)
      · by_cases hins : insert v Y ∈ I
        · exact Or.inl (Or.inr ⟨hY, hvY, hins⟩)
        · exact Or.inr ⟨hY, ⟨hv, hvY⟩, hins⟩
  have hsum_part :
      (∑ Y ∈ I_in, hcProb V ℋ ρ Y) + (∑ Y ∈ I_free, hcProb V ℋ ρ Y) +
        (∑ Y ∈ I_blk, hcProb V ℋ ρ Y) = 1 := by
    rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, hunion]
    exact sum_hcProb hℋ h0 h1
  have hbij : ∑ Y ∈ I_in, hcProb V ℋ ρ Y = activity ρ * ∑ Z ∈ I_free, hcProb V ℋ ρ Z := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun Y _ => Y.erase v) ?_ ?_ ?_ ?_
    · intro Y hY
      rcases Finset.mem_filter.1 hY with ⟨hYI, hvY⟩
      refine Finset.mem_filter.2 ⟨indepSets_downward hYI (Finset.erase_subset v Y),
        Finset.notMem_erase v Y, ?_⟩
      rwa [Finset.insert_erase hvY]
    · intro Y₁ hY₁ Y₂ hY₂ heq
      have hv1 : v ∈ Y₁ := (Finset.mem_filter.1 hY₁).2
      have hv2 : v ∈ Y₂ := (Finset.mem_filter.1 hY₂).2
      rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
    · intro Z hZ
      rcases Finset.mem_filter.1 hZ with ⟨_, hvZ, hinsZ⟩
      refine ⟨insert v Z, Finset.mem_filter.2 ⟨hinsZ, Finset.mem_insert_self v Z⟩, ?_⟩
      exact Finset.erase_insert hvZ
    · intro Y hY
      rcases Finset.mem_filter.1 hY with ⟨hYI, hvY⟩
      have hYI' : Y ∈ indepSets V ℋ := hYI
      have heraseI : Y.erase v ∈ indepSets V ℋ := indepSets_downward hYI (Finset.erase_subset v Y)
      simp only [hcProb, hYI', heraseI, ↓reduceIte]
      have hcard : Y.card = (Y.erase v).card + 1 := (Finset.card_erase_add_one hvY).symm
      rw [hcard, pow_succ]
      ring
  have hρne : ρ ≠ 0 := h0.ne'
  have h1ρne : 1 - ρ ≠ 0 := (sub_pos.2 h1).ne'
  rw [hI_in_eq, hI_blk_eq] at hsum_part
  rw [hI_in_eq] at hbij
  have hfree : ∑ Z ∈ I_free, hcProb V ℋ ρ Z = (1 - ρ) / ρ * hcMarg V ℋ ρ {v} := by
    have hact : activity ρ = ρ / (1 - ρ) := rfl
    rw [hact] at hbij
    field_simp [hρne, h1ρne] at hbij ⊢
    linarith
  rw [hfree] at hsum_part
  field_simp [hρne] at hsum_part ⊢
  linarith

/-- Lemma 2.1(1) (marginal bound): $p_{\{v\}}^{\mathcal{H}, \rho} \le \rho$. -/
theorem hcMarg_singleton_le
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) {v : α} (hv : v ∈ V) :
    hcMarg V ℋ ρ {v} ≤ ρ := by
  have hblk_nonneg : 0 ≤ blockProb V ℋ ρ v :=
    Finset.sum_nonneg fun Y _ => hcProb_nonneg hℋ h0 h1 Y
  rw [blockProb_eq_one_sub_marg_div hℋ h0 h1 hv] at hblk_nonneg
  have hdiv : hcMarg V ℋ ρ {v} / ρ ≤ 1 := by linarith
  exact (div_le_one h0).1 hdiv

/-- Lemma 2.1(1) (summed identity): $B_\rho(\mathcal{H}) = |V| - \mathbb{E}_{\mu_\rho^{\mathcal{H}}}[|Y|] / \rho$. -/
theorem expectedBlocked_eq_card_sub_expected_card_div
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    expectedBlocked V ℋ ρ =
      (V.card : ℝ) - (∑ Y ∈ indepSets V ℋ, hcProb V ℋ ρ Y * (Y.card : ℝ)) / ρ := by
  rw [expectedBlocked_eq_sum_blockProb]
  have hsum : ∑ v ∈ V, blockProb V ℋ ρ v = ∑ v ∈ V, (1 - hcMarg V ℋ ρ {v} / ρ) :=
    Finset.sum_congr rfl fun v hv => blockProb_eq_one_sub_marg_div hℋ h0 h1 hv
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div]
  congr 1
  congr 1
  calc ∑ v ∈ V, hcMarg V ℋ ρ {v}
      = ∑ v ∈ V, ∑ Y ∈ indepSets V ℋ, if v ∈ Y then hcProb V ℋ ρ Y else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        unfold hcMarg
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun Y _ => ?_
        simp
    _ = ∑ Y ∈ indepSets V ℋ, ∑ v ∈ V, if v ∈ Y then hcProb V ℋ ρ Y else 0 := Finset.sum_comm
    _ = ∑ Y ∈ indepSets V ℋ, hcProb V ℋ ρ Y * (Y.card : ℝ) := by
        refine Finset.sum_congr rfl fun Y hY => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hYV : Y ⊆ V := (mem_indepSets.1 hY).1
        have hfilt : V.filter (fun v => v ∈ Y) = Y := by
          ext v
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hv => hYV hv
        rw [hfilt]

/-! ## Part 2: Russo Identity & $u$-Derivative -/

private lemma hasDerivAt_activity {ρ : ℝ} (h1 : ρ < 1) :
    HasDerivAt activity (1 / (1 - ρ) ^ 2) ρ := by
  have h1ρ : 1 - ρ ≠ 0 := (sub_pos.2 h1).ne'
  have hnum : HasDerivAt (fun t : ℝ => t) 1 ρ := hasDerivAt_id ρ
  have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) ρ := by
    simpa using (hasDerivAt_id ρ).const_sub (1 : ℝ)
  have hdiv : HasDerivAt (fun t : ℝ => t / (1 - t)) ((1 * (1 - ρ) - ρ * (-1)) / (1 - ρ) ^ 2) ρ :=
    hnum.div hden h1ρ
  change HasDerivAt (fun t : ℝ => t / (1 - t)) (1 / (1 - ρ) ^ 2) ρ
  convert hdiv using 1
  field_simp [h1ρ]
  ring

private lemma hasDerivAt_hcPartition
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (h0 : 0 < ρ) (h1 : ρ < 1) :
    HasDerivAt (fun t => hcPartition V ℋ t)
      ((∑ Y ∈ indepSets V ℋ, (activity ρ) ^ Y.card * (Y.card : ℝ)) / (ρ * (1 - ρ))) ρ := by
  have hρne : ρ ≠ 0 := h0.ne'
  have h1ρne : 1 - ρ ≠ 0 := (sub_pos.2 h1).ne'
  have hsum : HasDerivAt (fun t => ∑ Y ∈ indepSets V ℋ, (activity t) ^ Y.card)
      (∑ Y ∈ indepSets V ℋ,
        ((Y.card : ℝ) * (activity ρ) ^ (Y.card - 1)) * (1 / (1 - ρ) ^ 2)) ρ := by
    refine HasDerivAt.fun_sum fun Y _ => ?_
    exact (hasDerivAt_activity h1).pow Y.card
  unfold hcPartition
  convert hsum using 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun Y _ => ?_
  cases hcard : Y.card with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ, activity]
    field_simp [hρne, h1ρne]

/-- Lemma 2.1(2) (Russo identity): $\frac{d}{d\rho} M_\rho(\mathcal{H}) = \frac{B_\rho(\mathcal{H})}{1 - \rho}$. -/
theorem hasDerivAt_negLogIndep
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    HasDerivAt (fun t => negLogIndep V ℋ t) (expectedBlocked V ℋ ρ / (1 - ρ)) ρ := by
  have h1ρ : 1 - ρ ≠ 0 := (sub_pos.2 h1).ne'
  have hZpos : 0 < hcPartition V ℋ ρ := hcPartition_pos hℋ h0 h1
  have hZne : hcPartition V ℋ ρ ≠ 0 := hZpos.ne'
  have hlog1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - ρ)) ρ := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) ρ := by
      simpa using (hasDerivAt_id ρ).const_sub (1 : ℝ)
    exact hsub.log h1ρ
  have hterm1 : HasDerivAt (fun t : ℝ => -(V.card : ℝ) * Real.log (1 - t))
      ((V.card : ℝ) / (1 - ρ)) ρ := by
    convert hlog1.const_mul (-(V.card : ℝ)) using 1
    ring
  have hlogZ : HasDerivAt (fun t => Real.log (hcPartition V ℋ t))
      (((∑ Y ∈ indepSets V ℋ, (activity ρ) ^ Y.card * (Y.card : ℝ)) / (ρ * (1 - ρ))) /
        hcPartition V ℋ ρ) ρ :=
    (hasDerivAt_hcPartition h0 h1).log hZne
  have hdiff := hterm1.sub hlogZ
  have hev : (fun t => negLogIndep V ℋ t) =ᶠ[nhds ρ]
      (fun t => -(V.card : ℝ) * Real.log (1 - t) - Real.log (hcPartition V ℋ t)) := by
    filter_upwards [Ioo_mem_nhds h0 h1] with t ht
    exact negLogIndep_eq_sub hℋ ht.1 ht.2
  have hderiv := hdiff.congr_of_eventuallyEq hev
  convert hderiv using 1
  rw [expectedBlocked_eq_card_sub_expected_card_div hℋ h0 h1]
  have hsum_eq :
      ∑ Y ∈ indepSets V ℋ, hcProb V ℋ ρ Y * (Y.card : ℝ) =
        (∑ Y ∈ indepSets V ℋ, (activity ρ) ^ Y.card * (Y.card : ℝ)) / hcPartition V ℋ ρ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun Y hY => ?_
    simp only [hcProb, hY, ↓reduceIte]
    ring
  rw [hsum_eq]
  have hρne : ρ ≠ 0 := h0.ne'
  field_simp [hρne, h1ρ, hZne]

/-- Lemma 2.1(2) ($u$-derivative): $\frac{d}{du} M_{1 - e^{-u}}(\mathcal{H}) = B_{1 - e^{-u}}(\mathcal{H})$. -/
theorem hasDerivAt_negLogIndep_u
    {V : Finset α} {ℋ : Finset (Finset α)} {u : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (hu : 0 < u) :
    HasDerivAt (fun x => negLogIndep V ℋ (1 - Real.exp (-x)))
      (expectedBlocked V ℋ (1 - Real.exp (-u))) u := by
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hexp_lt : Real.exp (-u) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have h0 : 0 < 1 - Real.exp (-u) := sub_pos.2 hexp_lt
  have h1 : 1 - Real.exp (-u) < 1 := by linarith
  have hinner : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-u)) u := by
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).neg
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
      hneg.exp
    convert hexp.const_sub (1 : ℝ) using 1
    ring
  have hcomp := (hasDerivAt_negLogIndep hℋ h0 h1).comp u hinner
  change HasDerivAt (fun x : ℝ => negLogIndep V ℋ (1 - Real.exp (-x))) _ u at hcomp
  convert hcomp using 1
  have hsub : 1 - (1 - Real.exp (-u)) = Real.exp (-u) := by ring
  rw [hsub, div_mul_cancel₀ _ hexp_pos.ne']

/-! ## Part 3: KL Upper Bound via 1-Vertex Induction & Slope Monotonicity -/

/-- Elementary 1D Bernoulli KL bound: for $0 < \rho < 1$ and $0 \le x \le \rho$,
$d_{\mathrm{KL}}(x \| \rho) \le (1 - x / \rho) (-\ln(1 - \rho))$. -/
private lemma bernoulli_kl_le {ρ x : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hx0 : 0 ≤ x) (hxρ : x ≤ ρ) :
    x * Real.log (x / ρ) + (1 - x) * Real.log ((1 - x) / (1 - ρ)) ≤
      (1 - x / ρ) * (- Real.log (1 - ρ)) := by
  have hterm1 : x * Real.log (x / ρ) ≤ 0 := by
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos hxpos.le
        (Real.log_nonpos (div_nonneg hxpos.le h0.le) ((div_le_one h0).2 hxρ))
  have h1x_pos : 0 < 1 - x := by linarith
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.2 h1
  let t : ℝ := x / ρ
  have ht0 : 0 ≤ t := div_nonneg hx0 h0.le
  have ht1 : t ≤ 1 := (div_le_one h0).2 hxρ
  have h1t0 : 0 ≤ 1 - t := sub_nonneg.2 ht1
  have hcomb : (1 - t) * (1 : ℝ) + t * (1 - ρ) = 1 - x := by
    simp only [t]
    field_simp [h0.ne']
    ring
  have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.2 (zero_le_one' ℝ))
    (Set.mem_Ici.2 h1ρ_pos.le) h1t0 ht0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, hcomb, Real.log_one, mul_zero, zero_add] at hconv
  have hlog_div : (1 - x) * Real.log ((1 - x) / (1 - ρ)) =
      (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - ρ) := by
    rw [Real.log_div h1x_pos.ne' h1ρ_pos.ne']
    ring
  have hterm2 : (1 - x) * Real.log ((1 - x) / (1 - ρ)) ≤ (1 - t) * (- Real.log (1 - ρ)) := by
    rw [hlog_div]
    calc (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - ρ)
        ≤ t * ((1 - ρ) * Real.log (1 - ρ)) - (1 - x) * Real.log (1 - ρ) :=
          sub_le_sub_right hconv _
      _ = (1 - t) * (- Real.log (1 - ρ)) := by
          simp only [t]
          field_simp [h0.ne']
          ring
  linarith

private lemma hcProb_eq_bernProb_div_indepProb
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (h1 : ρ < 1) {Y : Finset α} (hY : Y ∈ indepSets V ℋ) :
    hcProb V ℋ ρ Y = bernProb V ρ Y / indepProb V ℋ ρ := by
  have hYV : Y ⊆ V := (mem_indepSets.1 hY).1
  have hpow_ne : (1 - ρ) ^ V.card ≠ 0 := (pow_pos (sub_pos.2 h1) _).ne'
  rw [hcProb, bernProb_eq_pow_mul_activity h1 hYV, indepProb_eq_mul_hcPartition V ℋ h1]
  simp only [hY, ↓reduceIte]
  rw [mul_div_mul_left _ _ hpow_ne]

private lemma bernProb_insert_notMem {V : Finset α} {v : α} (hv : v ∉ V) {ρ : ℝ}
    {Y : Finset α} (hY : Y ⊆ V) :
    bernProb (insert v V) ρ Y = (1 - ρ) * bernProb V ρ Y := by
  have hYins : Y ⊆ insert v V := hY.trans (Finset.subset_insert v V)
  have hle : Y.card ≤ V.card := Finset.card_le_card hY
  simp only [bernProb, hY, hYins, ↓reduceIte, Finset.card_insert_of_notMem hv]
  rw [Nat.succ_sub hle, pow_succ]
  ring

private lemma bernProb_insert_mem {V : Finset α} {v : α} (hv : v ∉ V) {ρ : ℝ}
    {Y : Finset α} (hY : Y ⊆ V) :
    bernProb (insert v V) ρ (insert v Y) = ρ * bernProb V ρ Y := by
  have hvY : v ∉ Y := fun h => hv (hY h)
  have hYins : insert v Y ⊆ insert v V := Finset.insert_subset_insert v hY
  simp only [bernProb, hY, hYins, ↓reduceIte,
    Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem hvY,
    Nat.succ_sub_succ_eq_sub, pow_succ]
  ring

/-- Lemma 2.1(3) (KL upper bound): $M_\rho(\mathcal{H}) \le (-\ln(1 - \rho)) B_\rho(\mathcal{H})$. -/
theorem negLogIndep_le_neg_log_one_sub_mul_expectedBlocked
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    negLogIndep V ℋ ρ ≤ (- Real.log (1 - ρ)) * expectedBlocked V ℋ ρ := by
  induction V using Finset.induction_on generalizing ℋ with
  | empty =>
    have hℋ_empty : ℋ = ∅ := by
      ext E
      simp only [Finset.notMem_empty, iff_false]
      intro hE
      rcases (hℋ E hE).1 with ⟨x, hx⟩
      exact Finset.notMem_empty x ((hℋ E hE).2 hx)
    subst hℋ_empty
    simp [negLogIndep_empty, expectedBlocked_empty]
  | @insert v V' hv ih =>
    let ℋ₀ := ℋ.filter (fun E => v ∉ E)
    have hℋ₀ : IsHypergraphOn V' ℋ₀ := by
      intro E hE
      rcases Finset.mem_filter.1 hE with ⟨hEℋ, hvE⟩
      refine ⟨(hℋ E hEℋ).1, fun x hx => ?_⟩
      have hxins := (hℋ E hEℋ).2 hx
      rcases Finset.mem_insert.1 hxins with rfl | hxV'
      · exact absurd hx hvE
      · exact hxV'
    have h1ρ_pos : 0 < 1 - ρ := sub_pos.2 h1
    by_cases hsing : ({v} : Finset α) ∈ ℋ
    · -- Case A: `{v} ∈ ℋ`, so `v` cannot appear in any independent set.
      have hind_eq : indepSets (insert v V') ℋ = indepSets V' ℋ₀ := by
        ext Y
        simp only [mem_indepSets, ℋ₀, Finset.mem_filter]
        constructor
        · rintro ⟨hYV, hnoE⟩
          have hvY : v ∉ Y := fun hvY => hnoE {v} hsing (Finset.singleton_subset_iff.2 hvY)
          refine ⟨fun x hx => ?_, fun E hE => hnoE E hE.1⟩
          rcases Finset.mem_insert.1 (hYV hx) with rfl | hxV'
          · exact absurd hx hvY
          · exact hxV'
        · rintro ⟨hYV', hnoE⟩
          have hvY : v ∉ Y := fun hvY => hv (hYV' hvY)
          refine ⟨hYV'.trans (Finset.subset_insert v V'), fun E hE hEY => ?_⟩
          have hvE : v ∉ E := fun hvE => hvY (hEY hvE)
          exact hnoE E ⟨hE, hvE⟩ hEY
      have hP_eq : indepProb (insert v V') ℋ ρ = (1 - ρ) * indepProb V' ℋ₀ ρ := by
        unfold indepProb
        rw [hind_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y hY => ?_
        exact bernProb_insert_notMem hv (mem_indepSets.1 hY).1
      have hM_eq : negLogIndep (insert v V') ℋ ρ =
          - Real.log (1 - ρ) + negLogIndep V' ℋ₀ ρ := by
        unfold negLogIndep
        rw [hP_eq, Real.log_mul h1ρ_pos.ne' (indepProb_pos hℋ₀ h0 h1).ne']
        ring
      have hB_eq : expectedBlocked (insert v V') ℋ ρ = 1 + expectedBlocked V' ℋ₀ ρ := by
        rw [expectedBlocked_eq_card_sub_expected_card_div hℋ h0 h1,
          expectedBlocked_eq_card_sub_expected_card_div hℋ₀ h0 h1,
          Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
        have hE_eq : ∑ Y ∈ indepSets (insert v V') ℋ, hcProb (insert v V') ℋ ρ Y * (Y.card : ℝ) =
            ∑ Y ∈ indepSets V' ℋ₀, hcProb V' ℋ₀ ρ Y * (Y.card : ℝ) := by
          rw [hind_eq]
          refine Finset.sum_congr rfl fun Y hY => ?_
          have hY' : Y ∈ indepSets (insert v V') ℋ := by rwa [hind_eq]
          rw [hcProb_eq_bernProb_div_indepProb h1 hY', hcProb_eq_bernProb_div_indepProb h1 hY,
            bernProb_insert_notMem hv (mem_indepSets.1 hY).1, hP_eq,
            mul_div_mul_left _ _ h1ρ_pos.ne']
        rw [hE_eq]
        ring
      have hih := ih hℋ₀
      rw [hM_eq, hB_eq]
      linarith
    · -- Case B: `{v} ∉ ℋ`, so `ℋ₁ = {E \ {v} : E ∈ ℋ}` is a valid hypergraph on `V'`.
      let ℋ₁ := ℋ.image (fun E => E.erase v)
      have hℋ₁ : IsHypergraphOn V' ℋ₁ := by
        intro F hF
        rcases Finset.mem_image.1 hF with ⟨E, hEℋ, rfl⟩
        refine ⟨?_, fun x hx => ?_⟩
        · by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hE_eq : E = {v} := by
            ext x
            simp only [Finset.mem_singleton]
            constructor
            · intro hx
              by_contra hxv
              have : x ∈ E.erase v := Finset.mem_erase.2 ⟨hxv, hx⟩
              rw [hempty] at this
              exact Finset.notMem_empty x this
            · intro hxv
              rw [hxv]
              rcases (hℋ E hEℋ).1 with ⟨y, hy⟩
              by_contra hvE
              have : y ∈ E.erase v := Finset.mem_erase.2 ⟨fun h => hvE (h ▸ hy), hy⟩
              rw [hempty] at this
              exact Finset.notMem_empty y this
          exact hsing (hE_eq ▸ hEℋ)
        · have hxE : x ∈ E := Finset.mem_of_mem_erase hx
          have hxv : x ≠ v := (Finset.mem_erase.1 hx).1
          rcases Finset.mem_insert.1 ((hℋ E hEℋ).2 hxE) with rfl | hxV'
          · exact absurd rfl hxv
          · exact hxV'
      have hsub01 : ℋ₀ ⊆ ℋ₁ := by
        intro E hE
        rcases Finset.mem_filter.1 hE with ⟨hEℋ, hvE⟩
        exact Finset.mem_image.2 ⟨E, hEℋ, Finset.erase_eq_of_notMem hvE⟩
      -- Partition `indepSets (insert v V') ℋ` into `indepSets V' ℋ₀` and `image (insert v) (indepSets V' ℋ₁)`
      have hdisj : Disjoint (indepSets V' ℋ₀) ((indepSets V' ℋ₁).image (insert v)) := by
        rw [Finset.disjoint_left]
        intro Y hY0 hY1
        rcases Finset.mem_image.1 hY1 with ⟨Z, _, rfl⟩
        exact hv ((mem_indepSets.1 hY0).1 (Finset.mem_insert_self v Z))
      have hpart : indepSets (insert v V') ℋ =
          indepSets V' ℋ₀ ∪ (indepSets V' ℋ₁).image (insert v) := by
        ext Y
        simp only [Finset.mem_union, Finset.mem_image, mem_indepSets, ℋ₀, ℋ₁, Finset.mem_filter]
        constructor
        · rintro ⟨hYV, hnoE⟩
          by_cases hvY : v ∈ Y
          · right
            refine ⟨Y.erase v, ⟨fun x hx => ?_, fun F hF hFY => ?_⟩, Finset.insert_erase hvY⟩
            · have hxins := hYV (Finset.mem_of_mem_erase hx)
              rcases Finset.mem_insert.1 hxins with rfl | hxV'
              · exact absurd rfl (Finset.mem_erase.1 hx).1
              · exact hxV'
            · rcases hF with ⟨E, hEℋ, rfl⟩
              apply hnoE E hEℋ
              intro x hx
              by_cases hxv : x = v
              · exact hxv ▸ hvY
              · exact Finset.mem_of_mem_erase (hFY (Finset.mem_erase.2 ⟨hxv, hx⟩))
          · left
            refine ⟨fun x hx => ?_, fun E hE => hnoE E hE.1⟩
            rcases Finset.mem_insert.1 (hYV hx) with rfl | hxV'
            · exact absurd hx hvY
            · exact hxV'
        · rintro (⟨hYV', hnoE⟩ | ⟨Z, ⟨hZV', hnoE⟩, rfl⟩)
          · have hvY : v ∉ Y := fun hvY => hv (hYV' hvY)
            refine ⟨hYV'.trans (Finset.subset_insert v V'), fun E hE hEY => ?_⟩
            exact hnoE E ⟨hE, fun hvE => hvY (hEY hvE)⟩ hEY
          · refine ⟨Finset.insert_subset_insert v hZV', fun E hE hEZ => ?_⟩
            apply hnoE (E.erase v) ⟨E, hE, rfl⟩
            intro x hx
            have hxins := hEZ (Finset.mem_of_mem_erase hx)
            rcases Finset.mem_insert.1 hxins with rfl | hxZ
            · exact absurd rfl (Finset.mem_erase.1 hx).1
            · exact hxZ
      have hinj : Set.InjOn (insert v) (indepSets V' ℋ₁ : Set (Finset α)) := by
        intro Z₁ hZ₁ Z₂ hZ₂ heq
        have hv1 : v ∉ Z₁ := fun h => hv ((mem_indepSets.1 hZ₁).1 h)
        have hv2 : v ∉ Z₂ := fun h => hv ((mem_indepSets.1 hZ₂).1 h)
        have := congrArg (fun t => t.erase v) heq
        simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
      let P := indepProb (insert v V') ℋ ρ
      let P₀ := indepProb V' ℋ₀ ρ
      let P₁ := indepProb V' ℋ₁ ρ
      have hP_pos : 0 < P := indepProb_pos hℋ h0 h1
      have hP₀_pos : 0 < P₀ := indepProb_pos hℋ₀ h0 h1
      have hP₁_pos : 0 < P₁ := indepProb_pos hℋ₁ h0 h1
      have hP_eq : P = (1 - ρ) * P₀ + ρ * P₁ := by
        simp only [P, P₀, P₁, indepProb]
        rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun Y hY => bernProb_insert_notMem hv (mem_indepSets.1 hY).1
        · refine Finset.sum_congr rfl fun Z hZ => bernProb_insert_mem hv (mem_indepSets.1 hZ).1
      have hP₁_le_P₀ : P₁ ≤ P₀ :=
        Finset.sum_le_sum_of_subset_of_nonneg (indepSets_subset_of_hypergraph_subset hsub01)
          (fun Y _ _ => bernProb_nonneg V' h0.le h1.le Y)
      let q : ℝ := ρ * P₁ / P
      have hq_pos : 0 < q := div_pos (mul_pos h0 hP₁_pos) hP_pos
      have hq_le : q ≤ ρ := by
        have hP₁_le_P : P₁ ≤ P := by rw [hP_eq]; nlinarith
        simp only [q]
        rw [div_le_iff₀ hP_pos]
        exact mul_le_mul_of_nonneg_left hP₁_le_P h0.le
      have h1q_eq : 1 - q = (1 - ρ) * P₀ / P := by
        simp only [q]
        field_simp [hP_pos.ne']
        linarith [hP_eq]
      have h1q_pos : 0 < 1 - q := by
        rw [h1q_eq]
        exact div_pos (mul_pos h1ρ_pos hP₀_pos) hP_pos
      -- Entropy/KL decomposition for `negLogIndep`
      have hM_eq : negLogIndep (insert v V') ℋ ρ =
          (q * Real.log (q / ρ) + (1 - q) * Real.log ((1 - q) / (1 - ρ))) +
            q * negLogIndep V' ℋ₁ ρ + (1 - q) * negLogIndep V' ℋ₀ ρ := by
        have hq_div : q / ρ = P₁ / P := by
          simp only [q]
          field_simp [h0.ne', hP_pos.ne']
        have h1q_div : (1 - q) / (1 - ρ) = P₀ / P := by
          rw [h1q_eq]
          field_simp [h1ρ_pos.ne', hP_pos.ne']
        rw [hq_div, h1q_div, Real.log_div hP₁_pos.ne' hP_pos.ne',
          Real.log_div hP₀_pos.ne' hP_pos.ne']
        simp only [negLogIndep, P, P₀, P₁]
        ring
      -- Expected-card decomposition for `expectedBlocked`
      have hB_eq : expectedBlocked (insert v V') ℋ ρ =
          (1 - q / ρ) + q * expectedBlocked V' ℋ₁ ρ + (1 - q) * expectedBlocked V' ℋ₀ ρ := by
        rw [expectedBlocked_eq_card_sub_expected_card_div hℋ h0 h1,
          expectedBlocked_eq_card_sub_expected_card_div hℋ₀ h0 h1,
          expectedBlocked_eq_card_sub_expected_card_div hℋ₁ h0 h1,
          Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
        have hE_eq :
            ∑ Y ∈ indepSets (insert v V') ℋ, hcProb (insert v V') ℋ ρ Y * (Y.card : ℝ) =
              q + q * (∑ Z ∈ indepSets V' ℋ₁, hcProb V' ℋ₁ ρ Z * (Z.card : ℝ)) +
                (1 - q) * (∑ Y ∈ indepSets V' ℋ₀, hcProb V' ℋ₀ ρ Y * (Y.card : ℝ)) := by
          rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj]
          have hsum0 : ∑ Y ∈ indepSets V' ℋ₀, hcProb (insert v V') ℋ ρ Y * (Y.card : ℝ) =
              (1 - q) * ∑ Y ∈ indepSets V' ℋ₀, hcProb V' ℋ₀ ρ Y * (Y.card : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun Y hY => ?_
            have hY' : Y ∈ indepSets (insert v V') ℋ := by
              rw [hpart]; exact Finset.mem_union_left _ hY
            rw [hcProb_eq_bernProb_div_indepProb h1 hY', hcProb_eq_bernProb_div_indepProb h1 hY,
              bernProb_insert_notMem hv (mem_indepSets.1 hY).1, h1q_eq]
            change ((1 - ρ) * bernProb V' ρ Y) / P * (Y.card : ℝ) =
              (1 - ρ) * P₀ / P * (bernProb V' ρ Y / P₀ * (Y.card : ℝ))
            field_simp [hP_pos.ne', hP₀_pos.ne']
          have hsum1 : ∑ Z ∈ indepSets V' ℋ₁,
              hcProb (insert v V') ℋ ρ (insert v Z) * ((insert v Z).card : ℝ) =
              q + q * ∑ Z ∈ indepSets V' ℋ₁, hcProb V' ℋ₁ ρ Z * (Z.card : ℝ) := by
            have hterm : ∑ Z ∈ indepSets V' ℋ₁,
                hcProb (insert v V') ℋ ρ (insert v Z) * ((insert v Z).card : ℝ) =
                q * ∑ Z ∈ indepSets V' ℋ₁, hcProb V' ℋ₁ ρ Z * ((Z.card : ℝ) + 1) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun Z hZ => ?_
              have hZ' : insert v Z ∈ indepSets (insert v V') ℋ := by
                rw [hpart]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hZ)
              have hvZ : v ∉ Z := fun h => hv ((mem_indepSets.1 hZ).1 h)
              rw [hcProb_eq_bernProb_div_indepProb h1 hZ', hcProb_eq_bernProb_div_indepProb h1 hZ,
                bernProb_insert_mem hv (mem_indepSets.1 hZ).1,
                Finset.card_insert_of_notMem hvZ, Nat.cast_add, Nat.cast_one]
              change (ρ * bernProb V' ρ Z) / P * ((Z.card : ℝ) + 1) =
                ρ * P₁ / P * (bernProb V' ρ Z / P₁ * ((Z.card : ℝ) + 1))
              field_simp [hP_pos.ne', hP₁_pos.ne']
            rw [hterm]
            have hsplit : ∑ Z ∈ indepSets V' ℋ₁, hcProb V' ℋ₁ ρ Z * ((Z.card : ℝ) + 1) =
                (∑ Z ∈ indepSets V' ℋ₁, hcProb V' ℋ₁ ρ Z * (Z.card : ℝ)) +
                  ∑ Z ∈ indepSets V' ℋ₁, hcProb V' ℋ₁ ρ Z := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun Z _ => by ring
            rw [hsplit, sum_hcProb hℋ₁ h0 h1]
            ring
          rw [hsum0, hsum1]
          ring
        rw [hE_eq]
        field_simp [h0.ne']
        ring
      have hkl := bernoulli_kl_le h0 h1 hq_pos.le hq_le
      have hih0 := ih hℋ₀
      have hih1 := ih hℋ₁
      rw [hM_eq, hB_eq]
      nlinarith

/-- Lemma 2.1(3): $0 \le \widetilde{D}(\mathcal{H}, \rho)$. -/
theorem hcSlack_nonneg
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    0 ≤ hcSlack V ℋ ρ := by
  unfold hcSlack
  have hlog_pos : 0 < - Real.log (1 - ρ) := by
    have : Real.log (1 - ρ) < 0 := Real.log_neg (sub_pos.2 h1) (by linarith)
    linarith
  have hdiv : negLogIndep V ℋ ρ / (- Real.log (1 - ρ)) ≤ expectedBlocked V ℋ ρ := by
    rw [div_le_iff₀ hlog_pos]
    simpa [mul_comm] using negLogIndep_le_neg_log_one_sub_mul_expectedBlocked hℋ h0 h1
  linarith

/-- Lemma 2.1(3): $\widetilde{D}(\mathcal{H}, \rho) \le B_\rho(\mathcal{H})$. -/
theorem hcSlack_le_expectedBlocked
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    hcSlack V ℋ ρ ≤ expectedBlocked V ℋ ρ := by
  unfold hcSlack
  have hlog_pos : 0 < - Real.log (1 - ρ) := by
    have : Real.log (1 - ρ) < 0 := Real.log_neg (sub_pos.2 h1) (by linarith)
    linarith
  have hnonneg : 0 ≤ negLogIndep V ℋ ρ / (- Real.log (1 - ρ)) :=
    div_nonneg (negLogIndep_nonneg hℋ h0 h1) hlog_pos.le
  linarith

private lemma hasDerivAt_negLogIndep_div_neg_log
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    HasDerivAt (fun t => negLogIndep V ℋ t / (- Real.log (1 - t)))
      (((- Real.log (1 - ρ)) * expectedBlocked V ℋ ρ - negLogIndep V ℋ ρ) /
        ((1 - ρ) * (- Real.log (1 - ρ)) ^ 2)) ρ := by
  have h1ρ : 1 - ρ ≠ 0 := (sub_pos.2 h1).ne'
  have hlog_pos : 0 < - Real.log (1 - ρ) := by
    have : Real.log (1 - ρ) < 0 := Real.log_neg (sub_pos.2 h1) (by linarith)
    linarith
  have hnum := hasDerivAt_negLogIndep hℋ h0 h1
  have hden : HasDerivAt (fun t : ℝ => - Real.log (1 - t)) (1 / (1 - ρ)) ρ := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) ρ := by
      simpa using (hasDerivAt_id ρ).const_sub (1 : ℝ)
    convert (hsub.log h1ρ).neg using 1
    ring
  convert hnum.div hden hlog_pos.ne' using 1
  field_simp [h1ρ, hlog_pos.ne']

/-- Lemma 2.1(3) (slope monotonicity): $\rho \mapsto \frac{M_\rho(\mathcal{H})}{-\ln(1 - \rho)}$ is nondecreasing on $(0, 1)$. -/
theorem monotoneOn_negLogIndep_div_neg_log
    {V : Finset α} {ℋ : Finset (Finset α)} (hℋ : IsHypergraphOn V ℋ) :
    MonotoneOn (fun ρ => negLogIndep V ℋ ρ / (- Real.log (1 - ρ))) (Set.Ioo 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro ρ hρ
    exact (hasDerivAt_negLogIndep_div_neg_log hℋ hρ.1 hρ.2).continuousAt.continuousWithinAt
  · intro ρ hρ
    rw [interior_Ioo] at hρ
    exact (hasDerivAt_negLogIndep_div_neg_log hℋ hρ.1 hρ.2).differentiableAt.differentiableWithinAt
  · intro ρ hρ
    rw [interior_Ioo] at hρ
    rw [(hasDerivAt_negLogIndep_div_neg_log hℋ hρ.1 hρ.2).deriv]
    have hlog_pos : 0 < - Real.log (1 - ρ) := by
      have : Real.log (1 - ρ) < 0 := Real.log_neg (sub_pos.2 hρ.2) (by linarith [hρ.1])
      linarith
    have hnum : 0 ≤ (- Real.log (1 - ρ)) * expectedBlocked V ℋ ρ - negLogIndep V ℋ ρ :=
      sub_nonneg.2 (negLogIndep_le_neg_log_one_sub_mul_expectedBlocked hℋ hρ.1 hρ.2)
    have hden : 0 < (1 - ρ) * (- Real.log (1 - ρ)) ^ 2 :=
      mul_pos (sub_pos.2 hρ.2) (sq_pos_of_pos hlog_pos)
    exact div_nonneg hnum hden.le

/-! ## Part 4: Auxiliary Bernoulli Subset Lemmas -/

/-- Monotonicity of independent-set probability in density: $\rho_1 \le \rho_2 \implies \Pr(V_{\rho_2} \in \mathcal{I}) \le \Pr(V_{\rho_1} \in \mathcal{I})$. -/
theorem indepProb_antitone
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ₁ ρ₂ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ₁) (hle : ρ₁ ≤ ρ₂) (h1 : ρ₂ < 1) :
    indepProb V ℋ ρ₂ ≤ indepProb V ℋ ρ₁ := by
  have hmono : MonotoneOn (fun t => negLogIndep V ℋ t) (Set.Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · intro ρ hρ
      exact (hasDerivAt_negLogIndep hℋ hρ.1 hρ.2).continuousAt.continuousWithinAt
    · intro ρ hρ
      rw [interior_Ioo] at hρ
      exact (hasDerivAt_negLogIndep hℋ hρ.1 hρ.2).differentiableAt.differentiableWithinAt
    · intro ρ hρ
      rw [interior_Ioo] at hρ
      rw [(hasDerivAt_negLogIndep hℋ hρ.1 hρ.2).deriv]
      exact div_nonneg (expectedBlocked_nonneg hℋ hρ.1 hρ.2) (sub_pos.2 hρ.2).le
  have hM := hmono ⟨h0, lt_of_le_of_lt hle h1⟩ ⟨lt_of_lt_of_le h0 hle, h1⟩ hle
  unfold negLogIndep at hM
  have hlog : Real.log (indepProb V ℋ ρ₂) ≤ Real.log (indepProb V ℋ ρ₁) := by linarith
  exact (Real.log_le_log_iff (indepProb_pos hℋ (lt_of_lt_of_le h0 hle) h1)
    (indepProb_pos hℋ h0 (lt_of_le_of_lt hle h1))).1 hlog

/-- Active-vertex invariance of $M_\rho(\mathcal{F})$: restricting $V$ to $V_{\mathrm{act}}(\mathcal{F})$ leaves $M_\rho(\mathcal{F})$ unchanged. -/
theorem negLogIndep_activeVerts
    {V : Finset α} {ℱ : Finset (Finset α)} {ρ : ℝ}
    (hℱ : IsHypergraphOn V ℱ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    negLogIndep (activeVerts ℱ) ℱ ρ = negLogIndep V ℱ ρ := by
  unfold negLogIndep
  congr 1
  let A := activeVerts ℱ
  let R := V \ A
  have hAV : A ⊆ V := activeVerts_subset hℱ
  have hdisjAR : Disjoint A R := Finset.disjoint_sdiff
  have hunionAR : A ∪ R = V := Finset.union_sdiff_of_subset hAV
  have hcardAR : A.card + R.card = V.card := by
    rw [← Finset.card_union_of_disjoint hdisjAR, hunionAR]
  have hprod : indepProb V ℱ ρ = indepProb A ℱ ρ * ∑ Z ∈ R.powerset, bernProb R ρ Z := by
    unfold indepProb
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · rintro ⟨X, Z⟩ hp
      rcases Finset.mem_product.1 hp with ⟨hX, hZ⟩
      rcases mem_indepSets.1 hX with ⟨hXA, hXno⟩
      have hZR : Z ⊆ R := Finset.mem_powerset.1 hZ
      rw [mem_indepSets]
      refine ⟨(Finset.union_subset_union hXA hZR).trans (by rw [hunionAR]), fun E hE hEXZ => ?_⟩
      apply hXno E hE
      have hEA : E ⊆ A := (isHypergraphOn_activeVerts hℱ E hE).2
      intro x hx
      rcases Finset.mem_union.1 (hEXZ hx) with hxX | hxZ
      · exact hxX
      · exact absurd (hZR hxZ) (Finset.disjoint_left.1 hdisjAR (hEA hx))
    · rintro ⟨X₁, Z₁⟩ hp₁ ⟨X₂, Z₂⟩ hp₂ heq
      rcases Finset.mem_product.1 hp₁ with ⟨hX₁, hZ₁⟩
      rcases Finset.mem_product.1 hp₂ with ⟨hX₂, hZ₂⟩
      have hXA₁ : X₁ ⊆ A := (mem_indepSets.1 hX₁).1
      have hXA₂ : X₂ ⊆ A := (mem_indepSets.1 hX₂).1
      have hZR₁ : Z₁ ⊆ R := Finset.mem_powerset.1 hZ₁
      have hZR₂ : Z₂ ⊆ R := Finset.mem_powerset.1 hZ₂
      have hXeq : X₁ = X₂ := by
        ext x
        constructor
        · intro hx
          have : x ∈ X₂ ∪ Z₂ := heq ▸ Finset.mem_union_left Z₁ hx
          rcases Finset.mem_union.1 this with hx₂ | hxZ₂
          · exact hx₂
          · exact absurd (hZR₂ hxZ₂) (Finset.disjoint_left.1 hdisjAR (hXA₁ hx))
        · intro hx
          have : x ∈ X₁ ∪ Z₁ := heq.symm ▸ Finset.mem_union_left Z₂ hx
          rcases Finset.mem_union.1 this with hx₁ | hxZ₁
          · exact hx₁
          · exact absurd (hZR₁ hxZ₁) (Finset.disjoint_left.1 hdisjAR (hXA₂ hx))
      have hZeq : Z₁ = Z₂ := by
        ext x
        constructor
        · intro hx
          have : x ∈ X₂ ∪ Z₂ := heq ▸ Finset.mem_union_right X₁ hx
          rcases Finset.mem_union.1 this with hxX₂ | hx₂
          · exact absurd (hZR₁ hx) (Finset.disjoint_left.1 hdisjAR (hXA₂ hxX₂))
          · exact hx₂
        · intro hx
          have : x ∈ X₁ ∪ Z₁ := heq.symm ▸ Finset.mem_union_right X₂ hx
          rcases Finset.mem_union.1 this with hxX₁ | hx₁
          · exact absurd (hZR₂ hx) (Finset.disjoint_left.1 hdisjAR (hXA₁ hxX₁))
          · exact hx₁
      exact Prod.ext hXeq hZeq
    · intro Y hY
      rcases mem_indepSets.1 hY with ⟨hYV, hYno⟩
      refine ⟨(Y ∩ A, Y \ A), Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
      · rw [mem_indepSets]
        refine ⟨Finset.inter_subset_right, fun E hE hEYA =>
          hYno E hE (hEYA.trans Finset.inter_subset_left)⟩
      · rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff hYV (Finset.Subset.refl A)
      · ext x
        by_cases hx : x ∈ A <;> simp
    · rintro ⟨X, Z⟩ hp
      rcases Finset.mem_product.1 hp with ⟨hX, hZ⟩
      have hXA : X ⊆ A := (mem_indepSets.1 hX).1
      have hZR : Z ⊆ R := Finset.mem_powerset.1 hZ
      have hXZV : X ∪ Z ⊆ V := (Finset.union_subset_union hXA hZR).trans (by rw [hunionAR])
      have hdisjXZ : Disjoint X Z := hdisjAR.mono hXA hZR
      have hcardXZ : (X ∪ Z).card = X.card + Z.card := Finset.card_union_of_disjoint hdisjXZ
      have hleX : X.card ≤ A.card := Finset.card_le_card hXA
      have hleZ : Z.card ≤ R.card := Finset.card_le_card hZR
      have hsub_card : V.card - (X.card + Z.card) = (A.card - X.card) + (R.card - Z.card) := by
        omega
      simp only [bernProb, hXA, hZR, hXZV, ↓reduceIte, hcardXZ, hsub_card, pow_add]
      ring
  rw [hprod, sum_bernProb R ρ, mul_one]

private lemma sum_powerset_insert {s : Finset α} {a : α} (ha : a ∉ s) (g : Finset α → ℝ) :
    ∑ Y ∈ (insert a s).powerset, g Y =
      (∑ Y ∈ s.powerset, g Y) + ∑ Y ∈ s.powerset, g (insert a Y) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image]
    intro Y₁ hY₁ Y₂ hY₂ heq
    have ha1 : a ∉ Y₁ := fun h => ha (Finset.mem_powerset.1 hY₁ h)
    have ha2 : a ∉ Y₂ := fun h => ha (Finset.mem_powerset.1 hY₂ h)
    have := congrArg (fun t => t.erase a) heq
    simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
  · rw [Finset.disjoint_left]
    intro Y hY₁ hY₂
    rcases Finset.mem_image.1 hY₂ with ⟨Z, _, rfl⟩
    exact ha (Finset.mem_powerset.1 hY₁ (Finset.mem_insert_self a Z))

/-- Two-round Bernoulli union convolution: independent $W_1 \sim V_{p_1}(V)$ and $W_2 \sim V_{p_2}(V)$
satisfy $W_1 \cup W_2 \sim V_{1 - (1 - p_1)(1 - p_2)}(V)$. -/
theorem bernProb_union_conv
    (V : Finset α) (p₁ p₂ : ℝ) (f : Finset α → ℝ) :
    ∑ W₁ ∈ V.powerset, ∑ W₂ ∈ V.powerset,
      bernProb V p₁ W₁ * bernProb V p₂ W₂ * f (W₁ ∪ W₂) =
    ∑ U ∈ V.powerset, bernProb V (1 - (1 - p₁) * (1 - p₂)) U * f U := by
  induction V using Finset.induction_on generalizing f with
  | empty =>
    simp [bernProb]
  | @insert a s ha ih =>
    let q := 1 - (1 - p₁) * (1 - p₂)
    have h1q : 1 - q = (1 - p₁) * (1 - p₂) := by simp only [q]; ring
    rw [sum_powerset_insert ha]
    have hL1 : ∑ W₁ ∈ s.powerset, ∑ W₂ ∈ (insert a s).powerset,
          bernProb (insert a s) p₁ W₁ * bernProb (insert a s) p₂ W₂ * f (W₁ ∪ W₂) =
        (1 - p₁) * (1 - p₂) * (∑ U ∈ s.powerset, bernProb s q U * f U) +
          (1 - p₁) * p₂ * (∑ U ∈ s.powerset, bernProb s q U * f (insert a U)) := by
      have hsplit : ∑ W₁ ∈ s.powerset, ∑ W₂ ∈ (insert a s).powerset,
            bernProb (insert a s) p₁ W₁ * bernProb (insert a s) p₂ W₂ * f (W₁ ∪ W₂) =
          (∑ W₁ ∈ s.powerset, ∑ W₂ ∈ s.powerset,
            (1 - p₁) * (1 - p₂) * (bernProb s p₁ W₁ * bernProb s p₂ W₂ * f (W₁ ∪ W₂))) +
          (∑ W₁ ∈ s.powerset, ∑ W₂ ∈ s.powerset,
            (1 - p₁) * p₂ * (bernProb s p₁ W₁ * bernProb s p₂ W₂ * f (insert a (W₁ ∪ W₂)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun W₁ hW₁ => ?_
        have hW₁s : W₁ ⊆ s := Finset.mem_powerset.1 hW₁
        rw [sum_powerset_insert ha]
        congr 1
        · refine Finset.sum_congr rfl fun W₂ hW₂ => ?_
          rw [bernProb_insert_notMem ha hW₁s, bernProb_insert_notMem ha (Finset.mem_powerset.1 hW₂)]
          ring
        · refine Finset.sum_congr rfl fun W₂ hW₂ => ?_
          rw [bernProb_insert_notMem ha hW₁s, bernProb_insert_mem ha (Finset.mem_powerset.1 hW₂),
            Finset.union_insert]
          ring
      rw [hsplit]
      congr 1
      · simp_rw [← Finset.mul_sum]
        rw [ih f]
      · simp_rw [← Finset.mul_sum]
        rw [ih (fun U => f (insert a U))]
    have hL2 : ∑ W₁ ∈ s.powerset, ∑ W₂ ∈ (insert a s).powerset,
          bernProb (insert a s) p₁ (insert a W₁) * bernProb (insert a s) p₂ W₂ *
            f (insert a W₁ ∪ W₂) =
        p₁ * (1 - p₂) * (∑ U ∈ s.powerset, bernProb s q U * f (insert a U)) +
          p₁ * p₂ * (∑ U ∈ s.powerset, bernProb s q U * f (insert a U)) := by
      have hsplit : ∑ W₁ ∈ s.powerset, ∑ W₂ ∈ (insert a s).powerset,
            bernProb (insert a s) p₁ (insert a W₁) * bernProb (insert a s) p₂ W₂ *
              f (insert a W₁ ∪ W₂) =
          (∑ W₁ ∈ s.powerset, ∑ W₂ ∈ s.powerset,
            p₁ * (1 - p₂) * (bernProb s p₁ W₁ * bernProb s p₂ W₂ * f (insert a (W₁ ∪ W₂)))) +
          (∑ W₁ ∈ s.powerset, ∑ W₂ ∈ s.powerset,
            p₁ * p₂ * (bernProb s p₁ W₁ * bernProb s p₂ W₂ * f (insert a (W₁ ∪ W₂)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun W₁ hW₁ => ?_
        have hW₁s : W₁ ⊆ s := Finset.mem_powerset.1 hW₁
        rw [sum_powerset_insert ha]
        congr 1
        · refine Finset.sum_congr rfl fun W₂ hW₂ => ?_
          rw [bernProb_insert_mem ha hW₁s, bernProb_insert_notMem ha (Finset.mem_powerset.1 hW₂),
            Finset.insert_union]
          ring
        · refine Finset.sum_congr rfl fun W₂ hW₂ => ?_
          rw [bernProb_insert_mem ha hW₁s, bernProb_insert_mem ha (Finset.mem_powerset.1 hW₂),
            Finset.insert_union, Finset.union_insert, Finset.insert_idem]
          ring
      rw [hsplit]
      congr 1 <;> (simp_rw [← Finset.mul_sum]; rw [ih (fun U => f (insert a U))])
    rw [hL1, hL2]
    change _ = ∑ U ∈ (insert a s).powerset, bernProb (insert a s) q U * f U
    rw [sum_powerset_insert ha]
    have hR1 : ∑ U ∈ s.powerset, bernProb (insert a s) q U * f U =
        (1 - q) * ∑ U ∈ s.powerset, bernProb s q U * f U := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [bernProb_insert_notMem ha (Finset.mem_powerset.1 hU)]
      ring
    have hR2 : ∑ U ∈ s.powerset, bernProb (insert a s) q (insert a U) * f (insert a U) =
        q * ∑ U ∈ s.powerset, bernProb s q U * f (insert a U) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [bernProb_insert_mem ha (Finset.mem_powerset.1 hU)]
      ring
    rw [hR1, hR2, h1q]
    simp only [q]
    ring

/-- Monotonicity of upward-closed events under the Bernoulli subset law $V_p(V)$. -/
theorem sum_bernProb_filter_mono
    (V : Finset α) (P : Finset α → Prop) [DecidablePred P]
    (hup : ∀ S T : Finset α, S ⊆ T → T ⊆ V → P S → P T)
    {p₁ p₂ : ℝ} (h0 : 0 ≤ p₁) (hle : p₁ ≤ p₂) (h1 : p₂ ≤ 1) :
    ∑ Y ∈ V.powerset.filter P, bernProb V p₁ Y ≤
      ∑ Y ∈ V.powerset.filter P, bernProb V p₂ Y := by
  induction V using Finset.induction_on generalizing P with
  | empty =>
    simp [bernProb]
  | @insert a s ha ih =>
    have hsplit : ∀ p : ℝ,
        ∑ Y ∈ (insert a s).powerset.filter P, bernProb (insert a s) p Y =
          (1 - p) * (∑ Y ∈ s.powerset.filter P, bernProb s p Y) +
            p * (∑ Y ∈ s.powerset.filter (fun Y => P (insert a Y)), bernProb s p Y) := by
      intro p
      rw [Finset.sum_filter, sum_powerset_insert ha]
      congr 1
      · rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y hY => ?_
        split_ifs
        · exact bernProb_insert_notMem ha (Finset.mem_powerset.1 hY)
        · ring
      · rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y hY => ?_
        split_ifs
        · exact bernProb_insert_mem ha (Finset.mem_powerset.1 hY)
        · ring
    rw [hsplit p₁, hsplit p₂]
    have hup0 : ∀ S T : Finset α, S ⊆ T → T ⊆ s → P S → P T :=
      fun S T hST hTs hPS => hup S T hST (hTs.trans (Finset.subset_insert a s)) hPS
    have hup1 : ∀ S T : Finset α, S ⊆ T → T ⊆ s → P (insert a S) → P (insert a T) :=
      fun S T hST hTs hPS =>
        hup (insert a S) (insert a T) (Finset.insert_subset_insert a hST)
          (Finset.insert_subset_insert a hTs) hPS
    have hA := ih P hup0
    have hB := ih (fun Y => P (insert a Y)) hup1
    have hAB : ∑ Y ∈ s.powerset.filter P, bernProb s p₁ Y ≤
        ∑ Y ∈ s.powerset.filter (fun Y => P (insert a Y)), bernProb s p₁ Y := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun Y _ _ => bernProb_nonneg s h0 (hle.trans h1) Y)
      intro Y hY
      rcases Finset.mem_filter.1 hY with ⟨hYs, hPY⟩
      refine Finset.mem_filter.2 ⟨hYs, hup Y (insert a Y) (Finset.subset_insert a Y)
        (Finset.insert_subset_insert a (Finset.mem_powerset.1 hYs)) hPY⟩
    nlinarith

end HardCoreCalculus

end HypergraphSpanning1DensityUniversality
