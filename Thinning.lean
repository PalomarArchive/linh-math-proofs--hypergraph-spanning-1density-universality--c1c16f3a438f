module

public import HardCore
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Thinning: $\gamma$-Thinning Coupling and Universal Thinning-KL Drift

Formalizes Lemma 2.4 ($\gamma$-thinning coupling and universal thinning-KL drift):
1. Residual antichain validity (`thinRemHyp_isAntichainOn`), joint thinning factorization
   (`thin_joint_factorization`), pathwise blocked-set decomposition (`blockedSet_thin_decomp`),
   and expected blocked-set identity (`expectedBlocked_thin_decomp`).
2. Universal thinning-KL drift (`thin_kl_drift`):
   $\mathbb{E}_{A \sim \nu_\gamma}[\widetilde{D}(\mathcal{H}_A, \rho')] \le \widetilde{D}(\mathcal{H}, \rho) + \frac{\gamma}{1 - \gamma} B_\rho(\mathcal{H})$.
-/

@[expose] public section

namespace HypergraphSpanning1DensityUniversality

open scoped BigOperators

section GammaThinning

variable {α : Type*} [DecidableEq α]

lemma thinNextDensity_pos {ρ γ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < thinNextDensity ρ γ := by
  unfold thinNextDensity
  exact div_pos (mul_pos (sub_pos.2 hγ1) hρ0) (by nlinarith)

lemma thinNextDensity_lt_one {ρ γ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    thinNextDensity ρ γ < 1 := by
  unfold thinNextDensity
  rw [div_lt_one (by nlinarith)]
  nlinarith

lemma thinNextDensity_ge_mul {ρ γ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (1 - γ) * ρ ≤ thinNextDensity ρ γ := by
  unfold thinNextDensity
  have h1 : 0 < 1 - γ * ρ := by nlinarith
  rw [le_div_iff₀ h1]
  have h2 : 0 ≤ (1 - γ) * ρ := by nlinarith
  have h3 : 1 - γ * ρ ≤ 1 := by nlinarith
  nlinarith

lemma thinRemVerts_subset (V : Finset α) (ℋ : Finset (Finset α)) (A : Finset α) :
    thinRemVerts V ℋ A ⊆ V :=
  Finset.sdiff_subset

/-- Lemma 2.4(1) (residual antichain): $\mathcal{H}_A$ is an antichain on $V_A$. -/
theorem thinRemHyp_isAntichainOn
    {V : Finset α} {ℋ : Finset (Finset α)} {A : Finset α}
    (hℋ : IsAntichainOn V ℋ) (hA : A ∈ indepSets V ℋ) :
    IsAntichainOn (thinRemVerts V ℋ A) (thinRemHyp ℋ A) := by
  refine ⟨fun F hF => ?_, fun F₁ hF₁ F₂ hF₂ hsub => ?_⟩
  · rcases Finset.mem_filter.1 hF with ⟨hFmin, hFcard⟩
    have hFne : F.Nonempty := Finset.card_pos.1 (by omega)
    rcases Finset.mem_image.1 (minFamily_subset _ hFmin) with ⟨E, hE, rfl⟩
    refine ⟨hFne, fun u hu => ?_⟩
    rcases Finset.mem_sdiff.1 hu with ⟨huE, huA⟩
    have huV : u ∈ V := (hℋ.1 E hE).2 huE
    refine Finset.mem_sdiff.2 ⟨huV, fun huU => ?_⟩
    rcases Finset.mem_union.1 huU with huA' | huBlk
    · exact huA huA'
    · have hnotInd : insert u A ∉ indepSets V ℋ := (Finset.mem_filter.1 huBlk).2
      have hAV : A ⊆ V := (mem_indepSets.1 hA).1
      have hsubV : insert u A ⊆ V := Finset.insert_subset huV hAV
      have hex : ∃ E' ∈ ℋ, E' ⊆ insert u A := by
        by_contra hall
        push Not at hall
        exact hnotInd (mem_indepSets.2 ⟨hsubV, hall⟩)
      rcases hex with ⟨E', hE', hE'sub⟩
      have hE'notA : ¬ E' ⊆ A := (mem_indepSets.1 hA).2 E' hE'
      have hsdiff : E' \ A = {u} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨hxE', hxA⟩
          rcases Finset.mem_insert.1 (hE'sub hxE') with rfl | hxA'
          · rfl
          · exact False.elim (hxA hxA')
        · rintro rfl
          refine ⟨?_, huA⟩
          by_contra huE'
          apply hE'notA
          intro y hy
          rcases Finset.mem_insert.1 (hE'sub hy) with rfl | hyA
          · exact False.elim (huE' hy)
          · exact hyA
      have hsing_mem : ({u} : Finset α) ∈ ℋ.image (· \ A) :=
        Finset.mem_image.2 ⟨E', hE', hsdiff⟩
      have hsing_sub : {u} ⊆ E \ A := Finset.singleton_subset_iff.2 hu
      have heq : {u} = E \ A := (Finset.mem_filter.1 hFmin).2 {u} hsing_mem hsing_sub
      rw [← heq, Finset.card_singleton] at hFcard
      omega
  · rcases Finset.mem_filter.1 hF₁ with ⟨hF₁min, _⟩
    rcases Finset.mem_filter.1 hF₂ with ⟨hF₂min, _⟩
    exact (Finset.mem_filter.1 hF₂min).2 F₁ (minFamily_subset _ hF₁min) hsub

/-- Lemma 2.4(1): $\nu_\gamma(A) \ge 0$. -/
theorem thinLaw_nonneg
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ γ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (A : Finset α) :
    0 ≤ thinLaw V ℋ ρ γ A := by
  unfold thinLaw
  split_ifs
  · exact Finset.sum_nonneg fun Y _ =>
      mul_nonneg
        (mul_nonneg (hcProb_nonneg hℋ hρ0 hρ1 Y) (pow_nonneg hγ0.le _))
        (pow_nonneg (sub_nonneg.2 hγ1.le) _)
  · exact le_rfl

/-- Lemma 2.4(1): $\sum_{A \in \mathcal{I}(\mathcal{H})} \nu_\gamma(A) = 1$. -/
theorem sum_thinLaw
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ γ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A = 1 := by
  calc ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A
      = ∑ A ∈ indepSets V ℋ, ∑ Y ∈ indepSets V ℋ,
          if A ⊆ Y then hcProb V ℋ ρ Y * γ ^ A.card * (1 - γ) ^ (Y.card - A.card) else 0 := by
        refine Finset.sum_congr rfl fun A hA => ?_
        simp only [thinLaw, if_pos hA, Finset.sum_filter]
    _ = ∑ Y ∈ indepSets V ℋ, ∑ A ∈ indepSets V ℋ,
          if A ⊆ Y then hcProb V ℋ ρ Y * γ ^ A.card * (1 - γ) ^ (Y.card - A.card) else 0 :=
        Finset.sum_comm
    _ = ∑ Y ∈ indepSets V ℋ, hcProb V ℋ ρ Y * ∑ A ∈ Y.powerset, bernProb Y γ A := by
        refine Finset.sum_congr rfl fun Y hY => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        have hfilt : (indepSets V ℋ).filter (· ⊆ Y) = Y.powerset := by
          ext A
          simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
          exact fun hAY => indepSets_downward hY hAY
        rw [hfilt]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hAY : A ⊆ Y := Finset.mem_powerset.1 hA
        simp only [bernProb, if_pos hAY]
        ring
    _ = ∑ Y ∈ indepSets V ℋ, hcProb V ℋ ρ Y := by
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [sum_bernProb, mul_one]
    _ = 1 := sum_hcProb hℋ hρ0 hρ1

/-- Lemma 2.4(1) (independent-set characterization):
for $A \in \mathcal{I}(\mathcal{H})$ and $R$ disjoint from $A$,
$A \cup R \in \mathcal{I}_V(\mathcal{H}) \iff R \in \mathcal{I}_{V_A}(\mathcal{H}_A)$. -/
theorem indepSets_thin_iff
    {V : Finset α} {ℋ : Finset (Finset α)} {A R : Finset α}
    (hℋ : IsAntichainOn V ℋ) (hA : A ∈ indepSets V ℋ) (hdisj : Disjoint A R) :
    A ∪ R ∈ indepSets V ℋ ↔ R ∈ indepSets (thinRemVerts V ℋ A) (thinRemHyp ℋ A) := by
  constructor
  · intro hAR
    rw [mem_indepSets]
    refine ⟨fun u hu => ?_, fun F hF hFR => ?_⟩
    · have huV : u ∈ V := (mem_indepSets.1 hAR).1 (Finset.mem_union_right A hu)
      have huA : u ∉ A := fun h => Finset.disjoint_left.1 hdisj h hu
      refine Finset.mem_sdiff.2 ⟨huV, fun huU => ?_⟩
      rcases Finset.mem_union.1 huU with huA' | huBlk
      · exact huA huA'
      · have hnotInd : insert u A ∉ indepSets V ℋ := (Finset.mem_filter.1 huBlk).2
        have hsub : insert u A ⊆ A ∪ R :=
          Finset.insert_subset (Finset.mem_union_right A hu) Finset.subset_union_left
        exact hnotInd (indepSets_downward hAR hsub)
    · rcases Finset.mem_filter.1 hF with ⟨hFmin, _⟩
      rcases Finset.mem_image.1 (minFamily_subset _ hFmin) with ⟨E, hE, rfl⟩
      have hEsub : E ⊆ A ∪ R := by
        intro x hx
        by_cases hxA : x ∈ A
        · exact Finset.mem_union_left R hxA
        · exact Finset.mem_union_right A (hFR (Finset.mem_sdiff.2 ⟨hx, hxA⟩))
      exact (mem_indepSets.1 hAR).2 E hE hEsub
  · intro hR
    rw [mem_indepSets] at hR ⊢
    refine ⟨Finset.union_subset (mem_indepSets.1 hA).1 (hR.1.trans (thinRemVerts_subset V ℋ A)),
      fun E hE hEsub => ?_⟩
    have hEsdiff : E \ A ⊆ R := by
      intro x hx
      rcases Finset.mem_sdiff.1 hx with ⟨hxE, hxA⟩
      rcases Finset.mem_union.1 (hEsub hxE) with hxA' | hxR
      · exact False.elim (hxA hxA')
      · exact hxR
    rcases exists_mem_minFamily_subset (Finset.mem_image_of_mem (· \ A) hE) with ⟨F, hFmin, hFsub⟩
    have hFR : F ⊆ R := hFsub.trans hEsdiff
    rcases Finset.mem_image.1 (minFamily_subset _ hFmin) with ⟨E', hE', hE'eq⟩
    by_cases hcard2 : 2 ≤ F.card
    · exact hR.2 F (Finset.mem_filter.2 ⟨hFmin, hcard2⟩) hFR
    · have hcard01 : F.card = 0 ∨ F.card = 1 := by omega
      rcases hcard01 with h0 | h1
      · have hFempty : F = ∅ := Finset.card_eq_zero.1 h0
        have hE'subA : E' ⊆ A := Finset.sdiff_eq_empty_iff_subset.1 (hE'eq.trans hFempty)
        exact (mem_indepSets.1 hA).2 E' hE' hE'subA
      · rcases Finset.card_eq_one.1 h1 with ⟨u, huEq⟩
        have huR : u ∈ R := hFR (huEq ▸ Finset.mem_singleton_self u)
        have huRem : u ∈ thinRemVerts V ℋ A := hR.1 huR
        rcases Finset.mem_sdiff.1 huRem with ⟨huV, huNotU⟩
        have huA : u ∉ A := fun h => huNotU (Finset.mem_union_left _ h)
        have huNotBlk : u ∉ blockedSet V ℋ A := fun h => huNotU (Finset.mem_union_right _ h)
        have hE'sub : E' ⊆ insert u A := by
          intro x hx
          by_cases hxA : x ∈ A
          · exact Finset.mem_insert_of_mem hxA
          · have hxF : x ∈ F := hE'eq ▸ Finset.mem_sdiff.2 ⟨hx, hxA⟩
            rw [huEq, Finset.mem_singleton] at hxF
            exact hxF ▸ Finset.mem_insert_self u A
        have hnotInd : insert u A ∉ indepSets V ℋ := fun h => (mem_indepSets.1 h).2 E' hE' hE'sub
        exact huNotBlk (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨huV, huA⟩, hnotInd⟩)

private lemma activity_thinNextDensity {ρ γ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ1 : γ < 1) :
    activity (thinNextDensity ρ γ) = (1 - γ) * activity ρ := by
  unfold activity thinNextDensity
  have h1 : 1 - γ * ρ ≠ 0 := by nlinarith
  have h2 : 1 - ρ ≠ 0 := by linarith
  have hsub : 1 - (1 - γ) * ρ / (1 - γ * ρ) = (1 - ρ) / (1 - γ * ρ) := by
    field_simp
    ring
  rw [hsub, div_div_div_cancel_right₀ h1]
  ring

private lemma thinLaw_eq_mul_hcPartition
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ γ : ℝ} {A : Finset α}
    (hℋ : IsAntichainOn V ℋ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hA : A ∈ indepSets V ℋ) :
    thinLaw V ℋ ρ γ A =
      ((activity ρ * γ) ^ A.card / hcPartition V ℋ ρ) *
        hcPartition (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) := by
  simp only [thinLaw, if_pos hA]
  conv_rhs => rhs; rw [hcPartition]
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun R _ => A ∪ R) ?_ ?_ ?_ ?_
  · intro R hR
    have hdisj : Disjoint A R := by
      rw [Finset.disjoint_left]
      intro x hxA hxR
      have hxRem := (mem_indepSets.1 hR).1 hxR
      exact (Finset.mem_sdiff.1 hxRem).2 (Finset.mem_union_left _ hxA)
    exact Finset.mem_filter.2 ⟨(indepSets_thin_iff hℋ hA hdisj).2 hR, Finset.subset_union_left⟩
  · intro R₁ hR₁ R₂ hR₂ heq
    have hdisj1 : Disjoint A R₁ := by
      rw [Finset.disjoint_left]
      intro x hxA hxR
      exact (Finset.mem_sdiff.1 ((mem_indepSets.1 hR₁).1 hxR)).2 (Finset.mem_union_left _ hxA)
    have hdisj2 : Disjoint A R₂ := by
      rw [Finset.disjoint_left]
      intro x hxA hxR
      exact (Finset.mem_sdiff.1 ((mem_indepSets.1 hR₂).1 hxR)).2 (Finset.mem_union_left _ hxA)
    have := congrArg (· \ A) heq
    simpa [Finset.union_sdiff_cancel_left hdisj1, Finset.union_sdiff_cancel_left hdisj2] using this
  · intro Y hY
    rcases Finset.mem_filter.1 hY with ⟨hYind, hAY⟩
    have hdisj : Disjoint A (Y \ A) := Finset.disjoint_sdiff
    have hunion : A ∪ (Y \ A) = Y := Finset.union_sdiff_of_subset hAY
    refine ⟨Y \ A, (indepSets_thin_iff hℋ hA hdisj).1 (hunion.symm ▸ hYind), hunion⟩
  · intro R hR
    have hdisj : Disjoint A R := by
      rw [Finset.disjoint_left]
      intro x hxA hxR
      exact (Finset.mem_sdiff.1 ((mem_indepSets.1 hR).1 hxR)).2 (Finset.mem_union_left _ hxA)
    have hAR : A ∪ R ∈ indepSets V ℋ := (indepSets_thin_iff hℋ hA hdisj).2 hR
    simp only [hcProb, if_pos hAR, Finset.card_union_of_disjoint hdisj,
      Nat.add_sub_cancel_left, activity_thinNextDensity hρ0 hρ1 hγ1, pow_add, mul_pow]
    ring

private lemma thinLaw_pos_of_mem
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ γ : ℝ} {A : Finset α}
    (hℋ : IsAntichainOn V ℋ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hA : A ∈ indepSets V ℋ) :
    0 < thinLaw V ℋ ρ γ A := by
  rw [thinLaw_eq_mul_hcPartition hℋ hρ0 hρ1 hγ0 hγ1 hA]
  exact mul_pos
    (div_pos (pow_pos (mul_pos (activity_pos hρ0 hρ1) hγ0) _) (hcPartition_pos hℋ.1 hρ0 hρ1))
    (hcPartition_pos (thinRemHyp_isAntichainOn hℋ hA).1
      (thinNextDensity_pos hρ0 hρ1 hγ0 hγ1) (thinNextDensity_lt_one hρ0 hρ1 hγ0 hγ1))

/-- Lemma 2.4(1) (conditional law factorization):
$\Pr(Y = A \sqcup R, A_{\mathrm{draw}} = A) = \nu_\gamma(A) \mu_{\rho'}^{\mathcal{H}_A}(R)$. -/
theorem thin_joint_factorization
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ γ : ℝ} {A R : Finset α}
    (hℋ : IsAntichainOn V ℋ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hA : A ∈ indepSets V ℋ) (hR : R ∈ indepSets (thinRemVerts V ℋ A) (thinRemHyp ℋ A)) :
    hcProb V ℋ ρ (A ∪ R) * γ ^ A.card * (1 - γ) ^ R.card =
      thinLaw V ℋ ρ γ A *
        hcProb (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) R := by
  have hdisj : Disjoint A R := by
    rw [Finset.disjoint_left]
    intro x hxA hxR
    exact (Finset.mem_sdiff.1 ((mem_indepSets.1 hR).1 hxR)).2 (Finset.mem_union_left _ hxA)
  have hAR : A ∪ R ∈ indepSets V ℋ := (indepSets_thin_iff hℋ hA hdisj).2 hR
  have hZA : hcPartition (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) ≠ 0 :=
    (hcPartition_pos (thinRemHyp_isAntichainOn hℋ hA).1
      (thinNextDensity_pos hρ0 hρ1 hγ0 hγ1) (thinNextDensity_lt_one hρ0 hρ1 hγ0 hγ1)).ne'
  rw [thinLaw_eq_mul_hcPartition hℋ hρ0 hρ1 hγ0 hγ1 hA]
  simp only [hcProb, if_pos hAR, if_pos hR, Finset.card_union_of_disjoint hdisj,
    activity_thinNextDensity hρ0 hρ1 hγ1, pow_add, mul_pow]
  field_simp [hZA]

/-- Lemma 2.4(1) (pathwise blocked-set decomposition):
$U_{\mathcal{H}}(A \sqcup R) = U_{\mathcal{H}}(A) \sqcup U_{\mathcal{H}_A}(R)$. -/
theorem blockedSet_thin_decomp
    {V : Finset α} {ℋ : Finset (Finset α)} {A R : Finset α}
    (hℋ : IsAntichainOn V ℋ) (hA : A ∈ indepSets V ℋ)
    (hR : R ∈ indepSets (thinRemVerts V ℋ A) (thinRemHyp ℋ A)) :
    Disjoint (blockedSet V ℋ A) (blockedSet (thinRemVerts V ℋ A) (thinRemHyp ℋ A) R) ∧
    blockedSet V ℋ (A ∪ R) =
      blockedSet V ℋ A ∪ blockedSet (thinRemVerts V ℋ A) (thinRemHyp ℋ A) R := by
  have hdisjAR : Disjoint A R := by
    rw [Finset.disjoint_left]
    intro x hxA hxR
    exact (Finset.mem_sdiff.1 ((mem_indepSets.1 hR).1 hxR)).2 (Finset.mem_union_left _ hxA)
  have hdisjBlk : Disjoint (blockedSet V ℋ A)
      (blockedSet (thinRemVerts V ℋ A) (thinRemHyp ℋ A) R) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have huRem := blockedSet_subset (thinRemVerts V ℋ A) (thinRemHyp ℋ A) R hu2
    exact (Finset.mem_sdiff.1 huRem).2 (Finset.mem_union_right _ hu1)
  refine ⟨hdisjBlk, ?_⟩
  ext u
  simp only [Finset.mem_union, blockedSet, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨huV, huAR⟩, hnotInd⟩
    have huA : u ∉ A := fun h => huAR (Or.inl h)
    have huR : u ∉ R := fun h => huAR (Or.inr h)
    by_cases hBlkA : insert u A ∉ indepSets V ℋ
    · exact Or.inl ⟨⟨huV, huA⟩, hBlkA⟩
    · refine Or.inr ⟨⟨Finset.mem_sdiff.2 ⟨huV, fun hU => ?_⟩, huR⟩, ?_⟩
      · rcases Finset.mem_union.1 hU with h | h
        · exact huA h
        · exact hBlkA (Finset.mem_filter.1 h).2
      · have hdisj' : Disjoint A (insert u R) := Finset.disjoint_insert_right.2 ⟨huA, hdisjAR⟩
        have hins : insert u (A ∪ R) = A ∪ insert u R := by
          ext x; simp
        rw [hins, indepSets_thin_iff hℋ hA hdisj'] at hnotInd
        exact hnotInd
  · rintro (⟨⟨huV, huA⟩, hnotIndA⟩ | ⟨⟨huRem, huR⟩, hnotIndR⟩)
    · have huBlkA : u ∈ blockedSet V ℋ A :=
        Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨huV, huA⟩, hnotIndA⟩
      have huR : u ∉ R := fun h =>
        (Finset.mem_sdiff.1 ((mem_indepSets.1 hR).1 h)).2 (Finset.mem_union_right _ huBlkA)
      refine ⟨⟨huV, fun h => h.elim huA huR⟩, fun hAR => ?_⟩
      exact hnotIndA (indepSets_downward hAR
        (Finset.insert_subset_insert u Finset.subset_union_left))
    · rcases Finset.mem_sdiff.1 huRem with ⟨huV, huNotU⟩
      have huA : u ∉ A := fun h => huNotU (Finset.mem_union_left _ h)
      have hdisj' : Disjoint A (insert u R) := Finset.disjoint_insert_right.2 ⟨huA, hdisjAR⟩
      have hins : insert u (A ∪ R) = A ∪ insert u R := by
        ext x; simp
      refine ⟨⟨huV, fun h => h.elim huA huR⟩, ?_⟩
      rw [hins, indepSets_thin_iff hℋ hA hdisj']
      exact hnotIndR

/-- Lemma 2.4(1) (expected blocked-set identity):
$B_\rho(\mathcal{H}) = \mathbb{E}_{A \sim \nu_\gamma}[|S_{\mathcal{H}}(A)| + B_{\rho'}(\mathcal{H}_A)]$. -/
theorem expectedBlocked_thin_decomp
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ γ : ℝ}
    (hℋ : IsAntichainOn V ℋ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    expectedBlocked V ℋ ρ =
      ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
        ((blockedSet V ℋ A).card +
          expectedBlocked (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ)) := by
  calc expectedBlocked V ℋ ρ
      = ∑ Y ∈ indepSets V ℋ,
          hcProb V ℋ ρ Y * (blockedSet V ℋ Y).card * (∑ A ∈ Y.powerset, bernProb Y γ A) := by
        unfold expectedBlocked
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [sum_bernProb, mul_one]
    _ = ∑ Y ∈ indepSets V ℋ, ∑ A ∈ indepSets V ℋ,
          if A ⊆ Y then
            hcProb V ℋ ρ Y * γ ^ A.card * (1 - γ) ^ (Y.card - A.card) *
              (blockedSet V ℋ Y).card
          else 0 := by
        refine Finset.sum_congr rfl fun Y hY => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : (indepSets V ℋ).filter (· ⊆ Y) = Y.powerset := by
          ext A
          simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
          exact fun hAY => indepSets_downward hY hAY
        rw [hfilt]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hAY : A ⊆ Y := Finset.mem_powerset.1 hA
        simp only [bernProb, if_pos hAY]
        ring
    _ = ∑ A ∈ indepSets V ℋ, ∑ Y ∈ (indepSets V ℋ).filter (A ⊆ ·),
          hcProb V ℋ ρ Y * γ ^ A.card * (1 - γ) ^ (Y.card - A.card) *
            (blockedSet V ℋ Y).card := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.sum_filter]
    _ = ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
          ((blockedSet V ℋ A).card +
            expectedBlocked (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ)) := by
        refine Finset.sum_congr rfl fun A hA => ?_
        have hinner :
            ∑ Y ∈ (indepSets V ℋ).filter (A ⊆ ·),
              hcProb V ℋ ρ Y * γ ^ A.card * (1 - γ) ^ (Y.card - A.card) *
                (blockedSet V ℋ Y).card =
            ∑ R ∈ indepSets (thinRemVerts V ℋ A) (thinRemHyp ℋ A),
              thinLaw V ℋ ρ γ A *
                hcProb (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) R *
                ((blockedSet V ℋ A).card +
                  (blockedSet (thinRemVerts V ℋ A) (thinRemHyp ℋ A) R).card) := by
          symm
          refine Finset.sum_bij (fun R _ => A ∪ R) ?_ ?_ ?_ ?_
          · intro R hR
            have hdisj : Disjoint A R := by
              rw [Finset.disjoint_left]
              intro x hxA hxR
              exact (Finset.mem_sdiff.1 ((mem_indepSets.1 hR).1 hxR)).2
                (Finset.mem_union_left _ hxA)
            exact Finset.mem_filter.2
              ⟨(indepSets_thin_iff hℋ hA hdisj).2 hR, Finset.subset_union_left⟩
          · intro R₁ hR₁ R₂ hR₂ heq
            have hdisj1 : Disjoint A R₁ := by
              rw [Finset.disjoint_left]
              intro x hxA hxR
              exact (Finset.mem_sdiff.1 ((mem_indepSets.1 hR₁).1 hxR)).2
                (Finset.mem_union_left _ hxA)
            have hdisj2 : Disjoint A R₂ := by
              rw [Finset.disjoint_left]
              intro x hxA hxR
              exact (Finset.mem_sdiff.1 ((mem_indepSets.1 hR₂).1 hxR)).2
                (Finset.mem_union_left _ hxA)
            have := congrArg (· \ A) heq
            simpa [Finset.union_sdiff_cancel_left hdisj1,
              Finset.union_sdiff_cancel_left hdisj2] using this
          · intro Y hY
            rcases Finset.mem_filter.1 hY with ⟨hYind, hAY⟩
            have hdisj : Disjoint A (Y \ A) := Finset.disjoint_sdiff
            have hunion : A ∪ (Y \ A) = Y := Finset.union_sdiff_of_subset hAY
            exact ⟨Y \ A, (indepSets_thin_iff hℋ hA hdisj).1 (hunion.symm ▸ hYind), hunion⟩
          · intro R hR
            have hdisj : Disjoint A R := by
              rw [Finset.disjoint_left]
              intro x hxA hxR
              exact (Finset.mem_sdiff.1 ((mem_indepSets.1 hR).1 hxR)).2
                (Finset.mem_union_left _ hxA)
            have hdecomp := blockedSet_thin_decomp hℋ hA hR
            rw [Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left,
              thin_joint_factorization hℋ hρ0 hρ1 hγ0 hγ1 hA hR,
              hdecomp.2, Finset.card_union_of_disjoint hdecomp.1, Nat.cast_add]
        rw [hinner]
        have hsum1 :
            ∑ R ∈ indepSets (thinRemVerts V ℋ A) (thinRemHyp ℋ A),
              hcProb (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) R = 1 :=
          sum_hcProb (thinRemHyp_isAntichainOn hℋ hA).1
            (thinNextDensity_pos hρ0 hρ1 hγ0 hγ1) (thinNextDensity_lt_one hρ0 hρ1 hγ0 hγ1)
        calc ∑ R ∈ indepSets (thinRemVerts V ℋ A) (thinRemHyp ℋ A),
              thinLaw V ℋ ρ γ A *
                hcProb (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) R *
                ((blockedSet V ℋ A).card +
                  (blockedSet (thinRemVerts V ℋ A) (thinRemHyp ℋ A) R).card)
            = thinLaw V ℋ ρ γ A *
                ((blockedSet V ℋ A).card *
                    (∑ R ∈ indepSets (thinRemVerts V ℋ A) (thinRemHyp ℋ A),
                      hcProb (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) R) +
                  expectedBlocked (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ)) := by
              unfold expectedBlocked
              rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun R _ => by ring
          _ = thinLaw V ℋ ρ γ A *
                ((blockedSet V ℋ A).card +
                  expectedBlocked (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ)) := by
              rw [hsum1, mul_one]

/-! ## Universal Thinning-KL Drift (Lemma 2.4(2)) -/

private noncomputable def thinKL (V : Finset α) (ℋ : Finset (Finset α)) (ρ γ : ℝ) : ℝ :=
  ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A * Real.log (thinLaw V ℋ ρ γ A / bernProb V (γ * ρ) A)

private lemma bernProb_pos_of_subset {V A : Finset α} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hA : A ⊆ V) :
    0 < bernProb V p A := by
  simp only [bernProb, if_pos hA]
  exact mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.2 hp1) _)

private lemma one_sub_thinNextDensity {ρ γ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ1 : γ < 1) :
    1 - thinNextDensity ρ γ = (1 - ρ) / (1 - γ * ρ) := by
  unfold thinNextDensity
  have h1 : 1 - γ * ρ ≠ 0 := by nlinarith
  field_simp [h1]
  ring

private lemma thinLaw_div_bernProb_eq
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ γ : ℝ} {A : Finset α}
    (hℋ : IsAntichainOn V ℋ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hA : A ∈ indepSets V ℋ) :
    thinLaw V ℋ ρ γ A / bernProb V (γ * ρ) A =
      indepProb (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) *
        (1 - thinNextDensity ρ γ) ^ (blockedSet V ℋ A).card /
        indepProb V ℋ ρ := by
  have hAV : A ⊆ V := (mem_indepSets.1 hA).1
  have hρ'0 : 0 < thinNextDensity ρ γ := thinNextDensity_pos hρ0 hρ1 hγ0 hγ1
  have hρ'1 : thinNextDensity ρ γ < 1 := thinNextDensity_lt_one hρ0 hρ1 hγ0 hγ1
  have h1mρ : 1 - ρ ≠ 0 := (sub_pos.2 hρ1).ne'
  have h1mγρ : 1 - γ * ρ ≠ 0 := by nlinarith
  have h1mρ' : 1 - thinNextDensity ρ γ ≠ 0 := (sub_pos.2 hρ'1).ne'
  have hγρ : γ * ρ ≠ 0 := (mul_pos hγ0 hρ0).ne'
  have hZ : hcPartition V ℋ ρ ≠ 0 := (hcPartition_pos hℋ.1 hρ0 hρ1).ne'
  have hdisjAB : Disjoint A (blockedSet V ℋ A) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hxB).1).2 hxA
  have hAB_sub : A ∪ blockedSet V ℋ A ⊆ V :=
    Finset.union_subset hAV (blockedSet_subset V ℋ A)
  have hcard_split :
      (thinRemVerts V ℋ A).card + (blockedSet V ℋ A).card = V.card - A.card := by
    have h1 : (thinRemVerts V ℋ A).card + (A ∪ blockedSet V ℋ A).card = V.card := by
      unfold thinRemVerts
      exact Finset.card_sdiff_add_card_eq_card hAB_sub
    rw [Finset.card_union_of_disjoint hdisjAB] at h1
    omega
  have hcard_le : A.card ≤ V.card := Finset.card_le_card hAV
  have hpow_1mρ : (1 - ρ) ^ (V.card - A.card) =
      (1 - γ * ρ) ^ (V.card - A.card) *
        ((1 - thinNextDensity ρ γ) ^ (thinRemVerts V ℋ A).card *
          (1 - thinNextDensity ρ γ) ^ (blockedSet V ℋ A).card) := by
    rw [← pow_add, hcard_split, ← mul_pow, one_sub_thinNextDensity hρ0 hρ1 hγ1,
      mul_div_cancel₀ _ h1mγρ]
  have hpow_V : (1 - ρ) ^ V.card = (1 - ρ) ^ A.card * (1 - ρ) ^ (V.card - A.card) := by
    rw [← pow_add, Nat.add_sub_of_le hcard_le]
  have hmul_div : (ρ / (1 - ρ) * γ) ^ A.card = (γ * ρ) ^ A.card / (1 - ρ) ^ A.card := by
    rw [div_mul_eq_mul_div, div_pow, mul_comm ρ γ]
  rw [thinLaw_eq_mul_hcPartition hℋ hρ0 hρ1 hγ0 hγ1 hA,
    indepProb_eq_mul_hcPartition V ℋ hρ1,
    indepProb_eq_mul_hcPartition (thinRemVerts V ℋ A) (thinRemHyp ℋ A) hρ'1]
  simp only [bernProb, if_pos hAV, activity]
  rw [hmul_div, hpow_V, hpow_1mρ]
  have h1mρ_powA : (1 - ρ) ^ A.card ≠ 0 := pow_ne_zero _ h1mρ
  have h1mγρ_pow : (1 - γ * ρ) ^ (V.card - A.card) ≠ 0 := pow_ne_zero _ h1mγρ
  have h1mρ'_pow : (1 - thinNextDensity ρ γ) ^ (thinRemVerts V ℋ A).card ≠ 0 := pow_ne_zero _ h1mρ'
  have hγρ_pow : (γ * ρ) ^ A.card ≠ 0 := pow_ne_zero _ hγρ
  field_simp [h1mρ_powA, h1mγρ_pow, h1mρ'_pow, hγρ_pow, hZ]

private lemma negLogIndep_eq_thinKL_add
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ γ : ℝ}
    (hℋ : IsAntichainOn V ℋ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    negLogIndep V ℋ ρ =
      thinKL V ℋ ρ γ +
        ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
          negLogIndep (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) +
        (- Real.log (1 - thinNextDensity ρ γ)) *
          ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A * (blockedSet V ℋ A).card := by
  have hρ'0 : 0 < thinNextDensity ρ γ := thinNextDensity_pos hρ0 hρ1 hγ0 hγ1
  have hρ'1 : thinNextDensity ρ γ < 1 := thinNextDensity_lt_one hρ0 hρ1 hγ0 hγ1
  have hIpos : 0 < indepProb V ℋ ρ := indepProb_pos hℋ.1 hρ0 hρ1
  have hterm : ∀ A ∈ indepSets V ℋ,
      Real.log (thinLaw V ℋ ρ γ A / bernProb V (γ * ρ) A) =
        negLogIndep V ℋ ρ -
          negLogIndep (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) -
          (- Real.log (1 - thinNextDensity ρ γ)) * (blockedSet V ℋ A).card := by
    intro A hA
    have hIApos : 0 < indepProb (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) :=
      indepProb_pos (thinRemHyp_isAntichainOn hℋ hA).1 hρ'0 hρ'1
    have hpow_pos : 0 < (1 - thinNextDensity ρ γ) ^ (blockedSet V ℋ A).card :=
      pow_pos (sub_pos.2 hρ'1) _
    rw [thinLaw_div_bernProb_eq hℋ hρ0 hρ1 hγ0 hγ1 hA,
      Real.log_div (mul_pos hIApos hpow_pos).ne' hIpos.ne',
      Real.log_mul hIApos.ne' hpow_pos.ne', Real.log_pow]
    unfold negLogIndep
    ring
  have hKL : thinKL V ℋ ρ γ =
      (∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A) * negLogIndep V ℋ ρ -
        ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
          negLogIndep (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) -
        (- Real.log (1 - thinNextDensity ρ γ)) *
          ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A * (blockedSet V ℋ A).card := by
    unfold thinKL
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [hterm A hA]
    ring
  rw [sum_thinLaw hℋ.1 hρ0 hρ1 hγ0 hγ1, one_mul] at hKL
  linarith

private lemma mul_log_convex_div {w₀ w₁ x₀ x₁ r : ℝ}
    (hw0 : 0 ≤ w₀) (hw1 : 0 ≤ w₁) (hwsum : w₀ + w₁ = 1)
    (hx0 : 0 ≤ x₀) (hx1 : 0 ≤ x₁) (hr : 0 < r) :
    (w₀ * x₀ + w₁ * x₁) * Real.log ((w₀ * x₀ + w₁ * x₁) / r) ≤
      w₀ * (x₀ * Real.log (x₀ / r)) + w₁ * (x₁ * Real.log (x₁ / r)) := by
  have hconv := Real.convexOn_mul_log.2
    (show x₀ / r ∈ Set.Ici (0 : ℝ) from div_nonneg hx0 hr.le)
    (show x₁ / r ∈ Set.Ici (0 : ℝ) from div_nonneg hx1 hr.le)
    hw0 hw1 hwsum
  simp only [smul_eq_mul] at hconv
  have hlin : w₀ * (x₀ / r) + w₁ * (x₁ / r) = (w₀ * x₀ + w₁ * x₁) / r := by ring
  rw [hlin] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hr.le
  have hr0 : r ≠ 0 := hr.ne'
  calc (w₀ * x₀ + w₁ * x₁) * Real.log ((w₀ * x₀ + w₁ * x₁) / r)
      = r * ((w₀ * x₀ + w₁ * x₁) / r * Real.log ((w₀ * x₀ + w₁ * x₁) / r)) := by
        field_simp [hr0]
    _ ≤ r * (w₀ * (x₀ / r * Real.log (x₀ / r)) + w₁ * (x₁ / r * Real.log (x₁ / r))) := hmul
    _ = w₀ * (x₀ * Real.log (x₀ / r)) + w₁ * (x₁ * Real.log (x₁ / r)) := by
        field_simp [hr0]

private lemma binary_kl_le {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b < 1) :
    a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) ≤
      (1 - a / b) * (- Real.log (1 - b)) := by
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have h1mb : 0 < 1 - b := sub_pos.2 hb1
  have h1ma : 0 < 1 - a := by linarith
  set θ := a / b
  have hθ0 : 0 ≤ θ := div_nonneg ha0.le hb0.le
  have hθ1 : θ ≤ 1 := (div_le_one hb0).2 hab
  have h1mθ0 : 0 ≤ 1 - θ := sub_nonneg.2 hθ1
  have hsum : θ + (1 - θ) = 1 := by ring
  have hconv := Real.convexOn_mul_log.2
    (show (1 - b) ∈ Set.Ici (0 : ℝ) from h1mb.le)
    (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) from zero_le_one)
    hθ0 h1mθ0 hsum
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hconv
  have hcomb : θ * (1 - b) + (1 - θ) * 1 = 1 - a := by
    have hθb : θ * b = a := div_mul_cancel₀ a hb0.ne'
    linarith
  rw [hcomb] at hconv
  have hterm1 : a * Real.log (a / b) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha0.le (Real.log_nonpos hθ0 hθ1)
  have hterm2 : (1 - a) * Real.log ((1 - a) / (1 - b)) ≤ (1 - θ) * (- Real.log (1 - b)) := by
    rw [Real.log_div h1ma.ne' h1mb.ne', mul_sub]
    have hcoeff : θ * (1 - b) - (1 - a) = -(1 - θ) := by
      have hθb : θ * b = a := div_mul_cancel₀ a hb0.ne'
      linarith
    calc (1 - a) * Real.log (1 - a) - (1 - a) * Real.log (1 - b)
        ≤ θ * ((1 - b) * Real.log (1 - b)) - (1 - a) * Real.log (1 - b) := by linarith
      _ = (θ * (1 - b) - (1 - a)) * Real.log (1 - b) := by ring
      _ = (1 - θ) * (- Real.log (1 - b)) := by rw [hcoeff]; ring
  linarith

private lemma thinKL_le_neg_log_mul_expectedBlocked
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ γ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    thinKL V ℋ ρ γ ≤ (- Real.log (1 - γ * ρ)) * expectedBlocked V ℋ ρ := by
  induction V using Finset.induction_on generalizing ℋ with
  | empty =>
    have hℋempty : ℋ = ∅ := by
      ext E
      simp only [Finset.notMem_empty, iff_false]
      intro hE
      rcases (hℋ E hE).1 with ⟨x, hx⟩
      exact Finset.notMem_empty x ((hℋ E hE).2 hx)
    subst hℋempty
    have hind : indepSets (∅ : Finset α) ∅ = {∅} := by
      simp [indepSets_empty]
    have hlaw1 : thinLaw (∅ : Finset α) ∅ ρ γ ∅ = 1 := by
      have h := sum_thinLaw (isHypergraphOn_empty (∅ : Finset α)) hρ0 hρ1 hγ0 hγ1
      simpa [hind] using h
    simp [thinKL, hind, hlaw1, bernProb, expectedBlocked_empty]
  | @insert v V' hv ih =>
    let ℋ₀ := ℋ.filter (fun E => v ∉ E)
    have hℋ₀ : IsHypergraphOn V' ℋ₀ := by
      intro E hE
      rcases Finset.mem_filter.1 hE with ⟨hEℋ, hvE⟩
      refine ⟨(hℋ E hEℋ).1, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 ((hℋ E hEℋ).2 hx) with rfl | hxV'
      · exact False.elim (hvE hx)
      · exact hxV'
    have hp0 : 0 < γ * ρ := mul_pos hγ0 hρ0
    have hp1 : γ * ρ < 1 := by nlinarith
    have h1mp : 0 < 1 - γ * ρ := sub_pos.2 hp1
    by_cases hsing : ({v} : Finset α) ∈ ℋ
    · -- Case 1: {v} ∈ ℋ, so v is never in any independent set and is always blocked.
      have hind_eq : indepSets (insert v V') ℋ = indepSets V' ℋ₀ := by
        ext Y
        simp only [mem_indepSets]
        constructor
        · rintro ⟨hYV, hnoE⟩
          have hvY : v ∉ Y := fun hvY =>
            hnoE {v} hsing (Finset.singleton_subset_iff.2 hvY)
          refine ⟨fun x hx => ?_, fun E hE => hnoE E (Finset.mem_filter.1 hE).1⟩
          rcases Finset.mem_insert.1 (hYV hx) with rfl | hxV'
          · exact False.elim (hvY hx)
          · exact hxV'
        · rintro ⟨hYV', hnoE⟩
          refine ⟨hYV'.trans (Finset.subset_insert v V'), fun E hE hEY => ?_⟩
          have hvE : v ∉ E := fun hvE => hv (hYV' (hEY hvE))
          exact hnoE E (Finset.mem_filter.2 ⟨hE, hvE⟩) hEY
      have hZ_eq : hcPartition (insert v V') ℋ ρ = hcPartition V' ℋ₀ ρ := by
        simp [hcPartition, hind_eq]
      have hprob_eq : ∀ Y, hcProb (insert v V') ℋ ρ Y = hcProb V' ℋ₀ ρ Y := by
        intro Y; simp [hcProb, hind_eq, hZ_eq]
      have hlaw_eq : ∀ A, thinLaw (insert v V') ℋ ρ γ A = thinLaw V' ℋ₀ ρ γ A := by
        intro A; simp [thinLaw, hind_eq, hprob_eq]
      have hKL_eq : thinKL (insert v V') ℋ ρ γ =
          thinKL V' ℋ₀ ρ γ + (- Real.log (1 - γ * ρ)) := by
        unfold thinKL
        rw [hind_eq]
        have hsum1 := sum_thinLaw hℋ₀ hρ0 hρ1 hγ0 hγ1
        calc ∑ A ∈ indepSets V' ℋ₀,
              thinLaw (insert v V') ℋ ρ γ A *
                Real.log (thinLaw (insert v V') ℋ ρ γ A / bernProb (insert v V') (γ * ρ) A)
            = ∑ A ∈ indepSets V' ℋ₀,
                (thinLaw V' ℋ₀ ρ γ A * Real.log (thinLaw V' ℋ₀ ρ γ A / bernProb V' (γ * ρ) A) +
                  thinLaw V' ℋ₀ ρ γ A * (- Real.log (1 - γ * ρ))) := by
              refine Finset.sum_congr rfl fun A hA => ?_
              have hAV' : A ⊆ V' := (mem_indepSets.1 hA).1
              have hAV : A ⊆ insert v V' := hAV'.trans (Finset.subset_insert v V')
              have hle : A.card ≤ V'.card := Finset.card_le_card hAV'
              have hbern : bernProb (insert v V') (γ * ρ) A =
                  (1 - γ * ρ) * bernProb V' (γ * ρ) A := by
                simp only [bernProb, if_pos hAV, if_pos hAV',
                  Finset.card_insert_of_notMem hv, Nat.succ_sub hle, pow_succ]
                ring
              rw [hlaw_eq A, hbern]
              by_cases hzero : thinLaw V' ℋ₀ ρ γ A = 0
              · simp [hzero]
              · have hpos : 0 < thinLaw V' ℋ₀ ρ γ A :=
                  lt_of_le_of_ne (thinLaw_nonneg hℋ₀ hρ0 hρ1 hγ0 hγ1 A) (Ne.symm hzero)
                have hbpos : 0 < bernProb V' (γ * ρ) A := bernProb_pos_of_subset hp0 hp1 hAV'
                rw [mul_comm (1 - γ * ρ), div_mul_eq_div_div,
                  Real.log_div (div_pos hpos hbpos).ne' h1mp.ne']
                ring
          _ = (∑ A ∈ indepSets V' ℋ₀,
                thinLaw V' ℋ₀ ρ γ A * Real.log (thinLaw V' ℋ₀ ρ γ A / bernProb V' (γ * ρ) A)) +
              (∑ A ∈ indepSets V' ℋ₀, thinLaw V' ℋ₀ ρ γ A) * (- Real.log (1 - γ * ρ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_mul]
          _ = thinKL V' ℋ₀ ρ γ + (- Real.log (1 - γ * ρ)) := by
              rw [hsum1, one_mul]; rfl
      have hB_eq : expectedBlocked (insert v V') ℋ ρ = 1 + expectedBlocked V' ℋ₀ ρ := by
        unfold expectedBlocked
        rw [hind_eq]
        have hsum1 := sum_hcProb hℋ₀ hρ0 hρ1
        calc ∑ Y ∈ indepSets V' ℋ₀,
              hcProb (insert v V') ℋ ρ Y * (blockedSet (insert v V') ℋ Y).card
            = ∑ Y ∈ indepSets V' ℋ₀,
                (hcProb V' ℋ₀ ρ Y + hcProb V' ℋ₀ ρ Y * (blockedSet V' ℋ₀ Y).card) := by
              refine Finset.sum_congr rfl fun Y hY => ?_
              have hYV' : Y ⊆ V' := (mem_indepSets.1 hY).1
              have hvY : v ∉ Y := fun h => hv (hYV' h)
              have hvNotBlk : v ∉ blockedSet V' ℋ₀ Y := fun h => hv (blockedSet_subset V' ℋ₀ Y h)
              have hblk : blockedSet (insert v V') ℋ Y = insert v (blockedSet V' ℋ₀ Y) := by
                ext u
                simp only [blockedSet, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
                  hind_eq]
                constructor
                · rintro ⟨⟨rfl | huV', huY⟩, hnotInd⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨⟨huV', huY⟩, hnotInd⟩
                · rintro (rfl | ⟨⟨huV', huY⟩, hnotInd⟩)
                  · refine ⟨⟨Or.inl rfl, hvY⟩, fun h => ?_⟩
                    exact hv ((mem_indepSets.1 h).1 (Finset.mem_insert_self u Y))
                  · exact ⟨⟨Or.inr huV', huY⟩, hnotInd⟩
              rw [hprob_eq Y, hblk, Finset.card_insert_of_notMem hvNotBlk, Nat.cast_add, Nat.cast_one]
              ring
          _ = (∑ Y ∈ indepSets V' ℋ₀, hcProb V' ℋ₀ ρ Y) +
              ∑ Y ∈ indepSets V' ℋ₀, hcProb V' ℋ₀ ρ Y * (blockedSet V' ℋ₀ Y).card :=
              Finset.sum_add_distrib
          _ = 1 + expectedBlocked V' ℋ₀ ρ := by rw [hsum1]; rfl
      rw [hKL_eq, hB_eq, mul_add, mul_one]
      linarith [ih hℋ₀]
    · -- Case 2: {v} ∉ ℋ. Split into v ∈ A and v ∉ A.
      let ℋ₁ := ℋ.image (·.erase v)
      have hℋ₁ : IsHypergraphOn V' ℋ₁ := by
        intro F hF
        rcases Finset.mem_image.1 hF with ⟨E, hEℋ, rfl⟩
        refine ⟨?_, fun x hx => ?_⟩
        · by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hEsub : E ⊆ {v} := by
            intro x hx
            by_contra hxv
            have hxne : x ≠ v := by simpa using hxv
            have : x ∈ E.erase v := Finset.mem_erase.2 ⟨hxne, hx⟩
            rw [hempty] at this
            exact Finset.notMem_empty x this
          rcases (hℋ E hEℋ).1 with ⟨x, hx⟩
          have hxv : x = v := Finset.mem_singleton.1 (hEsub hx)
          have hEeq : E = {v} := Finset.Subset.antisymm hEsub
            (Finset.singleton_subset_iff.2 (hxv ▸ hx))
          exact hsing (hEeq ▸ hEℋ)
        · rcases Finset.mem_erase.1 hx with ⟨hxv, hxE⟩
          rcases Finset.mem_insert.1 ((hℋ E hEℋ).2 hxE) with rfl | hxV'
          · exact False.elim (hxv rfl)
          · exact hxV'
      have hind_sub : indepSets V' ℋ₁ ⊆ indepSets V' ℋ₀ := by
        intro Y hY
        rw [mem_indepSets] at hY ⊢
        refine ⟨hY.1, fun E hE => ?_⟩
        rcases Finset.mem_filter.1 hE with ⟨hEℋ, hvE⟩
        have hmem1 : E ∈ ℋ₁ := Finset.mem_image.2 ⟨E, hEℋ, Finset.erase_eq_of_notMem hvE⟩
        exact hY.2 E hmem1
      have hind_no_v : ∀ Y, v ∉ Y → (Y ∈ indepSets (insert v V') ℋ ↔ Y ∈ indepSets V' ℋ₀) := by
        intro Y hvY
        simp only [mem_indepSets]
        constructor
        · rintro ⟨hYV, hnoE⟩
          refine ⟨fun x hx => ?_, fun E hE => hnoE E (Finset.mem_filter.1 hE).1⟩
          rcases Finset.mem_insert.1 (hYV hx) with rfl | hxV'
          · exact False.elim (hvY hx)
          · exact hxV'
        · rintro ⟨hYV', hnoE⟩
          refine ⟨hYV'.trans (Finset.subset_insert v V'), fun E hE hEY => ?_⟩
          have hvE : v ∉ E := fun h => hvY (hEY h)
          exact hnoE E (Finset.mem_filter.2 ⟨hE, hvE⟩) hEY
      have hind_with_v : ∀ Y', v ∉ Y' →
          (insert v Y' ∈ indepSets (insert v V') ℋ ↔ Y' ∈ indepSets V' ℋ₁) := by
        intro Y' hvY'
        simp only [mem_indepSets]
        constructor
        · rintro ⟨hYV, hnoE⟩
          refine ⟨fun x hx => ?_, fun F hF hFY' => ?_⟩
          · rcases Finset.mem_insert.1 (hYV (Finset.mem_insert_of_mem hx)) with rfl | hxV'
            · exact False.elim (hvY' hx)
            · exact hxV'
          · rcases Finset.mem_image.1 hF with ⟨E, hEℋ, rfl⟩
            apply hnoE E hEℋ
            intro x hxE
            by_cases hxv : x = v
            · exact hxv ▸ Finset.mem_insert_self v Y'
            · exact Finset.mem_insert_of_mem (hFY' (Finset.mem_erase.2 ⟨hxv, hxE⟩))
        · rintro ⟨hY'V', hnoF⟩
          refine ⟨Finset.insert_subset_insert v hY'V', fun E hE hEsub => ?_⟩
          apply hnoF (E.erase v) (Finset.mem_image_of_mem _ hE)
          intro x hx
          rcases Finset.mem_erase.1 hx with ⟨hxv, hxE⟩
          rcases Finset.mem_insert.1 (hEsub hxE) with rfl | hxY'
          · exact False.elim (hxv rfl)
          · exact hxY'
      have hind_split :
          indepSets (insert v V') ℋ =
            indepSets V' ℋ₀ ∪ (indepSets V' ℋ₁).image (insert v) := by
        ext Y
        simp only [Finset.mem_union, Finset.mem_image]
        by_cases hvY : v ∈ Y
        · constructor
          · intro hY
            refine Or.inr ⟨Y.erase v, ?_, Finset.insert_erase hvY⟩
            rw [← hind_with_v (Y.erase v) (Finset.notMem_erase v Y), Finset.insert_erase hvY]
            exact hY
          · rintro (h0 | ⟨Y', hY', rfl⟩)
            · exact False.elim (hv ((mem_indepSets.1 h0).1 hvY))
            · have hvY' : v ∉ Y' := fun h => hv ((mem_indepSets.1 hY').1 h)
              exact (hind_with_v Y' hvY').2 hY'
        · constructor
          · intro hY
            exact Or.inl ((hind_no_v Y hvY).1 hY)
          · rintro (h0 | ⟨Y', _, rfl⟩)
            · exact (hind_no_v Y hvY).2 h0
            · exact False.elim (hvY (Finset.mem_insert_self v Y'))
      have hdisj_split : Disjoint (indepSets V' ℋ₀) ((indepSets V' ℋ₁).image (insert v)) := by
        rw [Finset.disjoint_left]
        intro Y h0 h1
        rcases Finset.mem_image.1 h1 with ⟨Y', _, rfl⟩
        exact hv ((mem_indepSets.1 h0).1 (Finset.mem_insert_self v Y'))
      have hinj_ins : Set.InjOn (insert v) (indepSets V' ℋ₁ : Set (Finset α)) := by
        intro Y₁ hY₁ Y₂ hY₂ heq
        have hv1 : v ∉ Y₁ := fun h => hv ((mem_indepSets.1 hY₁).1 h)
        have hv2 : v ∉ Y₂ := fun h => hv ((mem_indepSets.1 hY₂).1 h)
        have := congrArg (·.erase v) heq
        simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
      -- Partition function and marginal q
      have hZ_split : hcPartition (insert v V') ℋ ρ =
          hcPartition V' ℋ₀ ρ + activity ρ * hcPartition V' ℋ₁ ρ := by
        unfold hcPartition
        rw [hind_split, Finset.sum_union hdisj_split, Finset.sum_image hinj_ins, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun Y' hY' => ?_
        have hvY' : v ∉ Y' := fun h => hv ((mem_indepSets.1 hY').1 h)
        rw [Finset.card_insert_of_notMem hvY', pow_succ']
      set Z := hcPartition (insert v V') ℋ ρ
      set Z₀ := hcPartition V' ℋ₀ ρ
      set Z₁ := hcPartition V' ℋ₁ ρ
      have hZ0_pos : 0 < Z₀ := hcPartition_pos hℋ₀ hρ0 hρ1
      have hZ1_pos : 0 < Z₁ := hcPartition_pos hℋ₁ hρ0 hρ1
      have hZ_pos : 0 < Z := hcPartition_pos hℋ hρ0 hρ1
      have hact_pos : 0 < activity ρ := activity_pos hρ0 hρ1
      have hZ1_le_Z0 : Z₁ ≤ Z₀ :=
        Finset.sum_le_sum_of_subset_of_nonneg hind_sub (fun Y _ _ => pow_nonneg hact_pos.le _)
      set q := activity ρ * Z₁ / Z
      have hq0 : 0 < q := div_pos (mul_pos hact_pos hZ1_pos) hZ_pos
      have h1mq_eq : 1 - q = Z₀ / Z := by
        have hZne : Z ≠ 0 := hZ_pos.ne'
        have : q = activity ρ * Z₁ / Z := rfl
        rw [this]
        field_simp [hZne]
        linarith [hZ_split]
      have hq1 : q < 1 := by
        have : 0 < 1 - q := by rw [h1mq_eq]; exact div_pos hZ0_pos hZ_pos
        linarith
      have hq_le_ρ : q ≤ ρ := by
        have hZne : Z ≠ 0 := hZ_pos.ne'
        rw [show q = activity ρ * Z₁ / Z from rfl, div_le_iff₀ hZ_pos, hZ_split]
        have hact_eq : activity ρ = ρ / (1 - ρ) := rfl
        have h1mρ : 0 < 1 - ρ := sub_pos.2 hρ1
        have hstep : activity ρ * Z₁ ≤ ρ * (Z₀ + activity ρ * Z₁) := by
          have : activity ρ * (1 - ρ) = ρ := div_mul_cancel₀ ρ h1mρ.ne'
          nlinarith
        exact hstep
      -- Hard-core probability relations
      have hprob0 : ∀ Y ∈ indepSets V' ℋ₀,
          hcProb (insert v V') ℋ ρ Y = (1 - q) * hcProb V' ℋ₀ ρ Y := by
        intro Y hY
        have hvY : v ∉ Y := fun h => hv ((mem_indepSets.1 hY).1 h)
        have hYfull : Y ∈ indepSets (insert v V') ℋ := (hind_no_v Y hvY).2 hY
        simp only [hcProb, if_pos hYfull, if_pos hY, h1mq_eq]
        change activity ρ ^ Y.card / Z = (Z₀ / Z) * (activity ρ ^ Y.card / Z₀)
        field_simp [hZ_pos.ne', hZ0_pos.ne']
      have hprob1 : ∀ Y' ∈ indepSets V' ℋ₁,
          hcProb (insert v V') ℋ ρ (insert v Y') = q * hcProb V' ℋ₁ ρ Y' := by
        intro Y' hY'
        have hvY' : v ∉ Y' := fun h => hv ((mem_indepSets.1 hY').1 h)
        have hYfull : insert v Y' ∈ indepSets (insert v V') ℋ := (hind_with_v Y' hvY').2 hY'
        simp only [hcProb, if_pos hYfull, if_pos hY', Finset.card_insert_of_notMem hvY', pow_succ']
        change activity ρ * activity ρ ^ Y'.card / Z =
          (activity ρ * Z₁ / Z) * (activity ρ ^ Y'.card / Z₁)
        field_simp [hZ_pos.ne', hZ1_pos.ne']
      -- Thinning law relations
      have hlaw_with_v : ∀ A' ∈ indepSets V' ℋ₁,
          thinLaw (insert v V') ℋ ρ γ (insert v A') = (γ * q) * thinLaw V' ℋ₁ ρ γ A' := by
        intro A' hA'
        have hvA' : v ∉ A' := fun h => hv ((mem_indepSets.1 hA').1 h)
        have hAfull : insert v A' ∈ indepSets (insert v V') ℋ := (hind_with_v A' hvA').2 hA'
        simp only [thinLaw, if_pos hAfull, if_pos hA']
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun Y' _ => insert v Y') ?_ ?_ ?_ ?_
        · intro Y' hY'
          rcases Finset.mem_filter.1 hY' with ⟨hY'1, hA'Y'⟩
          have hvY' : v ∉ Y' := fun h => hv ((mem_indepSets.1 hY'1).1 h)
          exact Finset.mem_filter.2
            ⟨(hind_with_v Y' hvY').2 hY'1, Finset.insert_subset_insert v hA'Y'⟩
        · intro Y₁ hY₁ Y₂ hY₂ heq
          exact hinj_ins (Finset.mem_filter.1 hY₁).1 (Finset.mem_filter.1 hY₂).1 heq
        · intro Y hY
          rcases Finset.mem_filter.1 hY with ⟨hYfull, hAY⟩
          have hvY : v ∈ Y := hAY (Finset.mem_insert_self v A')
          have hY'1 : Y.erase v ∈ indepSets V' ℋ₁ := by
            rw [← hind_with_v (Y.erase v) (Finset.notMem_erase v Y), Finset.insert_erase hvY]
            exact hYfull
          have hA'sub : A' ⊆ Y.erase v := by
            intro x hx
            have hxv : x ≠ v := fun h => hvA' (h ▸ hx)
            exact Finset.mem_erase.2 ⟨hxv, hAY (Finset.mem_insert_of_mem hx)⟩
          exact ⟨Y.erase v, Finset.mem_filter.2 ⟨hY'1, hA'sub⟩, Finset.insert_erase hvY⟩
        · intro Y' hY'
          rcases Finset.mem_filter.1 hY' with ⟨hY'1, _⟩
          have hvY' : v ∉ Y' := fun h => hv ((mem_indepSets.1 hY'1).1 h)
          rw [hprob1 Y' hY'1, Finset.card_insert_of_notMem hvA',
            Finset.card_insert_of_notMem hvY', Nat.succ_sub_succ_eq_sub, pow_succ']
          ring
      have hlaw_no_v : ∀ A ∈ indepSets V' ℋ₀,
          thinLaw (insert v V') ℋ ρ γ A =
            (1 - q) * thinLaw V' ℋ₀ ρ γ A + q * (1 - γ) * thinLaw V' ℋ₁ ρ γ A := by
        intro A hA
        have hvA : v ∉ A := fun h => hv ((mem_indepSets.1 hA).1 h)
        have hAfull : A ∈ indepSets (insert v V') ℋ := (hind_no_v A hvA).2 hA
        simp only [thinLaw, if_pos hAfull, if_pos hA]
        rw [hind_split, Finset.filter_union, Finset.sum_union
          (Finset.disjoint_filter_filter hdisj_split)]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Y hY => ?_
          rw [hprob0 Y (Finset.mem_filter.1 hY).1]
          ring
        · by_cases hA1 : A ∈ indepSets V' ℋ₁
          · simp only [if_pos hA1, Finset.mul_sum]
            symm
            refine Finset.sum_bij (fun Y' _ => insert v Y') ?_ ?_ ?_ ?_
            · intro Y' hY'
              rcases Finset.mem_filter.1 hY' with ⟨hY'1, hAY'⟩
              exact Finset.mem_filter.2
                ⟨Finset.mem_image_of_mem _ hY'1, hAY'.trans (Finset.subset_insert v Y')⟩
            · intro Y₁ hY₁ Y₂ hY₂ heq
              exact hinj_ins (Finset.mem_filter.1 hY₁).1 (Finset.mem_filter.1 hY₂).1 heq
            · intro Y hY
              rcases Finset.mem_filter.1 hY with ⟨hYimg, hAY⟩
              rcases Finset.mem_image.1 hYimg with ⟨Y', hY'1, rfl⟩
              have hAY' : A ⊆ Y' := by
                intro x hx
                rcases Finset.mem_insert.1 (hAY hx) with rfl | hxY'
                · exact False.elim (hvA hx)
                · exact hxY'
              exact ⟨Y', Finset.mem_filter.2 ⟨hY'1, hAY'⟩, rfl⟩
            · intro Y' hY'
              rcases Finset.mem_filter.1 hY' with ⟨hY'1, hAY'⟩
              have hvY' : v ∉ Y' := fun h => hv ((mem_indepSets.1 hY'1).1 h)
              have hle : A.card ≤ Y'.card := Finset.card_le_card hAY'
              rw [hprob1 Y' hY'1, Finset.card_insert_of_notMem hvY', Nat.succ_sub hle, pow_succ]
              ring
          · simp only [if_neg hA1, mul_zero]
            refine Finset.sum_eq_zero fun Y hY => ?_
            rcases Finset.mem_filter.1 hY with ⟨hYimg, hAY⟩
            rcases Finset.mem_image.1 hYimg with ⟨Y', hY'1, rfl⟩
            have hAY' : A ⊆ Y' := by
              intro x hx
              rcases Finset.mem_insert.1 (hAY hx) with rfl | hxY'
              · exact False.elim (hvA hx)
              · exact hxY'
            exact False.elim (hA1 (indepSets_downward hY'1 hAY'))
      -- Expected blocked vertices decomposition
      have hB_eq : expectedBlocked (insert v V') ℋ ρ =
          (1 - q / ρ) + q * expectedBlocked V' ℋ₁ ρ + (1 - q) * expectedBlocked V' ℋ₀ ρ := by
        unfold expectedBlocked
        rw [hind_split, Finset.sum_union hdisj_split, Finset.sum_image hinj_ins]
        have hpart1 :
            ∑ Y' ∈ indepSets V' ℋ₁,
              hcProb (insert v V') ℋ ρ (insert v Y') *
                (blockedSet (insert v V') ℋ (insert v Y')).card =
            q * ∑ Y' ∈ indepSets V' ℋ₁, hcProb V' ℋ₁ ρ Y' * (blockedSet V' ℋ₁ Y').card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Y' hY' => ?_
          have hvY' : v ∉ Y' := fun h => hv ((mem_indepSets.1 hY').1 h)
          have hblk : blockedSet (insert v V') ℋ (insert v Y') = blockedSet V' ℋ₁ Y' := by
            ext u
            simp only [blockedSet, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨⟨rfl | huV', huNot⟩, hnotInd⟩
              · exact False.elim (huNot (Or.inl rfl))
              · have huY' : u ∉ Y' := fun h => huNot (Or.inr h)
                have hvIns : v ∉ insert u Y' := fun h =>
                  (Finset.mem_insert.1 h).elim (fun h => hv (h ▸ huV')) hvY'
                have hins : insert u (insert v Y') = insert v (insert u Y') :=
                  Finset.insert_comm u v Y'
                rw [hins, hind_with_v (insert u Y') hvIns] at hnotInd
                exact ⟨⟨huV', huY'⟩, hnotInd⟩
            · rintro ⟨⟨huV', huY'⟩, hnotInd⟩
              have huv : u ≠ v := fun h => hv (h ▸ huV')
              have hvIns : v ∉ insert u Y' := by simp [hvY', Ne.symm huv]
              have hins : insert u (insert v Y') = insert v (insert u Y') :=
                Finset.insert_comm u v Y'
              refine ⟨⟨Or.inr huV', fun h => h.elim huv huY'⟩, ?_⟩
              rw [hins, hind_with_v (insert u Y') hvIns]
              exact hnotInd
          rw [hprob1 Y' hY', hblk]
          ring
        have hpart0 :
            ∑ Y ∈ indepSets V' ℋ₀,
              hcProb (insert v V') ℋ ρ Y * (blockedSet (insert v V') ℋ Y).card =
            (1 - q / ρ) +
              (1 - q) * ∑ Y ∈ indepSets V' ℋ₀, hcProb V' ℋ₀ ρ Y * (blockedSet V' ℋ₀ Y).card := by
          have hblk0 : ∀ Y ∈ indepSets V' ℋ₀,
              ((blockedSet (insert v V') ℋ Y).card : ℝ) =
                (blockedSet V' ℋ₀ Y).card + if Y ∈ indepSets V' ℋ₁ then 0 else 1 := by
            intro Y hY
            have hYV' : Y ⊆ V' := (mem_indepSets.1 hY).1
            have hvY : v ∉ Y := fun h => hv (hYV' h)
            have hvNotBlk : v ∉ blockedSet V' ℋ₀ Y := fun h => hv (blockedSet_subset V' ℋ₀ Y h)
            by_cases hY1 : Y ∈ indepSets V' ℋ₁
            · simp only [if_pos hY1, add_zero]
              congr 2
              ext u
              simp only [blockedSet, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨⟨rfl | huV', huY⟩, hnotInd⟩
                · exact False.elim (hnotInd ((hind_with_v Y hvY).2 hY1))
                · have hvIns : v ∉ insert u Y := fun h =>
                    (Finset.mem_insert.1 h).elim (fun h => hv (h ▸ huV')) hvY
                  rw [hind_no_v (insert u Y) hvIns] at hnotInd
                  exact ⟨⟨huV', huY⟩, hnotInd⟩
              · rintro ⟨⟨huV', huY⟩, hnotInd⟩
                have hvIns : v ∉ insert u Y := fun h =>
                  (Finset.mem_insert.1 h).elim (fun h => hv (h ▸ huV')) hvY
                refine ⟨⟨Or.inr huV', huY⟩, ?_⟩
                rw [hind_no_v (insert u Y) hvIns]
                exact hnotInd
            · simp only [if_neg hY1]
              have hblk : blockedSet (insert v V') ℋ Y = insert v (blockedSet V' ℋ₀ Y) := by
                ext u
                simp only [blockedSet, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert]
                constructor
                · rintro ⟨⟨rfl | huV', huY⟩, hnotInd⟩
                  · exact Or.inl rfl
                  · have hvIns : v ∉ insert u Y := fun h =>
                      (Finset.mem_insert.1 h).elim (fun h => hv (h ▸ huV')) hvY
                    rw [hind_no_v (insert u Y) hvIns] at hnotInd
                    exact Or.inr ⟨⟨huV', huY⟩, hnotInd⟩
                · rintro (rfl | ⟨⟨huV', huY⟩, hnotInd⟩)
                  · refine ⟨⟨Or.inl rfl, hvY⟩, ?_⟩
                    rw [hind_with_v Y hvY]
                    exact hY1
                  · have hvIns : v ∉ insert u Y := fun h =>
                      (Finset.mem_insert.1 h).elim (fun h => hv (h ▸ huV')) hvY
                    refine ⟨⟨Or.inr huV', huY⟩, ?_⟩
                    rw [hind_no_v (insert u Y) hvIns]
                    exact hnotInd
              rw [hblk, Finset.card_insert_of_notMem hvNotBlk, Nat.cast_add, Nat.cast_one]
          have hind_diff_sum :
              ∑ Y ∈ indepSets V' ℋ₀,
                hcProb (insert v V') ℋ ρ Y * (if Y ∈ indepSets V' ℋ₁ then (0 : ℝ) else 1) =
              1 - q / ρ := by
            have h1 :
                ∑ Y ∈ indepSets V' ℋ₀,
                  hcProb (insert v V') ℋ ρ Y * (if Y ∈ indepSets V' ℋ₁ then (0 : ℝ) else 1) =
                (∑ Y ∈ indepSets V' ℋ₀, hcProb (insert v V') ℋ ρ Y) -
                  ∑ Y ∈ indepSets V' ℋ₁, hcProb (insert v V') ℋ ρ Y := by
              have hsub_sum : ∑ Y ∈ indepSets V' ℋ₁, hcProb (insert v V') ℋ ρ Y =
                  ∑ Y ∈ indepSets V' ℋ₀,
                    if Y ∈ indepSets V' ℋ₁ then hcProb (insert v V') ℋ ρ Y else 0 := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.2 hind_sub]
              rw [hsub_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun Y _ => ?_
              split_ifs <;> ring
            have hsum0 : ∑ Y ∈ indepSets V' ℋ₀, hcProb (insert v V') ℋ ρ Y = Z₀ / Z := by
              calc ∑ Y ∈ indepSets V' ℋ₀, hcProb (insert v V') ℋ ρ Y
                  = ∑ Y ∈ indepSets V' ℋ₀, (1 - q) * hcProb V' ℋ₀ ρ Y :=
                    Finset.sum_congr rfl fun Y hY => hprob0 Y hY
                _ = (1 - q) * ∑ Y ∈ indepSets V' ℋ₀, hcProb V' ℋ₀ ρ Y := by rw [← Finset.mul_sum]
                _ = Z₀ / Z := by rw [sum_hcProb hℋ₀ hρ0 hρ1, mul_one, h1mq_eq]
            have hsum1 : ∑ Y ∈ indepSets V' ℋ₁, hcProb (insert v V') ℋ ρ Y = Z₁ / Z := by
              calc ∑ Y ∈ indepSets V' ℋ₁, hcProb (insert v V') ℋ ρ Y
                  = ∑ Y ∈ indepSets V' ℋ₁, (activity ρ) ^ Y.card / Z := by
                    refine Finset.sum_congr rfl fun Y hY => ?_
                    have hvY : v ∉ Y := fun h => hv ((mem_indepSets.1 hY).1 h)
                    have hYfull : Y ∈ indepSets (insert v V') ℋ :=
                      (hind_no_v Y hvY).2 (hind_sub hY)
                    simp [hcProb, hYfull, Z]
                _ = Z₁ / Z := by rw [← Finset.sum_div]; rfl
            rw [h1, hsum0, hsum1]
            have h1mρ : 1 - ρ ≠ 0 := (sub_pos.2 hρ1).ne'
            have hZne : Z ≠ 0 := hZ_pos.ne'
            have hq_div : q / ρ = Z₁ / ((1 - ρ) * Z) := by
              have hqdef : q = activity ρ * Z₁ / Z := rfl
              rw [hqdef, activity]
              field_simp [hρ0.ne', h1mρ, hZne]
            have hZ_eq' : (1 - ρ) * Z = (1 - ρ) * Z₀ + ρ * Z₁ := by
              have hZsp : Z = Z₀ + (ρ / (1 - ρ)) * Z₁ := hZ_split
              have := congrArg ((1 - ρ) * ·) hZsp
              field_simp [h1mρ] at this
              linarith
            rw [hq_div]
            field_simp [hZne, h1mρ]
            linarith
          calc ∑ Y ∈ indepSets V' ℋ₀,
                hcProb (insert v V') ℋ ρ Y * (blockedSet (insert v V') ℋ Y).card
              = ∑ Y ∈ indepSets V' ℋ₀,
                  (hcProb (insert v V') ℋ ρ Y * (if Y ∈ indepSets V' ℋ₁ then (0 : ℝ) else 1) +
                    (1 - q) * (hcProb V' ℋ₀ ρ Y * (blockedSet V' ℋ₀ Y).card)) := by
                refine Finset.sum_congr rfl fun Y hY => ?_
                rw [hblk0 Y hY]
                have hp0Y := hprob0 Y hY
                calc hcProb (insert v V') ℋ ρ Y *
                      ((blockedSet V' ℋ₀ Y).card + if Y ∈ indepSets V' ℋ₁ then 0 else 1)
                    = hcProb (insert v V') ℋ ρ Y * (if Y ∈ indepSets V' ℋ₁ then 0 else 1) +
                      hcProb (insert v V') ℋ ρ Y * (blockedSet V' ℋ₀ Y).card := by ring
                  _ = hcProb (insert v V') ℋ ρ Y * (if Y ∈ indepSets V' ℋ₁ then 0 else 1) +
                      (1 - q) * (hcProb V' ℋ₀ ρ Y * (blockedSet V' ℋ₀ Y).card) := by
                      rw [hp0Y]; ring
            _ = (1 - q / ρ) +
                (1 - q) * ∑ Y ∈ indepSets V' ℋ₀, hcProb V' ℋ₀ ρ Y * (blockedSet V' ℋ₀ Y).card := by
                rw [Finset.sum_add_distrib, hind_diff_sum, ← Finset.mul_sum]
        rw [hpart0, hpart1]
        ring
      -- KL splitting and convexity bound
      have h1mγq : 0 < 1 - γ * q := by nlinarith
      have hKL_with_v :
          ∑ A' ∈ indepSets V' ℋ₁,
            thinLaw (insert v V') ℋ ρ γ (insert v A') *
              Real.log (thinLaw (insert v V') ℋ ρ γ (insert v A') /
                bernProb (insert v V') (γ * ρ) (insert v A')) =
          (γ * q) * Real.log ((γ * q) / (γ * ρ)) + (γ * q) * thinKL V' ℋ₁ ρ γ := by
        have hsum1 := sum_thinLaw hℋ₁ hρ0 hρ1 hγ0 hγ1
        calc ∑ A' ∈ indepSets V' ℋ₁,
              thinLaw (insert v V') ℋ ρ γ (insert v A') *
                Real.log (thinLaw (insert v V') ℋ ρ γ (insert v A') /
                  bernProb (insert v V') (γ * ρ) (insert v A'))
            = ∑ A' ∈ indepSets V' ℋ₁,
                ((γ * q) * thinLaw V' ℋ₁ ρ γ A' * Real.log ((γ * q) / (γ * ρ)) +
                  (γ * q) * (thinLaw V' ℋ₁ ρ γ A' *
                    Real.log (thinLaw V' ℋ₁ ρ γ A' / bernProb V' (γ * ρ) A'))) := by
              refine Finset.sum_congr rfl fun A' hA' => ?_
              have hA'V' : A' ⊆ V' := (mem_indepSets.1 hA').1
              have hvA' : v ∉ A' := fun h => hv (hA'V' h)
              have hAins : insert v A' ⊆ insert v V' := Finset.insert_subset_insert v hA'V'
              have hbern : bernProb (insert v V') (γ * ρ) (insert v A') =
                  (γ * ρ) * bernProb V' (γ * ρ) A' := by
                simp only [bernProb, if_pos hAins, if_pos hA'V',
                  Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem hvA',
                  Nat.succ_sub_succ_eq_sub, pow_succ']
                ring
              rw [hlaw_with_v A' hA', hbern]
              by_cases hzero : thinLaw V' ℋ₁ ρ γ A' = 0
              · simp [hzero]
              · have hpos : 0 < thinLaw V' ℋ₁ ρ γ A' :=
                  lt_of_le_of_ne (thinLaw_nonneg hℋ₁ hρ0 hρ1 hγ0 hγ1 A') (Ne.symm hzero)
                have hbpos : 0 < bernProb V' (γ * ρ) A' := bernProb_pos_of_subset hp0 hp1 hA'V'
                have hdiv : (γ * q) * thinLaw V' ℋ₁ ρ γ A' / ((γ * ρ) * bernProb V' (γ * ρ) A') =
                    ((γ * q) / (γ * ρ)) * (thinLaw V' ℋ₁ ρ γ A' / bernProb V' (γ * ρ) A') := by
                  ring
                rw [hdiv, Real.log_mul (div_pos (mul_pos hγ0 hq0) hp0).ne'
                  (div_pos hpos hbpos).ne']
                ring
          _ = (γ * q) * Real.log ((γ * q) / (γ * ρ)) *
                (∑ A' ∈ indepSets V' ℋ₁, thinLaw V' ℋ₁ ρ γ A') +
              (γ * q) * thinKL V' ℋ₁ ρ γ := by
              unfold thinKL
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun A' _ => by ring
          _ = (γ * q) * Real.log ((γ * q) / (γ * ρ)) + (γ * q) * thinKL V' ℋ₁ ρ γ := by
              rw [hsum1, mul_one]
      have hKL_no_v :
          ∑ A ∈ indepSets V' ℋ₀,
            thinLaw (insert v V') ℋ ρ γ A *
              Real.log (thinLaw (insert v V') ℋ ρ γ A / bernProb (insert v V') (γ * ρ) A) ≤
          (1 - γ * q) * Real.log ((1 - γ * q) / (1 - γ * ρ)) +
            (1 - q) * thinKL V' ℋ₀ ρ γ + q * (1 - γ) * thinKL V' ℋ₁ ρ γ := by
        set w₀ := (1 - q) / (1 - γ * q)
        set w₁ := q * (1 - γ) / (1 - γ * q)
        have hw0 : 0 ≤ w₀ := div_nonneg (sub_nonneg.2 hq1.le) h1mγq.le
        have hw1 : 0 ≤ w₁ := div_nonneg (mul_nonneg hq0.le (sub_nonneg.2 hγ1.le)) h1mγq.le
        have hwsum : w₀ + w₁ = 1 := by
          have : 1 - γ * q ≠ 0 := h1mγq.ne'
          simp only [w₀, w₁]
          rw [← add_div, div_eq_one_iff_eq this]
          ring
        have hterm_le : ∀ A ∈ indepSets V' ℋ₀,
            thinLaw (insert v V') ℋ ρ γ A *
              Real.log (thinLaw (insert v V') ℋ ρ γ A / bernProb (insert v V') (γ * ρ) A) ≤
            ((1 - q) * thinLaw V' ℋ₀ ρ γ A + q * (1 - γ) * thinLaw V' ℋ₁ ρ γ A) *
              Real.log ((1 - γ * q) / (1 - γ * ρ)) +
            (1 - q) * (thinLaw V' ℋ₀ ρ γ A *
              Real.log (thinLaw V' ℋ₀ ρ γ A / bernProb V' (γ * ρ) A)) +
            q * (1 - γ) * (thinLaw V' ℋ₁ ρ γ A *
              Real.log (thinLaw V' ℋ₁ ρ γ A / bernProb V' (γ * ρ) A)) := by
          intro A hA
          have hAV' : A ⊆ V' := (mem_indepSets.1 hA).1
          have hAV : A ⊆ insert v V' := hAV'.trans (Finset.subset_insert v V')
          have hle : A.card ≤ V'.card := Finset.card_le_card hAV'
          have hbern : bernProb (insert v V') (γ * ρ) A =
              (1 - γ * ρ) * bernProb V' (γ * ρ) A := by
            simp only [bernProb, if_pos hAV, if_pos hAV',
              Finset.card_insert_of_notMem hv, Nat.succ_sub hle, pow_succ]
            ring
          have hbpos : 0 < bernProb V' (γ * ρ) A := bernProb_pos_of_subset hp0 hp1 hAV'
          set m := w₀ * thinLaw V' ℋ₀ ρ γ A + w₁ * thinLaw V' ℋ₁ ρ γ A
          have hcomb : (1 - γ * q) * m =
              (1 - q) * thinLaw V' ℋ₀ ρ γ A + q * (1 - γ) * thinLaw V' ℋ₁ ρ γ A := by
            simp only [m, w₀, w₁]
            field_simp [h1mγq.ne']
          rw [hlaw_no_v A hA, hbern, ← hcomb]
          have hm_nn : 0 ≤ m := add_nonneg
            (mul_nonneg hw0 (thinLaw_nonneg hℋ₀ hρ0 hρ1 hγ0 hγ1 A))
            (mul_nonneg hw1 (thinLaw_nonneg hℋ₁ hρ0 hρ1 hγ0 hγ1 A))
          have hconv := mul_log_convex_div hw0 hw1 hwsum
            (thinLaw_nonneg hℋ₀ hρ0 hρ1 hγ0 hγ1 A)
            (thinLaw_nonneg hℋ₁ hρ0 hρ1 hγ0 hγ1 A) hbpos
          have hconv_scaled : (1 - γ * q) * (m * Real.log (m / bernProb V' (γ * ρ) A)) ≤
              (1 - q) * (thinLaw V' ℋ₀ ρ γ A *
                Real.log (thinLaw V' ℋ₀ ρ γ A / bernProb V' (γ * ρ) A)) +
              q * (1 - γ) * (thinLaw V' ℋ₁ ρ γ A *
                Real.log (thinLaw V' ℋ₁ ρ γ A / bernProb V' (γ * ρ) A)) := by
            have hmul := mul_le_mul_of_nonneg_left hconv h1mγq.le
            have h1 : (1 - γ * q) * w₀ = 1 - q := mul_div_cancel₀ _ h1mγq.ne'
            have h2 : (1 - γ * q) * w₁ = q * (1 - γ) := mul_div_cancel₀ _ h1mγq.ne'
            calc (1 - γ * q) * (m * Real.log (m / bernProb V' (γ * ρ) A))
                ≤ (1 - γ * q) * (w₀ * (thinLaw V' ℋ₀ ρ γ A *
                    Real.log (thinLaw V' ℋ₀ ρ γ A / bernProb V' (γ * ρ) A)) +
                  w₁ * (thinLaw V' ℋ₁ ρ γ A *
                    Real.log (thinLaw V' ℋ₁ ρ γ A / bernProb V' (γ * ρ) A))) := hmul
              _ = ((1 - γ * q) * w₀) * (thinLaw V' ℋ₀ ρ γ A *
                    Real.log (thinLaw V' ℋ₀ ρ γ A / bernProb V' (γ * ρ) A)) +
                  ((1 - γ * q) * w₁) * (thinLaw V' ℋ₁ ρ γ A *
                    Real.log (thinLaw V' ℋ₁ ρ γ A / bernProb V' (γ * ρ) A)) := by ring
              _ = (1 - q) * (thinLaw V' ℋ₀ ρ γ A *
                    Real.log (thinLaw V' ℋ₀ ρ γ A / bernProb V' (γ * ρ) A)) +
                  q * (1 - γ) * (thinLaw V' ℋ₁ ρ γ A *
                    Real.log (thinLaw V' ℋ₁ ρ γ A / bernProb V' (γ * ρ) A)) := by rw [h1, h2]
          by_cases hm0 : m = 0
          · simp only [hm0, mul_zero, zero_mul, zero_div, Real.log_zero, zero_add] at hconv_scaled ⊢
            linarith
          · have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
            have hdiv : (1 - γ * q) * m / ((1 - γ * ρ) * bernProb V' (γ * ρ) A) =
                ((1 - γ * q) / (1 - γ * ρ)) * (m / bernProb V' (γ * ρ) A) := by
              rw [mul_div_mul_comm]
            rw [hdiv, Real.log_mul (div_pos h1mγq h1mp).ne' (div_pos hm_pos hbpos).ne']
            linarith
        have hsum_law1 : ∑ A ∈ indepSets V' ℋ₀, thinLaw V' ℋ₁ ρ γ A = 1 := by
          rw [← Finset.sum_subset hind_sub (fun A _ hA1 => by simp [thinLaw, hA1])]
          exact sum_thinLaw hℋ₁ hρ0 hρ1 hγ0 hγ1
        have hsum_KL1 :
            ∑ A ∈ indepSets V' ℋ₀,
              thinLaw V' ℋ₁ ρ γ A *
                Real.log (thinLaw V' ℋ₁ ρ γ A / bernProb V' (γ * ρ) A) =
            thinKL V' ℋ₁ ρ γ := by
          unfold thinKL
          symm
          exact Finset.sum_subset hind_sub (fun A _ hA1 => by simp [thinLaw, hA1])
        calc ∑ A ∈ indepSets V' ℋ₀,
              thinLaw (insert v V') ℋ ρ γ A *
                Real.log (thinLaw (insert v V') ℋ ρ γ A / bernProb (insert v V') (γ * ρ) A)
            ≤ ∑ A ∈ indepSets V' ℋ₀,
                (((1 - q) * thinLaw V' ℋ₀ ρ γ A + q * (1 - γ) * thinLaw V' ℋ₁ ρ γ A) *
                  Real.log ((1 - γ * q) / (1 - γ * ρ)) +
                (1 - q) * (thinLaw V' ℋ₀ ρ γ A *
                  Real.log (thinLaw V' ℋ₀ ρ γ A / bernProb V' (γ * ρ) A)) +
                q * (1 - γ) * (thinLaw V' ℋ₁ ρ γ A *
                  Real.log (thinLaw V' ℋ₁ ρ γ A / bernProb V' (γ * ρ) A))) :=
              Finset.sum_le_sum hterm_le
          _ = ((1 - q) * (∑ A ∈ indepSets V' ℋ₀, thinLaw V' ℋ₀ ρ γ A) +
                q * (1 - γ) * (∑ A ∈ indepSets V' ℋ₀, thinLaw V' ℋ₁ ρ γ A)) *
                Real.log ((1 - γ * q) / (1 - γ * ρ)) +
              (1 - q) * thinKL V' ℋ₀ ρ γ +
              q * (1 - γ) *
                (∑ A ∈ indepSets V' ℋ₀,
                  thinLaw V' ℋ₁ ρ γ A *
                    Real.log (thinLaw V' ℋ₁ ρ γ A / bernProb V' (γ * ρ) A)) := by
              unfold thinKL
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
                Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                ← Finset.mul_sum, ← Finset.mul_sum]
          _ = (1 - γ * q) * Real.log ((1 - γ * q) / (1 - γ * ρ)) +
              (1 - q) * thinKL V' ℋ₀ ρ γ + q * (1 - γ) * thinKL V' ℋ₁ ρ γ := by
              rw [sum_thinLaw hℋ₀ hρ0 hρ1 hγ0 hγ1, hsum_law1, hsum_KL1]
              ring
      -- Combine both parts, apply 1D KL bound + IH
      have hKL_total : thinKL (insert v V') ℋ ρ γ ≤
          ((γ * q) * Real.log ((γ * q) / (γ * ρ)) +
            (1 - γ * q) * Real.log ((1 - γ * q) / (1 - γ * ρ))) +
          q * thinKL V' ℋ₁ ρ γ + (1 - q) * thinKL V' ℋ₀ ρ γ := by
        conv_lhs => unfold thinKL
        rw [hind_split, Finset.sum_union hdisj_split, Finset.sum_image hinj_ins, hKL_with_v]
        linarith [hKL_no_v]
      have h1D : (γ * q) * Real.log ((γ * q) / (γ * ρ)) +
            (1 - γ * q) * Real.log ((1 - γ * q) / (1 - γ * ρ)) ≤
          (1 - q / ρ) * (- Real.log (1 - γ * ρ)) := by
        have h := binary_kl_le (mul_pos hγ0 hq0) (mul_le_mul_of_nonneg_left hq_le_ρ hγ0.le) hp1
        have hdiv : (γ * q) / (γ * ρ) = q / ρ := mul_div_mul_left q ρ hγ0.ne'
        linarith [h, show (1 - (γ * q) / (γ * ρ)) * (- Real.log (1 - γ * ρ)) =
          (1 - q / ρ) * (- Real.log (1 - γ * ρ)) by rw [hdiv]]
      have hIH0 := ih hℋ₀
      have hIH1 := ih hℋ₁
      rw [hB_eq]
      nlinarith [hKL_total, h1D, hIH0, hIH1, hq0, hq1]

private lemma neg_log_ratio_le {ρ γ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (- Real.log (1 - γ * ρ)) / (- Real.log (1 - thinNextDensity ρ γ)) ≤ γ / (1 - γ) := by
  have hρ'0 : 0 < thinNextDensity ρ γ := thinNextDensity_pos hρ0 hρ1 hγ0 hγ1
  have hρ'1 : thinNextDensity ρ γ < 1 := thinNextDensity_lt_one hρ0 hρ1 hγ0 hγ1
  have h1mγρ : 0 < 1 - γ * ρ := by nlinarith
  have h1mρ' : 0 < 1 - thinNextDensity ρ γ := sub_pos.2 hρ'1
  have hlog_ρ' : thinNextDensity ρ γ ≤ - Real.log (1 - thinNextDensity ρ γ) := by
    have h := Real.log_le_sub_one_of_pos h1mρ'
    linarith
  have hlog_ρ'_pos : 0 < - Real.log (1 - thinNextDensity ρ γ) := lt_of_lt_of_le hρ'0 hlog_ρ'
  have hlog_γρ : - Real.log (1 - γ * ρ) ≤ (γ * ρ) / (1 - γ * ρ) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.2 h1mγρ)
    rw [Real.log_inv] at h
    have heq : (1 - γ * ρ)⁻¹ - 1 = (γ * ρ) / (1 - γ * ρ) := by
      field_simp [h1mγρ.ne']
      ring
    linarith
  rw [div_le_iff₀ hlog_ρ'_pos]
  have hbridge : (γ * ρ) / (1 - γ * ρ) = (γ / (1 - γ)) * thinNextDensity ρ γ := by
    unfold thinNextDensity
    have h1mγ : 1 - γ ≠ 0 := (sub_pos.2 hγ1).ne'
    field_simp [h1mγ, h1mγρ.ne']
  have hγ_div_nn : 0 ≤ γ / (1 - γ) := div_nonneg hγ0.le (sub_pos.2 hγ1).le
  calc - Real.log (1 - γ * ρ)
      ≤ (γ * ρ) / (1 - γ * ρ) := hlog_γρ
    _ = (γ / (1 - γ)) * thinNextDensity ρ γ := hbridge
    _ ≤ (γ / (1 - γ)) * (- Real.log (1 - thinNextDensity ρ γ)) :=
        mul_le_mul_of_nonneg_left hlog_ρ' hγ_div_nn

/-- Lemma 2.4(2) (Universal Thinning-KL Drift):
$\mathbb{E}_{A \sim \nu_\gamma}[\widetilde{D}(\mathcal{H}_A, \rho')] \le \widetilde{D}(\mathcal{H}, \rho) + \frac{\gamma}{1 - \gamma} B_\rho(\mathcal{H})$. -/
theorem thin_kl_drift
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ γ : ℝ}
    (hℋ : IsAntichainOn V ℋ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
      hcSlack (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) ≤
    hcSlack V ℋ ρ + (γ / (1 - γ)) * expectedBlocked V ℋ ρ := by
  have hρ'0 : 0 < thinNextDensity ρ γ := thinNextDensity_pos hρ0 hρ1 hγ0 hγ1
  have hρ'1 : thinNextDensity ρ γ < 1 := thinNextDensity_lt_one hρ0 hρ1 hγ0 hγ1
  have hρ'_le : thinNextDensity ρ γ ≤ ρ := by
    unfold thinNextDensity
    rw [div_le_iff₀ (by nlinarith : (0 : ℝ) < 1 - γ * ρ)]
    nlinarith [mul_pos hγ0 hρ0]
  have hlog_ρ'_pos : 0 < - Real.log (1 - thinNextDensity ρ γ) := by
    have h := Real.log_neg (sub_pos.2 hρ'1) (by linarith)
    linarith
  have hlog_ρ_pos : 0 < - Real.log (1 - ρ) := by
    have h := Real.log_neg (sub_pos.2 hρ1) (by linarith)
    linarith
  have hlog_le : - Real.log (1 - thinNextDensity ρ γ) ≤ - Real.log (1 - ρ) := by
    have := Real.log_le_log (sub_pos.2 hρ1) (by linarith : 1 - ρ ≤ 1 - thinNextDensity ρ γ)
    linarith
  have hM_div_le : negLogIndep V ℋ ρ / (- Real.log (1 - ρ)) ≤
      negLogIndep V ℋ ρ / (- Real.log (1 - thinNextDensity ρ γ)) :=
    div_le_div_of_nonneg_left (negLogIndep_nonneg hℋ.1 hρ0 hρ1) hlog_ρ'_pos hlog_le
  have hB_decomp := expectedBlocked_thin_decomp hℋ hρ0 hρ1 hγ0 hγ1
  have hM_decomp := negLogIndep_eq_thinKL_add hℋ hρ0 hρ1 hγ0 hγ1
  have hKL_bound := thinKL_le_neg_log_mul_expectedBlocked hℋ.1 hρ0 hρ1 hγ0 hγ1
  have hratio := neg_log_ratio_le hρ0 hρ1 hγ0 hγ1
  have hLHS :
      ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
        hcSlack (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) =
      expectedBlocked V ℋ ρ -
        negLogIndep V ℋ ρ / (- Real.log (1 - thinNextDensity ρ γ)) +
        thinKL V ℋ ρ γ / (- Real.log (1 - thinNextDensity ρ γ)) := by
    have h1 :
        ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
          hcSlack (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) =
        (∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
          expectedBlocked (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ)) -
        (∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
          negLogIndep (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ)) /
          (- Real.log (1 - thinNextDensity ρ γ)) := by
      unfold hcSlack
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ => by ring
    have hB_rearr :
        ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
          expectedBlocked (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) =
        expectedBlocked V ℋ ρ -
          ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A * (blockedSet V ℋ A).card := by
      have : expectedBlocked V ℋ ρ =
          (∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A * (blockedSet V ℋ A).card) +
          ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
            expectedBlocked (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) := by
        rw [hB_decomp, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun A _ => by ring
      linarith
    have hM_rearr :
        (∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
          negLogIndep (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ)) /
          (- Real.log (1 - thinNextDensity ρ γ)) =
        negLogIndep V ℋ ρ / (- Real.log (1 - thinNextDensity ρ γ)) -
          thinKL V ℋ ρ γ / (- Real.log (1 - thinNextDensity ρ γ)) -
          ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A * (blockedSet V ℋ A).card := by
      set L := - Real.log (1 - thinNextDensity ρ γ)
      have hne : L ≠ 0 := hlog_ρ'_pos.ne'
      have hM' : negLogIndep V ℋ ρ =
          thinKL V ℋ ρ γ +
            (∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
              negLogIndep (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ)) +
            L * ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A * (blockedSet V ℋ A).card := hM_decomp
      rw [div_eq_iff hne]
      calc ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
              negLogIndep (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ)
          = negLogIndep V ℋ ρ - thinKL V ℋ ρ γ -
              L * ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A * (blockedSet V ℋ A).card := by linarith
        _ = (negLogIndep V ℋ ρ / L - thinKL V ℋ ρ γ / L -
              ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A * (blockedSet V ℋ A).card) * L := by
            field_simp [hne]
    rw [h1, hB_rearr, hM_rearr]
    ring
  have hKL_div_le :
      thinKL V ℋ ρ γ / (- Real.log (1 - thinNextDensity ρ γ)) ≤
        (γ / (1 - γ)) * expectedBlocked V ℋ ρ := by
    calc thinKL V ℋ ρ γ / (- Real.log (1 - thinNextDensity ρ γ))
        ≤ ((- Real.log (1 - γ * ρ)) * expectedBlocked V ℋ ρ) /
            (- Real.log (1 - thinNextDensity ρ γ)) :=
          div_le_div_of_nonneg_right hKL_bound hlog_ρ'_pos.le
      _ = ((- Real.log (1 - γ * ρ)) / (- Real.log (1 - thinNextDensity ρ γ))) *
            expectedBlocked V ℋ ρ := by ring
      _ ≤ (γ / (1 - γ)) * expectedBlocked V ℋ ρ :=
          mul_le_mul_of_nonneg_right hratio (expectedBlocked_nonneg hℋ.1 hρ0 hρ1)
  rw [hLHS]
  unfold hcSlack
  linarith

end GammaThinning

end HypergraphSpanning1DensityUniversality
