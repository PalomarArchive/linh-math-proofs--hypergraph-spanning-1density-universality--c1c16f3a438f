module

public import Thinning

/-!
# CliffSwitching: Non-Minimal Cliff Switching and Uniform Large-Subset $c$-Badness

Formalizes Section 3, Lemmas 3.1 and 3.2:
- Residual top-window families `gRemStar`, `kAStar`, `fTop`, `fTopRout`, `cCliffTop`, `fSurvStar`.
- Lemma 3.1(1) (`routable_switching_bound`): expected $q$-weight of $c$-routable top edges
  of size $k_i - j$.
- Lemma 3.1(2) (`cliff_switching_bound`): expected $q$-weight of non-minimal top-window $c$-cliffs
  of size $k_i - j$.
- Lemma 3.2 (`uniform_c_badness`): every proper subset $J \subsetneq F$ of size $|J| \ge k_{i+1}$
  for $F \in \mathcal{F}_{\mathrm{surv}}^*(A)$ lies in $\mathcal{I}(\mathcal{H}_A)$ and is $c$-bad.
-/

@[expose] public section

namespace HypergraphSpanning1DensityUniversality

open scoped BigOperators

section CliffDefsAndBounds

variable {α : Type*} [DecidableEq α]

/-- $\mathcal{G}_{\mathrm{rem}, A}^* = \operatorname{Min}\{E \setminus A : E \in \mathcal{G}_{\mathrm{rem}}, (E \setminus A) \cap S_{\mathcal{H}}(A) = \emptyset\}$. -/
def gRemStar (V : Finset α) (ℋ 𝒢_rem : Finset (Finset α)) (A : Finset α) :
    Finset (Finset α) :=
  minFamily ((𝒢_rem.image (· \ A)).filter fun G => Disjoint G (blockedSet V ℋ A))

/-- $\mathcal{K}_A^* = \{F \in \mathcal{H}_A : \exists G \in \mathcal{G}_{\mathrm{rem}, A}^*, F \subseteq G\}$. -/
def kAStar (V : Finset α) (ℋ 𝒢_rem : Finset (Finset α)) (A : Finset α) :
    Finset (Finset α) :=
  (thinRemHyp ℋ A).filter fun F => ∃ G ∈ gRemStar V ℋ 𝒢_rem A, F ⊆ G

/-- $\mathcal{F}_{\mathrm{top}}(A) = \{F \in \mathcal{K}_A^* : |F| > k_{i+1}\}$. -/
def fTop (V : Finset α) (ℋ 𝒢_rem : Finset (Finset α)) (k_next : ℕ) (A : Finset α) :
    Finset (Finset α) :=
  (kAStar V ℋ 𝒢_rem A).filter fun F => k_next < F.card

/-- $\mathcal{F}_{\mathrm{top}, c\text{-rout}}(A) = \{F \in \mathcal{F}_{\mathrm{top}}(A) : \exists u \in F, p_{F \setminus \{u\}}^{\mathcal{H}_A, \rho'} \ge (c \rho')^{|F| - 1}\}$. -/
noncomputable def fTopRout (V : Finset α) (ℋ 𝒢_rem : Finset (Finset α))
    (k_next : ℕ) (ρ γ c : ℝ) (A : Finset α) : Finset (Finset α) :=
  open Classical in
  (fTop V ℋ 𝒢_rem k_next A).filter fun F =>
    ∃ u ∈ F, (c * thinNextDensity ρ γ) ^ (F.card - 1) ≤
      hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) (F.erase u)

/-- The non-minimal top-window $c$-cliff family $\mathcal{C}_{\mathrm{cliff}}^{\mathrm{top}}(A)$. -/
noncomputable def cCliffTop (V : Finset α) (ℋ 𝒢_rem : Finset (Finset α))
    (k_next : ℕ) (ρ γ c : ℝ) (A : Finset α) : Finset (Finset α) :=
  open Classical in
  (indepSets (thinRemVerts V ℋ A) (thinRemHyp ℋ A)).filter fun I =>
    k_next < I.card ∧
    (∃ F ∈ fTop V ℋ 𝒢_rem k_next A, I ⊆ F) ∧
    hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) I <
      (c * thinNextDensity ρ γ) ^ I.card ∧
    ∃ v ∈ I, (c * thinNextDensity ρ γ) ^ (I.card - 1) ≤
      hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) (I.erase v)

/-- Surviving top-window hyperedges $\mathcal{F}_{\mathrm{surv}}^*(A)$. -/
noncomputable def fSurvStar (V : Finset α) (ℋ 𝒢_rem : Finset (Finset α))
    (k_next : ℕ) (ρ γ c : ℝ) (A : Finset α) : Finset (Finset α) :=
  open Classical in
  (fTop V ℋ 𝒢_rem k_next A \ fTopRout V ℋ 𝒢_rem k_next ρ γ c A).filter fun F =>
    ∀ I ∈ cCliffTop V ℋ 𝒢_rem k_next ρ γ c A, ¬ I ⊆ F

/-! ## Private Helper Lemmas (Subset-Uniqueness, Conditioning, & Thinning) -/

/-- Any proper subset of a hyperedge in an antichain is an independent set. -/
private lemma ssubset_mem_indepSets_of_antichain
    {V : Finset α} {ℋ : Finset (Finset α)} {F J : Finset α}
    (hℋ : IsAntichainOn V ℋ) (hF : F ∈ ℋ) (hJ : J ⊂ F) :
    J ∈ indepSets V ℋ := by
  rw [mem_indepSets]
  refine ⟨hJ.subset.trans (hℋ.1 F hF).2, fun E hE hEJ => ?_⟩
  have hEF : E = F := hℋ.2 E hE F hF (hEJ.trans hJ.subset)
  subst hEF
  exact hJ.not_subset hEJ

/-- Extract a canonical parent hyperedge `E' ∈ 𝒢_rem` whose residual `E' \ A` lies in
`gRemStar V ℋ 𝒢_rem A` and contains `I`. -/
private lemma exists_parent_of_subset_fTop
    {V : Finset α} {ℋ 𝒢_rem : Finset (Finset α)} {k_next : ℕ} {A I : Finset α}
    (hTop : ∃ F ∈ fTop V ℋ 𝒢_rem k_next A, I ⊆ F) :
    ∃ E' ∈ 𝒢_rem, E' \ A ∈ gRemStar V ℋ 𝒢_rem A ∧ I ⊆ E' \ A := by
  rcases hTop with ⟨F, hF, hIF⟩
  have hFkA : F ∈ kAStar V ℋ 𝒢_rem A := (Finset.mem_filter.1 hF).1
  rcases (Finset.mem_filter.1 hFkA).2 with ⟨G, hG, hFG⟩
  have hGmem : G ∈ (𝒢_rem.image (· \ A)).filter fun G => Disjoint G (blockedSet V ℋ A) :=
    minFamily_subset _ hG
  rcases Finset.mem_image.1 (Finset.mem_filter.1 hGmem).1 with ⟨E', hE', rfl⟩
  exact ⟨E', hE', hG, hIF.trans hFG⟩

/-- Step 1 of Lemma 3.1: half-direction of global `(Z_I, T_diff)` subset-uniqueness. -/
private lemma global_pair_subset_of_eq
    {V : Finset α} {ℋ 𝒢_rem : Finset (Finset α)}
    {A₁ I₁ E₁' A₂ I₂ E₂' : Finset α}
    (hG₁ : E₁' \ A₁ ∈ gRemStar V ℋ 𝒢_rem A₁) (hI₁ : I₁ ⊆ E₁' \ A₁)
    (hE₂ : E₂' ∈ 𝒢_rem)
    (hZ : A₁ ∪ I₁ = A₂ ∪ I₂) (hT : E₁' \ I₁ = E₂' \ I₂) :
    I₁ ⊆ I₂ := by
  have hsub : E₂' \ A₁ ⊆ E₁' \ A₁ := by
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    rcases hx with ⟨hxE₂, hxA₁⟩
    by_cases hxI₂ : x ∈ I₂
    · have hxU : x ∈ A₁ ∪ I₁ := hZ ▸ Finset.mem_union_right A₂ hxI₂
      have hxI₁ : x ∈ I₁ := (Finset.mem_union.1 hxU).resolve_left hxA₁
      exact Finset.mem_sdiff.1 (hI₁ hxI₁)
    · have hxT : x ∈ E₁' \ I₁ := hT ▸ Finset.mem_sdiff.2 ⟨hxE₂, hxI₂⟩
      exact ⟨(Finset.mem_sdiff.1 hxT).1, hxA₁⟩
  have hG₁_filt : E₁' \ A₁ ∈ (𝒢_rem.image (· \ A₁)).filter (fun G => Disjoint G (blockedSet V ℋ A₁)) :=
    minFamily_subset _ hG₁
  have hdisj₁ : Disjoint (E₁' \ A₁) (blockedSet V ℋ A₁) := (Finset.mem_filter.1 hG₁_filt).2
  have hG₂_filt : E₂' \ A₁ ∈ (𝒢_rem.image (· \ A₁)).filter (fun G => Disjoint G (blockedSet V ℋ A₁)) :=
    Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hE₂, hdisj₁.mono_left hsub⟩
  have hEq : E₂' \ A₁ = E₁' \ A₁ := (Finset.mem_filter.1 hG₁).2 (E₂' \ A₁) hG₂_filt hsub
  intro x hxI₁
  have hxE₂ : x ∈ E₂' := (Finset.mem_sdiff.1 (hEq.symm ▸ hI₁ hxI₁)).1
  by_contra hxI₂
  have hxT : x ∈ E₁' \ I₁ := hT ▸ Finset.mem_sdiff.2 ⟨hxE₂, hxI₂⟩
  exact (Finset.mem_sdiff.1 hxT).2 hxI₁

/-- Step 1 of Lemma 3.1: global injectivity of `(A, I) ↦ (A ∪ I, E' \ I)`. -/
private lemma global_pair_injective
    {V : Finset α} {ℋ 𝒢_rem : Finset (Finset α)}
    {A₁ I₁ E₁' A₂ I₂ E₂' : Finset α}
    (hE₁ : E₁' ∈ 𝒢_rem) (hG₁ : E₁' \ A₁ ∈ gRemStar V ℋ 𝒢_rem A₁) (hI₁ : I₁ ⊆ E₁' \ A₁)
    (hE₂ : E₂' ∈ 𝒢_rem) (hG₂ : E₂' \ A₂ ∈ gRemStar V ℋ 𝒢_rem A₂) (hI₂ : I₂ ⊆ E₂' \ A₂)
    (hZ : A₁ ∪ I₁ = A₂ ∪ I₂) (hT : E₁' \ I₁ = E₂' \ I₂) :
    A₁ = A₂ ∧ I₁ = I₂ := by
  have hI : I₁ = I₂ :=
    Finset.Subset.antisymm
      (global_pair_subset_of_eq hG₁ hI₁ hE₂ hZ hT)
      (global_pair_subset_of_eq hG₂ hI₂ hE₁ hZ.symm hT.symm)
  have hdisj₁ : Disjoint A₁ I₁ := Finset.disjoint_left.2 fun x hxA hxI =>
    (Finset.mem_sdiff.1 (hI₁ hxI)).2 hxA
  have hdisj₂ : Disjoint A₂ I₂ := Finset.disjoint_left.2 fun x hxA hxI =>
    (Finset.mem_sdiff.1 (hI₂ hxI)).2 hxA
  have hA : A₁ = A₂ := by
    calc A₁ = (A₁ ∪ I₁) \ I₁ := (Finset.union_sdiff_cancel_right hdisj₁).symm
      _ = (A₂ ∪ I₂) \ I₂ := by rw [hZ, hI]
      _ = A₂ := Finset.union_sdiff_cancel_right hdisj₂
  exact ⟨hA, hI⟩

/-- Thinning-law identity for `A* = A ∪ J` with `J ∈ indepSets V_A ℋ_A`. -/
private lemma thinLaw_union_eq
    {V : Finset α} {ℋ : Finset (Finset α)} {ρ γ : ℝ} {A J : Finset α}
    (hℋ : IsAntichainOn V ℋ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hA : A ∈ indepSets V ℋ) (hJ : J ∈ indepSets (thinRemVerts V ℋ A) (thinRemHyp ℋ A)) :
    thinLaw V ℋ ρ γ (A ∪ J) =
      thinLaw V ℋ ρ γ A * (γ / (1 - γ)) ^ J.card *
        hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) J := by
  have hdisjAJ : Disjoint A J := Finset.disjoint_left.2 fun x hxA hxJ => by
    have hxVA : x ∈ thinRemVerts V ℋ A := (mem_indepSets.1 hJ).1 hxJ
    exact (Finset.mem_sdiff.1 hxVA).2 (Finset.mem_union_left _ hxA)
  have hAJ_indep : A ∪ J ∈ indepSets V ℋ :=
    (indepSets_thin_iff hℋ hA hdisjAJ).2 hJ
  have h1γ : 1 - γ ≠ 0 := (sub_pos.2 hγ1).ne'
  simp only [thinLaw, hAJ_indep, ↓reduceIte, hcMarg]
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun R _ => A ∪ R) ?_ ?_ ?_ ?_
  · intro R hR
    rcases Finset.mem_filter.1 hR with ⟨hR_indep, hJR⟩
    have hdisjAR : Disjoint A R := Finset.disjoint_left.2 fun x hxA hxR => by
      have hxVA : x ∈ thinRemVerts V ℋ A := (mem_indepSets.1 hR_indep).1 hxR
      exact (Finset.mem_sdiff.1 hxVA).2 (Finset.mem_union_left _ hxA)
    exact Finset.mem_filter.2 ⟨(indepSets_thin_iff hℋ hA hdisjAR).2 hR_indep,
      Finset.union_subset_union_right hJR⟩
  · intro R₁ hR₁ R₂ hR₂ heq
    have hdisj₁ : Disjoint A R₁ := Finset.disjoint_left.2 fun x hxA hxR => by
      have hxVA : x ∈ thinRemVerts V ℋ A := (mem_indepSets.1 (Finset.mem_filter.1 hR₁).1).1 hxR
      exact (Finset.mem_sdiff.1 hxVA).2 (Finset.mem_union_left _ hxA)
    have hdisj₂ : Disjoint A R₂ := Finset.disjoint_left.2 fun x hxA hxR => by
      have hxVA : x ∈ thinRemVerts V ℋ A := (mem_indepSets.1 (Finset.mem_filter.1 hR₂).1).1 hxR
      exact (Finset.mem_sdiff.1 hxVA).2 (Finset.mem_union_left _ hxA)
    calc R₁ = (A ∪ R₁) \ A := (Finset.union_sdiff_cancel_left hdisj₁).symm
      _ = (A ∪ R₂) \ A := by rw [heq]
      _ = R₂ := Finset.union_sdiff_cancel_left hdisj₂
  · intro Y hY
    rcases Finset.mem_filter.1 hY with ⟨hY_indep, hAJY⟩
    have hAY : A ⊆ Y := Finset.subset_union_left.trans hAJY
    have hJY : J ⊆ Y := Finset.subset_union_right.trans hAJY
    refine ⟨Y \ A, Finset.mem_filter.2 ⟨?_, ?_⟩, Finset.union_sdiff_of_subset hAY⟩
    · rw [← indepSets_thin_iff hℋ hA Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAY]
      exact hY_indep
    · exact Finset.subset_sdiff.2 ⟨hJY, hdisjAJ.symm⟩
  · intro R hR
    rcases Finset.mem_filter.1 hR with ⟨hR_indep, hJR⟩
    have hdisjAR : Disjoint A R := Finset.disjoint_left.2 fun x hxA hxR => by
      have hxVA : x ∈ thinRemVerts V ℋ A := (mem_indepSets.1 hR_indep).1 hxR
      exact (Finset.mem_sdiff.1 hxVA).2 (Finset.mem_union_left _ hxA)
    have hfact := thin_joint_factorization hℋ hρ0 hρ1 hγ0 hγ1 hA hR_indep
    have hcardAR : (A ∪ R).card = A.card + R.card := Finset.card_union_of_disjoint hdisjAR
    have hcardAJ : (A ∪ J).card = A.card + J.card := Finset.card_union_of_disjoint hdisjAJ
    have hJleR : J.card ≤ R.card := Finset.card_le_card hJR
    have hsub_eq : (A ∪ R).card - (A ∪ J).card = R.card - J.card := by omega
    have hpow_split : (1 - γ) ^ R.card = (1 - γ) ^ J.card * (1 - γ) ^ (R.card - J.card) := by
      rw [← pow_add, Nat.add_sub_of_le hJleR]
    calc thinLaw V ℋ ρ γ A * (γ / (1 - γ)) ^ J.card *
          hcProb (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) R
        = (γ / (1 - γ)) ^ J.card *
          (thinLaw V ℋ ρ γ A * hcProb (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) R) := by
          ring
      _ = (γ / (1 - γ)) ^ J.card * (hcProb V ℋ ρ (A ∪ R) * γ ^ A.card * (1 - γ) ^ R.card) := by
          rw [hfact]
      _ = hcProb V ℋ ρ (A ∪ R) * γ ^ (A ∪ J).card * (1 - γ) ^ ((A ∪ R).card - (A ∪ J).card) := by
          rw [hsub_eq, hcardAJ, hpow_split, pow_add, div_pow]
          field_simp [h1γ]

/-- Conditioned vertex-blocking probability identity for hard-core independent sets containing
`I \ {v}`: `Pr(I \ {v} ⊆ R ∧ v ∈ U(R)) = p_{I \ {v}} - p_I / ρ₀`. -/
private lemma sum_hcProb_blocked_containing
    {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {ρ₀ : ℝ} {I : Finset α} {v : α}
    (h0 : 0 < ρ₀) (h1 : ρ₀ < 1) (hI : I ∈ indepSets V₀ ℋ₀) (hv : v ∈ I) :
    ∑ R ∈ (indepSets V₀ ℋ₀).filter (fun R => I.erase v ⊆ R ∧ v ∈ blockedSet V₀ ℋ₀ R),
      hcProb V₀ ℋ₀ ρ₀ R =
    hcMarg V₀ ℋ₀ ρ₀ (I.erase v) - hcMarg V₀ ℋ₀ ρ₀ I / ρ₀ := by
  let J := I.erase v
  have hvV₀ : v ∈ V₀ := (mem_indepSets.1 hI).1 hv
  have hvJ : v ∉ J := Finset.notMem_erase v I
  have hInsJ : insert v J = I := Finset.insert_erase hv
  let S := (indepSets V₀ ℋ₀).filter (J ⊆ ·)
  let S₁ := S.filter (fun R => v ∈ R)
  let S₂ := S.filter (fun R => v ∉ R ∧ insert v R ∈ indepSets V₀ ℋ₀)
  let S₃ := S.filter (fun R => v ∉ R ∧ insert v R ∉ indepSets V₀ ℋ₀)
  have hS₁_eq : S₁ = (indepSets V₀ ℋ₀).filter (I ⊆ ·) := by
    ext R
    simp only [S₁, S, Finset.mem_filter, and_assoc]
    constructor
    · rintro ⟨hR, hJR, hvR⟩
      exact ⟨hR, hInsJ ▸ Finset.insert_subset hvR hJR⟩
    · rintro ⟨hR, hIR⟩
      exact ⟨hR, (Finset.erase_subset v I).trans hIR, hIR hv⟩
  have hS₃_eq : S₃ = (indepSets V₀ ℋ₀).filter (fun R => J ⊆ R ∧ v ∈ blockedSet V₀ ℋ₀ R) := by
    ext R
    simp only [S₃, S, blockedSet, Finset.mem_filter, Finset.mem_sdiff, and_assoc]
    exact ⟨fun ⟨hR, hJR, hvR, hnot⟩ => ⟨hR, hJR, hvV₀, hvR, hnot⟩,
      fun ⟨hR, hJR, _, hvR, hnot⟩ => ⟨hR, hJR, hvR, hnot⟩⟩
  have hsum_part : ∑ R ∈ S, hcProb V₀ ℋ₀ ρ₀ R =
      (∑ R ∈ S₁, hcProb V₀ ℋ₀ ρ₀ R) + (∑ R ∈ S₂, hcProb V₀ ℋ₀ ρ₀ R) +
      (∑ R ∈ S₃, hcProb V₀ ℋ₀ ρ₀ R) := by
    have hsplit1 : ∑ R ∈ S, hcProb V₀ ℋ₀ ρ₀ R =
        (∑ R ∈ S₁, hcProb V₀ ℋ₀ ρ₀ R) + ∑ R ∈ S.filter (fun R => v ∉ R), hcProb V₀ ℋ₀ ρ₀ R :=
      (Finset.sum_filter_add_sum_filter_not S (fun R => v ∈ R) (hcProb V₀ ℋ₀ ρ₀)).symm
    have hsplit2 : ∑ R ∈ S.filter (fun R => v ∉ R), hcProb V₀ ℋ₀ ρ₀ R =
        (∑ R ∈ S₂, hcProb V₀ ℋ₀ ρ₀ R) + (∑ R ∈ S₃, hcProb V₀ ℋ₀ ρ₀ R) := by
      have h := (Finset.sum_filter_add_sum_filter_not (S.filter (fun R => v ∉ R))
        (fun R => insert v R ∈ indepSets V₀ ℋ₀) (hcProb V₀ ℋ₀ ρ₀)).symm
      simpa only [S₂, S₃, Finset.filter_filter] using h
    linarith [hsplit1, hsplit2]
  have hS₁_val : ∑ R ∈ S₁, hcProb V₀ ℋ₀ ρ₀ R = hcMarg V₀ ℋ₀ ρ₀ I := by
    rw [hS₁_eq]; rfl
  have hS₂_val : activity ρ₀ * ∑ R ∈ S₂, hcProb V₀ ℋ₀ ρ₀ R = hcMarg V₀ ℋ₀ ρ₀ I := by
    rw [Finset.mul_sum, ← hS₁_val]
    refine Finset.sum_bij (fun R _ => insert v R) ?_ ?_ ?_ ?_
    · intro R hR
      rcases Finset.mem_filter.1 hR with ⟨hRS, _, hins⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hins,
        (Finset.mem_filter.1 hRS).2.trans (Finset.subset_insert v R)⟩, Finset.mem_insert_self v R⟩
    · intro R₁ hR₁ R₂ hR₂ heq
      have hv1 : v ∉ R₁ := (Finset.mem_filter.1 hR₁).2.1
      have hv2 : v ∉ R₂ := (Finset.mem_filter.1 hR₂).2.1
      have := congrArg (fun t => t.erase v) heq
      simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
    · intro R' hR'
      rcases Finset.mem_filter.1 hR' with ⟨hR'S, hvR'⟩
      rcases Finset.mem_filter.1 hR'S with ⟨hR'_indep, hJR'⟩
      refine ⟨R'.erase v, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, ?_⟩,
        Finset.notMem_erase v R', ?_⟩, Finset.insert_erase hvR'⟩
      · exact indepSets_downward hR'_indep (Finset.erase_subset v R')
      · exact Finset.subset_erase.2 ⟨hJR', hvJ⟩
      · rwa [Finset.insert_erase hvR']
    · intro R hR
      rcases Finset.mem_filter.1 hR with ⟨hRS, hvR, hins⟩
      have hR_indep : R ∈ indepSets V₀ ℋ₀ := (Finset.mem_filter.1 hRS).1
      simp only [hcProb, hR_indep, hins, ↓reduceIte, Finset.card_insert_of_notMem hvR, pow_succ]
      ring
  have hact_ne : activity ρ₀ ≠ 0 := (activity_pos h0 h1).ne'
  have hρ_ne : ρ₀ ≠ 0 := h0.ne'
  have h1ρ_ne : 1 - ρ₀ ≠ 0 := (sub_pos.2 h1).ne'
  have hS₂_eq : ∑ R ∈ S₂, hcProb V₀ ℋ₀ ρ₀ R = hcMarg V₀ ℋ₀ ρ₀ I * ((1 - ρ₀) / ρ₀) := by
    have hdiv : ∑ R ∈ S₂, hcProb V₀ ℋ₀ ρ₀ R = hcMarg V₀ ℋ₀ ρ₀ I / activity ρ₀ :=
      eq_div_of_mul_eq hact_ne (by rw [mul_comm]; exact hS₂_val)
    rw [hdiv, activity]
    field_simp [hρ_ne, h1ρ_ne]
  have hS_val : ∑ R ∈ S, hcProb V₀ ℋ₀ ρ₀ R = hcMarg V₀ ℋ₀ ρ₀ J := rfl
  rw [← hS₃_eq]
  have hcomb : hcMarg V₀ ℋ₀ ρ₀ I + hcMarg V₀ ℋ₀ ρ₀ I * ((1 - ρ₀) / ρ₀) =
      hcMarg V₀ ℋ₀ ρ₀ I / ρ₀ := by
    field_simp [hρ_ne]
    ring
  linarith [hsum_part, hS_val, hS₁_val, hS₂_eq, hcomb]

/-- General injective-reindexing inequality for sums of nonnegative reals. -/
private lemma sum_le_sum_of_injOn_nonneg {ι κ : Type*} [DecidableEq κ]
    {s : Finset ι} {t : Finset κ} {f : ι → ℝ} {g : κ → ℝ} (φ : ι → κ)
    (hmaps : ∀ i ∈ s, φ i ∈ t) (hinj : Set.InjOn φ s)
    (hle : ∀ i ∈ s, f i ≤ g (φ i)) (hg : ∀ k ∈ t, 0 ≤ g k) :
    ∑ i ∈ s, f i ≤ ∑ k ∈ t, g k := by
  calc ∑ i ∈ s, f i
      ≤ ∑ i ∈ s, g (φ i) := Finset.sum_le_sum hle
    _ = ∑ k ∈ s.image φ, g k := (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ t, g k :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => by rcases Finset.mem_image.1 hk with ⟨i, hi, rfl⟩; exact hmaps i hi)
          (fun k hk _ => hg k hk)

/-- Lemma 3.1(1) ($c$-Routable Switching Bound). -/
theorem routable_switching_bound
    {V : Finset α} {ℋ 𝒢_rem : Finset (Finset α)} {k_cur k_next j : ℕ}
    {ρ γ c q : ℝ}
    (hℋ : IsAntichainOn V ℋ) (h𝒢sub : 𝒢_rem ⊆ ℋ)
    (hrank : ∀ E ∈ 𝒢_rem, E.card ≤ k_cur)
    (hk1 : 1 ≤ k_next) (hklt : k_next < k_cur) (hj : j ≤ k_cur - k_next - 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc0 : 0 < c) (hc1 : c < 1) (hq : 0 < q) :
    ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
      coverWeight q ((fTopRout V ℋ 𝒢_rem k_next ρ γ c A).filter fun F => F.card = k_cur - j) ≤
    (binomLe V.card j : ℝ) *
      ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (k_cur - j - 1) * q *
      (∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A * (blockedSet V ℋ A).card) := by
  classical
  have _ := hc1
  set m := k_cur - j
  set ρ' := thinNextDensity ρ γ
  set C := ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (m - 1) * q
  have hm1 : 1 ≤ m := by omega
  have h1γρ : 0 < 1 - γ * ρ := by nlinarith
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have hC0 : 0 ≤ C := by
    positivity
  let dom : Finset (Σ _ : Finset α, Finset α) :=
    (indepSets V ℋ).sigma fun A => (fTopRout V ℋ 𝒢_rem k_next ρ γ c A).filter fun F => F.card = m
  let codom : Finset ((Σ _ : Finset α, α) × Finset α) :=
    ((indepSets V ℋ).sigma (blockedSet V ℋ)) ×ˢ (V.powerset.filter fun T => T.card ≤ j)
  -- For each `p = ⟨A, F⟩ ∈ dom`, pick canonical `u ∈ F` and parent `E' ∈ 𝒢_rem`.
  have hpick : ∀ p ∈ dom,
      ∃ (u : α) (E' : Finset α),
        u ∈ p.2 ∧
        (c * ρ') ^ (m - 1) ≤ hcMarg (thinRemVerts V ℋ p.1) (thinRemHyp ℋ p.1) ρ' (p.2.erase u) ∧
        E' ∈ 𝒢_rem ∧ E' \ p.1 ∈ gRemStar V ℋ 𝒢_rem p.1 ∧ p.2 ⊆ E' \ p.1 := by
    intro p hp
    rcases Finset.mem_sigma.1 hp with ⟨_, hFfilt⟩
    rcases Finset.mem_filter.1 hFfilt with ⟨hFrout, hFcard⟩
    rcases Finset.mem_filter.1 hFrout with ⟨hFtop, ⟨u, huF, hu_ge⟩⟩
    rcases exists_parent_of_subset_fTop ⟨p.2, hFtop, Finset.Subset.refl p.2⟩ with ⟨E', hE', hG, hsub⟩
    exact ⟨u, E', huF, hFcard ▸ hu_ge, hE', hG, hsub⟩
  have hLHS : ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
      coverWeight q ((fTopRout V ℋ 𝒢_rem k_next ρ γ c A).filter fun F => F.card = m) =
      ∑ p ∈ dom, thinLaw V ℋ ρ γ p.1 * q ^ m := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun A _ => ?_
    unfold coverWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun F hF => ?_
    rw [(Finset.mem_filter.1 hF).2]
  by_cases hdom : dom.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hdom] at hLHS
    rw [hLHS, Finset.sum_empty]
    have hsum_nonneg : 0 ≤ ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A * (blockedSet V ℋ A).card :=
      Finset.sum_nonneg fun A _ => mul_nonneg (thinLaw_nonneg hℋ.1 hρ0 hρ1 hγ0 hγ1 A) (Nat.cast_nonneg _)
    have hRHS_nonneg : 0 ≤ (binomLe V.card j : ℝ) * C *
        (∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A * (blockedSet V ℋ A).card) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC0) hsum_nonneg
    simpa only [C, mul_assoc] using hRHS_nonneg
  have : Nonempty α := ⟨(hpick hdom.choose hdom.choose_spec).choose⟩
  let uOf (p : Σ _ : Finset α, Finset α) : α :=
    if h : p ∈ dom then (hpick p h).choose else Classical.arbitrary α
  let EOf (p : Σ _ : Finset α, Finset α) : Finset α :=
    if h : p ∈ dom then (hpick p h).choose_spec.choose else ∅
  let φ (p : Σ _ : Finset α, Finset α) : (Σ _ : Finset α, α) × Finset α :=
    (⟨p.1 ∪ p.2.erase (uOf p), uOf p⟩, EOf p \ p.2)
  have hφ_mem : ∀ p ∈ dom, φ p ∈ codom := by
    intro p hp
    have hspec := (hpick p hp).choose_spec.choose_spec
    have hu_eq : uOf p = (hpick p hp).choose := by simp only [uOf, hp, ↓reduceDIte]
    have hE_eq : EOf p = (hpick p hp).choose_spec.choose := by simp only [EOf, hp, ↓reduceDIte]
    rcases hspec with ⟨huF, _, hE', _, hFsub⟩
    rw [← hu_eq] at huF
    rw [← hE_eq] at hE' hFsub
    rcases Finset.mem_sigma.1 hp with ⟨hA, hFfilt⟩
    rcases Finset.mem_filter.1 hFfilt with ⟨hFrout, hFcard⟩
    have hFtop : p.2 ∈ fTop V ℋ 𝒢_rem k_next p.1 := (Finset.mem_filter.1 hFrout).1
    have hFhyp : p.2 ∈ thinRemHyp ℋ p.1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hFtop).1).1
    have hℋA : IsAntichainOn (thinRemVerts V ℋ p.1) (thinRemHyp ℋ p.1) :=
      thinRemHyp_isAntichainOn hℋ hA
    have hJsub : p.2.erase (uOf p) ⊂ p.2 := Finset.erase_ssubset huF
    have hJindep : p.2.erase (uOf p) ∈ indepSets (thinRemVerts V ℋ p.1) (thinRemHyp ℋ p.1) :=
      ssubset_mem_indepSets_of_antichain hℋA hFhyp hJsub
    have hFVA : p.2 ⊆ thinRemVerts V ℋ p.1 := (hℋA.1 p.2 hFhyp).2
    have hdisjAF : Disjoint p.1 p.2 := Finset.disjoint_left.2 fun x hxA hxF =>
      (Finset.mem_sdiff.1 (hFVA hxF)).2 (Finset.mem_union_left _ hxA)
    have hdisjAJ : Disjoint p.1 (p.2.erase (uOf p)) := hdisjAF.mono_right (Finset.erase_subset _ _)
    have hAstar : p.1 ∪ p.2.erase (uOf p) ∈ indepSets V ℋ :=
      (indepSets_thin_iff hℋ hA hdisjAJ).2 hJindep
    have huBlk : uOf p ∈ blockedSet V ℋ (p.1 ∪ p.2.erase (uOf p)) := by
      simp only [blockedSet, Finset.mem_filter, Finset.mem_sdiff]
      have huVA : uOf p ∈ thinRemVerts V ℋ p.1 := hFVA huF
      have huV : uOf p ∈ V := (Finset.mem_sdiff.1 huVA).1
      have huNotA : uOf p ∉ p.1 := fun h => (Finset.mem_sdiff.1 huVA).2 (Finset.mem_union_left _ h)
      refine ⟨⟨huV, ?_⟩, ?_⟩
      · simp [huNotA]
      · have hins : insert (uOf p) (p.1 ∪ p.2.erase (uOf p)) = p.1 ∪ p.2 := by
          rw [← Finset.union_insert, Finset.insert_erase huF]
        rw [hins, indepSets_thin_iff hℋ hA hdisjAF, mem_indepSets]
        intro hcontr
        exact hcontr.2 p.2 hFhyp (Finset.Subset.refl p.2)
    have hTmem : EOf p \ p.2 ∈ V.powerset.filter fun T => T.card ≤ j := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      have hFsubE : p.2 ⊆ EOf p := hFsub.trans Finset.sdiff_subset
      have hEV : EOf p ⊆ V := (hℋ.1 (EOf p) (h𝒢sub hE')).2
      have hEcard : (EOf p).card ≤ k_cur := hrank (EOf p) hE'
      have hTcard : (EOf p \ p.2).card = (EOf p).card - p.2.card := Finset.card_sdiff_of_subset hFsubE
      exact ⟨Finset.sdiff_subset.trans hEV, by omega⟩
    exact Finset.mem_product.2 ⟨Finset.mem_sigma.2 ⟨hAstar, huBlk⟩, hTmem⟩
  have hφ_inj : Set.InjOn φ dom := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' : p₁ ∈ dom := Finset.mem_coe.1 hp₁
    have hp₂' : p₂ ∈ dom := Finset.mem_coe.1 hp₂
    have hspec₁ := (hpick p₁ hp₁').choose_spec.choose_spec
    have hspec₂ := (hpick p₂ hp₂').choose_spec.choose_spec
    have hu₁ : uOf p₁ = (hpick p₁ hp₁').choose := by simp only [uOf, hp₁', ↓reduceDIte]
    have hE₁ : EOf p₁ = (hpick p₁ hp₁').choose_spec.choose := by simp only [EOf, hp₁', ↓reduceDIte]
    have hu₂ : uOf p₂ = (hpick p₂ hp₂').choose := by simp only [uOf, hp₂', ↓reduceDIte]
    have hE₂ : EOf p₂ = (hpick p₂ hp₂').choose_spec.choose := by simp only [EOf, hp₂', ↓reduceDIte]
    rcases hspec₁ with ⟨huF₁, _, hE₁', hG₁, hsub₁⟩
    rcases hspec₂ with ⟨huF₂, _, hE₂', hG₂, hsub₂⟩
    rw [← hu₁] at huF₁; rw [← hE₁] at hE₁' hG₁ hsub₁
    rw [← hu₂] at huF₂; rw [← hE₂] at hE₂' hG₂ hsub₂
    have h1 : (⟨p₁.1 ∪ p₁.2.erase (uOf p₁), uOf p₁⟩ : Σ _ : Finset α, α) =
        ⟨p₂.1 ∪ p₂.2.erase (uOf p₂), uOf p₂⟩ := congrArg Prod.fst heq
    have hT : EOf p₁ \ p₁.2 = EOf p₂ \ p₂.2 := congrArg Prod.snd heq
    have hAstar_eq : p₁.1 ∪ p₁.2.erase (uOf p₁) = p₂.1 ∪ p₂.2.erase (uOf p₂) :=
      congrArg Sigma.fst h1
    have hu_eq : uOf p₁ = uOf p₂ := by
      have := congrArg Sigma.snd h1
      simpa using this
    have hZ : p₁.1 ∪ p₁.2 = p₂.1 ∪ p₂.2 := by
      calc p₁.1 ∪ p₁.2 = insert (uOf p₁) (p₁.1 ∪ p₁.2.erase (uOf p₁)) := by
            rw [← Finset.union_insert, Finset.insert_erase huF₁]
        _ = insert (uOf p₂) (p₂.1 ∪ p₂.2.erase (uOf p₂)) := by rw [hAstar_eq, hu_eq]
        _ = p₂.1 ∪ p₂.2 := by rw [← Finset.union_insert, Finset.insert_erase huF₂]
    rcases global_pair_injective hE₁' hG₁ hsub₁ hE₂' hG₂ hsub₂ hZ hT with ⟨hAeq, hFeq⟩
    cases p₁; cases p₂; simp only at hAeq hFeq; subst hAeq; subst hFeq; rfl
  have hpt : ∀ p ∈ dom, thinLaw V ℋ ρ γ p.1 * q ^ m ≤ C * thinLaw V ℋ ρ γ (φ p).1.1 := by
    intro p hp
    have hspec := (hpick p hp).choose_spec.choose_spec
    have hu_eq : uOf p = (hpick p hp).choose := by simp only [uOf, hp, ↓reduceDIte]
    rcases hspec with ⟨huF, hu_ge, _, _, _⟩
    rw [← hu_eq] at huF hu_ge
    rcases Finset.mem_sigma.1 hp with ⟨hA, hFfilt⟩
    rcases Finset.mem_filter.1 hFfilt with ⟨hFrout, hFcard⟩
    have hFtop : p.2 ∈ fTop V ℋ 𝒢_rem k_next p.1 := (Finset.mem_filter.1 hFrout).1
    have hFhyp : p.2 ∈ thinRemHyp ℋ p.1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hFtop).1).1
    have hℋA := thinRemHyp_isAntichainOn hℋ hA
    have hJindep := ssubset_mem_indepSets_of_antichain hℋA hFhyp (Finset.erase_ssubset huF)
    have hlaw := thinLaw_union_eq hℋ hρ0 hρ1 hγ0 hγ1 hA hJindep
    have hJcard : (p.2.erase (uOf p)).card = m - 1 := by
      rw [Finset.card_erase_of_mem huF, hFcard]
    rw [hJcard] at hlaw
    have hlaw_nonneg : 0 ≤ thinLaw V ℋ ρ γ p.1 := thinLaw_nonneg hℋ.1 hρ0 hρ1 hγ0 hγ1 p.1
    have hstep : thinLaw V ℋ ρ γ p.1 * (γ / (1 - γ)) ^ (m - 1) * (c * ρ') ^ (m - 1) ≤
        thinLaw V ℋ ρ γ (p.1 ∪ p.2.erase (uOf p)) := by
      rw [hlaw]
      exact mul_le_mul_of_nonneg_left hu_ge (mul_nonneg hlaw_nonneg (by positivity))
    have halg : C * ((γ / (1 - γ)) ^ (m - 1) * (c * ρ') ^ (m - 1)) = q ^ m := by
      have hbase : ((1 - γ * ρ) / (c * γ * (ρ / q))) * (γ / (1 - γ)) * (c * ρ') = q := by
        simp only [ρ', thinNextDensity]
        field_simp [h1γρ.ne', h1γ.ne', hc0.ne', hγ0.ne', hρ0.ne', hq.ne']
      calc C * ((γ / (1 - γ)) ^ (m - 1) * (c * ρ') ^ (m - 1))
          = (((1 - γ * ρ) / (c * γ * (ρ / q))) * (γ / (1 - γ)) * (c * ρ')) ^ (m - 1) * q := by
            simp only [C, mul_pow]; ring
        _ = q ^ (m - 1) * q := by rw [hbase]
        _ = q ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm1]
    calc thinLaw V ℋ ρ γ p.1 * q ^ m
        = C * (thinLaw V ℋ ρ γ p.1 * (γ / (1 - γ)) ^ (m - 1) * (c * ρ') ^ (m - 1)) := by
          rw [← halg]; ring
      _ ≤ C * thinLaw V ℋ ρ γ (φ p).1.1 := mul_le_mul_of_nonneg_left hstep hC0
  have hRHS : ∑ x ∈ codom, C * thinLaw V ℋ ρ γ x.1.1 =
      (binomLe V.card j : ℝ) * C *
        (∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A * (blockedSet V ℋ A).card) := by
    rw [Finset.sum_product, Finset.sum_sigma]
    have hinner : ∀ A ∈ indepSets V ℋ,
        ∑ u ∈ blockedSet V ℋ A, ∑ _T ∈ V.powerset.filter (fun T => T.card ≤ j),
          C * thinLaw V ℋ ρ γ A =
        (binomLe V.card j : ℝ) * C * (thinLaw V ℋ ρ γ A * (blockedSet V ℋ A).card) := by
      intro A _
      simp only [Finset.sum_const, nsmul_eq_mul, card_powerset_filter_le]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hmain : ∑ p ∈ dom, thinLaw V ℋ ρ γ p.1 * q ^ m ≤
      ∑ x ∈ codom, C * thinLaw V ℋ ρ γ x.1.1 :=
    sum_le_sum_of_injOn_nonneg φ hφ_mem hφ_inj hpt fun x _ =>
      mul_nonneg hC0 (thinLaw_nonneg hℋ.1 hρ0 hρ1 hγ0 hγ1 x.1.1)
  rw [hLHS]
  rw [hRHS] at hmain
  linarith [show (binomLe V.card j : ℝ) * ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (m - 1) * q *
      (∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A * (blockedSet V ℋ A).card) =
      (binomLe V.card j : ℝ) * C *
      (∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A * (blockedSet V ℋ A).card) by simp only [C]; ring]

/-- Joint thinning weight of independent sets `Y* ⊇ A*` blocking vertex `v`. -/
private noncomputable def cliffWeight (V : Finset α) (ℋ : Finset (Finset α))
    (ρ γ : ℝ) (Astar : Finset α) (v : α) : ℝ :=
  ∑ Ystar ∈ (indepSets V ℋ).filter (fun Ystar => Astar ⊆ Ystar ∧ v ∈ blockedSet V ℋ Ystar),
    hcProb V ℋ ρ Ystar * γ ^ Astar.card * (1 - γ) ^ (Ystar.card - Astar.card)

private lemma cliffWeight_nonneg {V : Finset α} {ℋ : Finset (Finset α)} {ρ γ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (Astar : Finset α) (v : α) :
    0 ≤ cliffWeight V ℋ ρ γ Astar v :=
  Finset.sum_nonneg fun Ystar _ =>
    mul_nonneg (mul_nonneg (hcProb_nonneg hℋ hρ0 hρ1 Ystar) (pow_nonneg hγ0.le _))
      (pow_nonneg (sub_pos.2 hγ1).le _)

/-- Summing `cliffWeight V ℋ ρ γ Astar v` over all `A* ∈ indepSets V ℋ` and `v ∈ V` recovers
`expectedBlocked V ℋ ρ`. -/
private lemma sum_cliffWeight_eq_expectedBlocked (V : Finset α) (ℋ : Finset (Finset α)) (ρ γ : ℝ) :
    ∑ Astar ∈ indepSets V ℋ, ∑ v ∈ V, cliffWeight V ℋ ρ γ Astar v = expectedBlocked V ℋ ρ := by
  simp only [cliffWeight]
  have h1 : ∀ Astar ∈ indepSets V ℋ, ∀ v ∈ V,
      (∑ Ystar ∈ (indepSets V ℋ).filter (fun Ystar => Astar ⊆ Ystar ∧ v ∈ blockedSet V ℋ Ystar),
        hcProb V ℋ ρ Ystar * γ ^ Astar.card * (1 - γ) ^ (Ystar.card - Astar.card)) =
      ∑ Ystar ∈ indepSets V ℋ,
        if Astar ⊆ Ystar ∧ v ∈ blockedSet V ℋ Ystar then
          hcProb V ℋ ρ Ystar * γ ^ Astar.card * (1 - γ) ^ (Ystar.card - Astar.card)
        else 0 := fun _ _ _ _ => Finset.sum_filter _ _
  calc ∑ Astar ∈ indepSets V ℋ, ∑ v ∈ V,
        ∑ Ystar ∈ (indepSets V ℋ).filter (fun Ystar => Astar ⊆ Ystar ∧ v ∈ blockedSet V ℋ Ystar),
          hcProb V ℋ ρ Ystar * γ ^ Astar.card * (1 - γ) ^ (Ystar.card - Astar.card)
      = ∑ Astar ∈ indepSets V ℋ, ∑ v ∈ V, ∑ Ystar ∈ indepSets V ℋ,
          if Astar ⊆ Ystar ∧ v ∈ blockedSet V ℋ Ystar then
            hcProb V ℋ ρ Ystar * γ ^ Astar.card * (1 - γ) ^ (Ystar.card - Astar.card)
          else 0 :=
        Finset.sum_congr rfl fun Astar hA => Finset.sum_congr rfl fun v hv => h1 Astar hA v hv
    _ = ∑ Astar ∈ indepSets V ℋ, ∑ Ystar ∈ indepSets V ℋ, ∑ v ∈ V,
          if Astar ⊆ Ystar ∧ v ∈ blockedSet V ℋ Ystar then
            hcProb V ℋ ρ Ystar * γ ^ Astar.card * (1 - γ) ^ (Ystar.card - Astar.card)
          else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ Ystar ∈ indepSets V ℋ, ∑ Astar ∈ indepSets V ℋ, ∑ v ∈ V,
          if Astar ⊆ Ystar ∧ v ∈ blockedSet V ℋ Ystar then
            hcProb V ℋ ρ Ystar * γ ^ Astar.card * (1 - γ) ^ (Ystar.card - Astar.card)
          else 0 := Finset.sum_comm
    _ = ∑ Ystar ∈ indepSets V ℋ, hcProb V ℋ ρ Ystar * (blockedSet V ℋ Ystar).card := by
        refine Finset.sum_congr rfl fun Ystar hYstar => ?_
        have hinner_v : ∀ Astar ∈ indepSets V ℋ,
            (∑ v ∈ V, if Astar ⊆ Ystar ∧ v ∈ blockedSet V ℋ Ystar then
              hcProb V ℋ ρ Ystar * γ ^ Astar.card * (1 - γ) ^ (Ystar.card - Astar.card)
            else 0) =
            if Astar ⊆ Ystar then
              (hcProb V ℋ ρ Ystar * (blockedSet V ℋ Ystar).card) * bernProb Ystar γ Astar
            else 0 := by
          intro Astar _
          by_cases hsub : Astar ⊆ Ystar
          · simp only [hsub, true_and, ↓reduceIte, bernProb, ← Finset.sum_filter]
            have hfilt : V.filter (· ∈ blockedSet V ℋ Ystar) = blockedSet V ℋ Ystar := by
              ext v
              simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun hv => blockedSet_subset V ℋ Ystar hv
            rw [hfilt, Finset.sum_const, nsmul_eq_mul]
            ring
          · simp [hsub]
        rw [Finset.sum_congr rfl hinner_v, ← Finset.sum_filter]
        have hfiltA : (indepSets V ℋ).filter (· ⊆ Ystar) = Ystar.powerset := by
          ext Astar
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨fun h => h.2, fun h => ⟨indepSets_downward hYstar h, h⟩⟩
        rw [hfiltA, ← Finset.mul_sum, sum_bernProb Ystar γ, mul_one]
    _ = expectedBlocked V ℋ ρ := rfl

/-- Pointwise switching inequality for a single non-minimal top-window $c$-cliff `(A, I)` with
chosen witness `v ∈ I`. -/
private lemma cliff_pointwise_bound
    {V : Finset α} {ℋ : Finset (Finset α)} {m : ℕ} {ρ γ c q : ℝ}
    {A I : Finset α} {v : α}
    (hℋ : IsAntichainOn V ℋ) (hm1 : 1 ≤ m)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc0 : 0 < c) (hc1 : c < 1) (hq : 0 < q)
    (hA : A ∈ indepSets V ℋ)
    (hIindep : I ∈ indepSets (thinRemVerts V ℋ A) (thinRemHyp ℋ A))
    (hIcard : I.card = m) (hvI : v ∈ I)
    (hIbad : hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) I <
      (c * thinNextDensity ρ γ) ^ m)
    (hv_ge : (c * thinNextDensity ρ γ) ^ (m - 1) ≤
      hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) (I.erase v)) :
    thinLaw V ℋ ρ γ A * q ^ m ≤
      ((1 / (1 - c)) * ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (m - 1) * q) *
        cliffWeight V ℋ ρ γ (A ∪ I.erase v) v := by
  set ρ' := thinNextDensity ρ γ
  set K := (1 / (1 - c)) * ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (m - 1) * q
  set J := I.erase v
  set Astar := A ∪ J
  have h1γρ : 0 < 1 - γ * ρ := by nlinarith
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have h1c : 0 < 1 - c := sub_pos.2 hc1
  have hρ'0 : 0 < ρ' := thinNextDensity_pos hρ0 hρ1 hγ0 hγ1
  have hρ'1 : ρ' < 1 := thinNextDensity_lt_one hρ0 hρ1 hγ0 hγ1
  have hK0 : 0 ≤ K := by positivity
  have hJcard : J.card = m - 1 := by rw [Finset.card_erase_of_mem hvI, hIcard]
  have hIVA : I ⊆ thinRemVerts V ℋ A := (mem_indepSets.1 hIindep).1
  have hdisjAJ : Disjoint A J := Finset.disjoint_left.2 fun x hxA hxJ =>
    (Finset.mem_sdiff.1 (hIVA (Finset.erase_subset _ _ hxJ))).2 (Finset.mem_union_left _ hxA)
  -- Step A: lower bound the conditioned blocking probability in `ℋ_A`.
  have hblk_id := sum_hcProb_blocked_containing hρ'0 hρ'1 hIindep hvI
  have hdiv_lt : hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) ρ' I / ρ' <
      c * (c * ρ') ^ (m - 1) := by
    have hpow : (c * ρ') ^ m / ρ' = c * (c * ρ') ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      conv_lhs => rw [hm_eq, pow_succ]
      field_simp [hρ'0.ne']
    rw [← hpow]
    exact div_lt_div_of_pos_right hIbad hρ'0
  have hblk_ge : (1 - c) * (c * ρ') ^ (m - 1) ≤
      ∑ R ∈ (indepSets (thinRemVerts V ℋ A) (thinRemHyp ℋ A)).filter
          (fun R => J ⊆ R ∧ v ∈ blockedSet (thinRemVerts V ℋ A) (thinRemHyp ℋ A) R),
        hcProb (thinRemVerts V ℋ A) (thinRemHyp ℋ A) ρ' R := by
    rw [hblk_id]
    linarith
  -- Step B: rewrite the sum via `thin_joint_factorization` and map `R ↦ A ∪ R` into `cliffWeight`.
  let Rset := (indepSets (thinRemVerts V ℋ A) (thinRemHyp ℋ A)).filter
    (fun R => J ⊆ R ∧ v ∈ blockedSet (thinRemVerts V ℋ A) (thinRemHyp ℋ A) R)
  have hsum_le : thinLaw V ℋ ρ γ A *
      (∑ R ∈ Rset, hcProb (thinRemVerts V ℋ A) (thinRemHyp ℋ A) ρ' R) ≤
      ((1 - γ) / γ) ^ (m - 1) * cliffWeight V ℋ ρ γ Astar v := by
    rw [Finset.mul_sum]
    have hterm : ∀ R ∈ Rset,
        thinLaw V ℋ ρ γ A * hcProb (thinRemVerts V ℋ A) (thinRemHyp ℋ A) ρ' R =
        ((1 - γ) / γ) ^ (m - 1) *
          (hcProb V ℋ ρ (A ∪ R) * γ ^ Astar.card * (1 - γ) ^ ((A ∪ R).card - Astar.card)) := by
      intro R hR
      rcases Finset.mem_filter.1 hR with ⟨hRindep, hJR, _⟩
      have hdisjAR : Disjoint A R := Finset.disjoint_left.2 fun x hxA hxR =>
        (Finset.mem_sdiff.1 ((mem_indepSets.1 hRindep).1 hxR)).2 (Finset.mem_union_left _ hxA)
      have hfact := thin_joint_factorization hℋ hρ0 hρ1 hγ0 hγ1 hA hRindep
      have hcardAR : (A ∪ R).card = A.card + R.card := Finset.card_union_of_disjoint hdisjAR
      have hcardAstar : Astar.card = A.card + (m - 1) := by
        rw [Finset.card_union_of_disjoint hdisjAJ, hJcard]
      have hJleR : m - 1 ≤ R.card := hJcard ▸ Finset.card_le_card hJR
      have hsub_eq : (A ∪ R).card - Astar.card = R.card - (m - 1) := by omega
      have hpow_split : (1 - γ) ^ R.card = (1 - γ) ^ (m - 1) * (1 - γ) ^ (R.card - (m - 1)) := by
        rw [← pow_add, Nat.add_sub_of_le hJleR]
      rw [← hfact, hsub_eq, hcardAstar, hpow_split, pow_add, div_pow]
      field_simp [hγ0.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hinjR : Set.InjOn (fun R => A ∪ R) Rset := by
      intro R₁ hR₁ R₂ hR₂ heq
      dsimp only at heq
      have hdisj₁ : Disjoint A R₁ := Finset.disjoint_left.2 fun x hxA hxR =>
        (Finset.mem_sdiff.1 ((mem_indepSets.1 (Finset.mem_filter.1 hR₁).1).1 hxR)).2
          (Finset.mem_union_left _ hxA)
      have hdisj₂ : Disjoint A R₂ := Finset.disjoint_left.2 fun x hxA hxR =>
        (Finset.mem_sdiff.1 ((mem_indepSets.1 (Finset.mem_filter.1 hR₂).1).1 hxR)).2
          (Finset.mem_union_left _ hxA)
      calc R₁ = (A ∪ R₁) \ A := (Finset.union_sdiff_cancel_left hdisj₁).symm
        _ = (A ∪ R₂) \ A := by rw [heq]
        _ = R₂ := Finset.union_sdiff_cancel_left hdisj₂
    rw [← Finset.sum_image (f := fun Ystar =>
      hcProb V ℋ ρ Ystar * γ ^ Astar.card * (1 - γ) ^ (Ystar.card - Astar.card)) hinjR]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro Ystar hYstar
      rcases Finset.mem_image.1 hYstar with ⟨R, hR, rfl⟩
      rcases Finset.mem_filter.1 hR with ⟨hRindep, hJR, hvBlkR⟩
      have hdisjAR : Disjoint A R := Finset.disjoint_left.2 fun x hxA hxR =>
        (Finset.mem_sdiff.1 ((mem_indepSets.1 hRindep).1 hxR)).2 (Finset.mem_union_left _ hxA)
      refine Finset.mem_filter.2 ⟨(indepSets_thin_iff hℋ hA hdisjAR).2 hRindep,
        Finset.union_subset_union_right hJR, ?_⟩
      rw [(blockedSet_thin_decomp hℋ hA hRindep).2]
      exact Finset.mem_union_right _ hvBlkR
    · intro Ystar _ _
      exact mul_nonneg (mul_nonneg (hcProb_nonneg hℋ.1 hρ0 hρ1 Ystar) (pow_nonneg hγ0.le _))
        (pow_nonneg h1γ.le _)
  have hlaw_nonneg : 0 ≤ thinLaw V ℋ ρ γ A := thinLaw_nonneg hℋ.1 hρ0 hρ1 hγ0 hγ1 A
  have hcomb : thinLaw V ℋ ρ γ A * ((1 - c) * (c * ρ') ^ (m - 1)) ≤
      ((1 - γ) / γ) ^ (m - 1) * cliffWeight V ℋ ρ γ Astar v :=
    (mul_le_mul_of_nonneg_left hblk_ge hlaw_nonneg).trans hsum_le
  -- Step C: combine the algebra factor.
  have hfac : K * ((1 - c) * (c * ρ') ^ (m - 1)) = q ^ m * ((1 - γ) / γ) ^ (m - 1) := by
    have hbase : ((1 - γ * ρ) / (c * γ * (ρ / q))) * (c * ρ') = q * ((1 - γ) / γ) := by
      simp only [ρ', thinNextDensity]
      field_simp [h1γρ.ne', h1γ.ne', hc0.ne', hγ0.ne', hρ0.ne', hq.ne']
    calc K * ((1 - c) * (c * ρ') ^ (m - 1))
        = (((1 - γ * ρ) / (c * γ * (ρ / q))) * (c * ρ')) ^ (m - 1) * q := by
          simp only [K, mul_pow]
          field_simp [h1c.ne']
      _ = (q * ((1 - γ) / γ)) ^ (m - 1) * q := by rw [hbase]
      _ = (q ^ (m - 1) * q) * ((1 - γ) / γ) ^ (m - 1) := by rw [mul_pow]; ring
      _ = q ^ m * ((1 - γ) / γ) ^ (m - 1) := by rw [← pow_succ, Nat.sub_add_cancel hm1]
  have hpow_pos : 0 < ((1 - γ) / γ) ^ (m - 1) := by positivity
  have hmul : (thinLaw V ℋ ρ γ A * q ^ m) * ((1 - γ) / γ) ^ (m - 1) ≤
      (K * cliffWeight V ℋ ρ γ Astar v) * ((1 - γ) / γ) ^ (m - 1) := by
    have h1 : (thinLaw V ℋ ρ γ A * q ^ m) * ((1 - γ) / γ) ^ (m - 1) =
        (thinLaw V ℋ ρ γ A * ((1 - c) * (c * ρ') ^ (m - 1))) * K := by
      calc (thinLaw V ℋ ρ γ A * q ^ m) * ((1 - γ) / γ) ^ (m - 1)
          = thinLaw V ℋ ρ γ A * (q ^ m * ((1 - γ) / γ) ^ (m - 1)) := by ring
        _ = thinLaw V ℋ ρ γ A * (K * ((1 - c) * (c * ρ') ^ (m - 1))) := by rw [hfac]
        _ = (thinLaw V ℋ ρ γ A * ((1 - c) * (c * ρ') ^ (m - 1))) * K := by ring
    rw [h1]
    calc (thinLaw V ℋ ρ γ A * ((1 - c) * (c * ρ') ^ (m - 1))) * K
        ≤ (((1 - γ) / γ) ^ (m - 1) * cliffWeight V ℋ ρ γ Astar v) * K :=
          mul_le_mul_of_nonneg_right hcomb hK0
      _ = (K * cliffWeight V ℋ ρ γ Astar v) * ((1 - γ) / γ) ^ (m - 1) := by ring
  exact le_of_mul_le_mul_right hmul hpow_pos

/-- Lemma 3.1(2) (Non-Minimal Cliff Switching Bound). -/
theorem cliff_switching_bound
    {V : Finset α} {ℋ 𝒢_rem : Finset (Finset α)} {k_cur k_next j : ℕ}
    {ρ γ c q : ℝ}
    (hℋ : IsAntichainOn V ℋ) (h𝒢sub : 𝒢_rem ⊆ ℋ)
    (hrank : ∀ E ∈ 𝒢_rem, E.card ≤ k_cur)
    (hk1 : 1 ≤ k_next) (hklt : k_next < k_cur)
    (hj1 : 1 ≤ j) (hj : j ≤ k_cur - k_next - 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc0 : 0 < c) (hc1 : c < 1) (hq : 0 < q) :
    ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
      coverWeight q ((cCliffTop V ℋ 𝒢_rem k_next ρ γ c A).filter fun I => I.card = k_cur - j) ≤
    (1 / (1 - c)) * (binomLe V.card j : ℝ) *
      ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (k_cur - j - 1) * q *
      expectedBlocked V ℋ ρ := by
  classical
  have _ := hc1
  set m := k_cur - j
  set ρ' := thinNextDensity ρ γ
  set K := (1 / (1 - c)) * ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (m - 1) * q
  have hm1 : 1 ≤ m := by omega
  have h1γρ : 0 < 1 - γ * ρ := by nlinarith
  have h1c : 0 < 1 - c := sub_pos.2 hc1
  have hK0 : 0 ≤ K := by positivity
  let dom : Finset (Σ _ : Finset α, Finset α) :=
    (indepSets V ℋ).sigma fun A => (cCliffTop V ℋ 𝒢_rem k_next ρ γ c A).filter fun I => I.card = m
  let codom : Finset ((Finset α × α) × Finset α) :=
    ((indepSets V ℋ) ×ˢ V) ×ˢ (V.powerset.filter fun T => T.card ≤ j)
  have hpick : ∀ p ∈ dom,
      ∃ (v : α) (E' : Finset α),
        v ∈ p.2 ∧
        (c * ρ') ^ (m - 1) ≤ hcMarg (thinRemVerts V ℋ p.1) (thinRemHyp ℋ p.1) ρ' (p.2.erase v) ∧
        E' ∈ 𝒢_rem ∧ E' \ p.1 ∈ gRemStar V ℋ 𝒢_rem p.1 ∧ p.2 ⊆ E' \ p.1 := by
    intro p hp
    rcases Finset.mem_sigma.1 hp with ⟨_, hIfilt⟩
    rcases Finset.mem_filter.1 hIfilt with ⟨hIcliff, hIcard⟩
    rcases Finset.mem_filter.1 hIcliff with ⟨_, _, hItop, _, ⟨v, hvI, hv_ge⟩⟩
    rcases exists_parent_of_subset_fTop hItop with ⟨E', hE', hG, hsub⟩
    exact ⟨v, E', hvI, hIcard ▸ hv_ge, hE', hG, hsub⟩
  have hLHS : ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
      coverWeight q ((cCliffTop V ℋ 𝒢_rem k_next ρ γ c A).filter fun I => I.card = m) =
      ∑ p ∈ dom, thinLaw V ℋ ρ γ p.1 * q ^ m := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun A _ => ?_
    unfold coverWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [(Finset.mem_filter.1 hI).2]
  by_cases hdom : dom.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hdom] at hLHS
    rw [hLHS, Finset.sum_empty]
    have hexp_nonneg : 0 ≤ expectedBlocked V ℋ ρ := expectedBlocked_nonneg hℋ.1 hρ0 hρ1
    have hRHS_nonneg : 0 ≤ K * (binomLe V.card j : ℝ) * expectedBlocked V ℋ ρ :=
      mul_nonneg (mul_nonneg hK0 (Nat.cast_nonneg _)) hexp_nonneg
    have hEq : (1 / (1 - c)) * (binomLe V.card j : ℝ) *
        ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (m - 1) * q * expectedBlocked V ℋ ρ =
        K * (binomLe V.card j : ℝ) * expectedBlocked V ℋ ρ := by
      simp only [K]; ring
    linarith
  have : Nonempty α := ⟨(hpick hdom.choose hdom.choose_spec).choose⟩
  let vOf (p : Σ _ : Finset α, Finset α) : α :=
    if h : p ∈ dom then (hpick p h).choose else Classical.arbitrary α
  let EOf (p : Σ _ : Finset α, Finset α) : Finset α :=
    if h : p ∈ dom then (hpick p h).choose_spec.choose else ∅
  let φ (p : Σ _ : Finset α, Finset α) : (Finset α × α) × Finset α :=
    ((p.1 ∪ p.2.erase (vOf p), vOf p), EOf p \ p.2)
  have hφ_mem : ∀ p ∈ dom, φ p ∈ codom := by
    intro p hp
    have hspec := (hpick p hp).choose_spec.choose_spec
    have hv_eq : vOf p = (hpick p hp).choose := by simp only [vOf, hp, ↓reduceDIte]
    have hE_eq : EOf p = (hpick p hp).choose_spec.choose := by simp only [EOf, hp, ↓reduceDIte]
    rcases hspec with ⟨hvI, _, hE', _, hIsub⟩
    rw [← hv_eq] at hvI
    rw [← hE_eq] at hE' hIsub
    rcases Finset.mem_sigma.1 hp with ⟨hA, hIfilt⟩
    rcases Finset.mem_filter.1 hIfilt with ⟨hIcliff, hIcard⟩
    have hIindep : p.2 ∈ indepSets (thinRemVerts V ℋ p.1) (thinRemHyp ℋ p.1) :=
      (Finset.mem_filter.1 hIcliff).1
    have hJindep : p.2.erase (vOf p) ∈ indepSets (thinRemVerts V ℋ p.1) (thinRemHyp ℋ p.1) :=
      indepSets_downward hIindep (Finset.erase_subset _ _)
    have hIVA : p.2 ⊆ thinRemVerts V ℋ p.1 := (mem_indepSets.1 hIindep).1
    have hdisjAJ : Disjoint p.1 (p.2.erase (vOf p)) := Finset.disjoint_left.2 fun x hxA hxJ =>
      (Finset.mem_sdiff.1 (hIVA (Finset.erase_subset _ _ hxJ))).2 (Finset.mem_union_left _ hxA)
    have hAstar : p.1 ∪ p.2.erase (vOf p) ∈ indepSets V ℋ :=
      (indepSets_thin_iff hℋ hA hdisjAJ).2 hJindep
    have hvV : vOf p ∈ V := (Finset.mem_sdiff.1 (hIVA hvI)).1
    have hTmem : EOf p \ p.2 ∈ V.powerset.filter fun T => T.card ≤ j := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      have hIsubE : p.2 ⊆ EOf p := hIsub.trans Finset.sdiff_subset
      have hEV : EOf p ⊆ V := (hℋ.1 (EOf p) (h𝒢sub hE')).2
      have hEcard : (EOf p).card ≤ k_cur := hrank (EOf p) hE'
      have hTcard : (EOf p \ p.2).card = (EOf p).card - p.2.card := Finset.card_sdiff_of_subset hIsubE
      exact ⟨Finset.sdiff_subset.trans hEV, by omega⟩
    exact Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨hAstar, hvV⟩, hTmem⟩
  have hφ_inj : Set.InjOn φ dom := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' : p₁ ∈ dom := Finset.mem_coe.1 hp₁
    have hp₂' : p₂ ∈ dom := Finset.mem_coe.1 hp₂
    have hspec₁ := (hpick p₁ hp₁').choose_spec.choose_spec
    have hspec₂ := (hpick p₂ hp₂').choose_spec.choose_spec
    have hv₁ : vOf p₁ = (hpick p₁ hp₁').choose := by simp only [vOf, hp₁', ↓reduceDIte]
    have hE₁ : EOf p₁ = (hpick p₁ hp₁').choose_spec.choose := by simp only [EOf, hp₁', ↓reduceDIte]
    have hv₂ : vOf p₂ = (hpick p₂ hp₂').choose := by simp only [vOf, hp₂', ↓reduceDIte]
    have hE₂ : EOf p₂ = (hpick p₂ hp₂').choose_spec.choose := by simp only [EOf, hp₂', ↓reduceDIte]
    rcases hspec₁ with ⟨hvI₁, _, hE₁', hG₁, hsub₁⟩
    rcases hspec₂ with ⟨hvI₂, _, hE₂', hG₂, hsub₂⟩
    rw [← hv₁] at hvI₁; rw [← hE₁] at hE₁' hG₁ hsub₁
    rw [← hv₂] at hvI₂; rw [← hE₂] at hE₂' hG₂ hsub₂
    have hAstar_eq : p₁.1 ∪ p₁.2.erase (vOf p₁) = p₂.1 ∪ p₂.2.erase (vOf p₂) :=
      congrArg (fun x => x.1.1) heq
    have hv_eq : vOf p₁ = vOf p₂ := congrArg (fun x => x.1.2) heq
    have hT : EOf p₁ \ p₁.2 = EOf p₂ \ p₂.2 := congrArg Prod.snd heq
    have hZ : p₁.1 ∪ p₁.2 = p₂.1 ∪ p₂.2 := by
      calc p₁.1 ∪ p₁.2 = insert (vOf p₁) (p₁.1 ∪ p₁.2.erase (vOf p₁)) := by
            rw [← Finset.union_insert, Finset.insert_erase hvI₁]
        _ = insert (vOf p₂) (p₂.1 ∪ p₂.2.erase (vOf p₂)) := by rw [hAstar_eq, hv_eq]
        _ = p₂.1 ∪ p₂.2 := by rw [← Finset.union_insert, Finset.insert_erase hvI₂]
    rcases global_pair_injective hE₁' hG₁ hsub₁ hE₂' hG₂ hsub₂ hZ hT with ⟨hAeq, hIeq⟩
    cases p₁; cases p₂; simp only at hAeq hIeq; subst hAeq; subst hIeq; rfl
  have hpt : ∀ p ∈ dom, thinLaw V ℋ ρ γ p.1 * q ^ m ≤
      K * cliffWeight V ℋ ρ γ (φ p).1.1 (φ p).1.2 := by
    intro p hp
    have hspec := (hpick p hp).choose_spec.choose_spec
    have hv_eq : vOf p = (hpick p hp).choose := by simp only [vOf, hp, ↓reduceDIte]
    rcases hspec with ⟨hvI, hv_ge, _, _, _⟩
    rw [← hv_eq] at hvI hv_ge
    rcases Finset.mem_sigma.1 hp with ⟨hA, hIfilt⟩
    rcases Finset.mem_filter.1 hIfilt with ⟨hIcliff, hIcard⟩
    rcases Finset.mem_filter.1 hIcliff with ⟨hIindep, _, _, hIbad, _⟩
    rw [hIcard] at hIbad
    dsimp only [φ]
    exact cliff_pointwise_bound hℋ hm1 hρ0 hρ1 hγ0 hγ1 hc0 hc1 hq hA hIindep hIcard hvI hIbad hv_ge
  have hRHS : ∑ x ∈ codom, K * cliffWeight V ℋ ρ γ x.1.1 x.1.2 =
      K * (binomLe V.card j : ℝ) * expectedBlocked V ℋ ρ := by
    rw [Finset.sum_product, Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul, card_powerset_filter_le]
    have hswap : ∀ Astar ∈ indepSets V ℋ, ∀ v ∈ V,
        (binomLe V.card j : ℝ) * (K * cliffWeight V ℋ ρ γ Astar v) =
        (K * (binomLe V.card j : ℝ)) * cliffWeight V ℋ ρ γ Astar v := fun _ _ _ _ => by ring
    calc ∑ Astar ∈ indepSets V ℋ, ∑ v ∈ V,
          (binomLe V.card j : ℝ) * (K * cliffWeight V ℋ ρ γ Astar v)
        = ∑ Astar ∈ indepSets V ℋ, ∑ v ∈ V,
            (K * (binomLe V.card j : ℝ)) * cliffWeight V ℋ ρ γ Astar v :=
          Finset.sum_congr rfl fun Astar hA => Finset.sum_congr rfl fun v hv => hswap Astar hA v hv
      _ = (K * (binomLe V.card j : ℝ)) *
            ∑ Astar ∈ indepSets V ℋ, ∑ v ∈ V, cliffWeight V ℋ ρ γ Astar v := by
          simp only [← Finset.mul_sum]
      _ = K * (binomLe V.card j : ℝ) * expectedBlocked V ℋ ρ := by
          rw [sum_cliffWeight_eq_expectedBlocked]
  have hmain : ∑ p ∈ dom, thinLaw V ℋ ρ γ p.1 * q ^ m ≤
      ∑ x ∈ codom, K * cliffWeight V ℋ ρ γ x.1.1 x.1.2 :=
    sum_le_sum_of_injOn_nonneg φ hφ_mem hφ_inj hpt fun x _ =>
      mul_nonneg hK0 (cliffWeight_nonneg hℋ.1 hρ0 hρ1 hγ0 hγ1 x.1.1 x.1.2)
  rw [hLHS]
  rw [hRHS] at hmain
  linarith [show (1 / (1 - c)) * (binomLe V.card j : ℝ) *
      ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (m - 1) * q * expectedBlocked V ℋ ρ =
      K * (binomLe V.card j : ℝ) * expectedBlocked V ℋ ρ by simp only [K]; ring]

/-- Lemma 3.2 (Uniform $c$-Badness of All Large Proper Subsets). -/
theorem uniform_c_badness
    {V : Finset α} {ℋ 𝒢_rem : Finset (Finset α)} {k_next : ℕ} {ρ γ c : ℝ}
    {A F J : Finset α}
    (hℋ : IsAntichainOn V ℋ) (hA : A ∈ indepSets V ℋ)
    (hF : F ∈ fSurvStar V ℋ 𝒢_rem k_next ρ γ c A)
    (hJsub : J ⊂ F) (hJcard : k_next ≤ J.card) :
    J ∈ indepSets (thinRemVerts V ℋ A) (thinRemHyp ℋ A) ∧
    hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) J <
      (c * thinNextDensity ρ γ) ^ J.card := by
  classical
  set V_A := thinRemVerts V ℋ A
  set ℋ_A := thinRemHyp ℋ A
  set ρ' := thinNextDensity ρ γ
  rcases Finset.mem_filter.1 hF with ⟨hFsdiff, hFnoCliff⟩
  rcases Finset.mem_sdiff.1 hFsdiff with ⟨hFtop, hFnotRout⟩
  have hFhyp : F ∈ ℋ_A := (Finset.mem_filter.1 (Finset.mem_filter.1 hFtop).1).1
  have hℋA : IsAntichainOn V_A ℋ_A := thinRemHyp_isAntichainOn hℋ hA
  have hJindep : J ∈ indepSets V_A ℋ_A := ssubset_mem_indepSets_of_antichain hℋA hFhyp hJsub
  refine ⟨hJindep, ?_⟩
  by_contra hnotlt
  push Not at hnotlt
  rcases Finset.exists_of_ssubset hJsub with ⟨u, huF, huJ⟩
  have hJsubFu : J ⊆ F.erase u := Finset.subset_erase.2 ⟨hJsub.subset, huJ⟩
  have hFu_lt : hcMarg V_A ℋ_A ρ' (F.erase u) < (c * ρ') ^ (F.erase u).card := by
    have hnot : ¬ (c * ρ') ^ (F.card - 1) ≤ hcMarg V_A ℋ_A ρ' (F.erase u) := by
      intro hle
      exact hFnotRout (Finset.mem_filter.2 ⟨hFtop, ⟨u, huF, hle⟩⟩)
    rw [Finset.card_erase_of_mem huF]
    exact lt_of_not_ge hnot
  let 𝒮 := (F.erase u).powerset.filter fun K => J ⊆ K ∧ hcMarg V_A ℋ_A ρ' K < (c * ρ') ^ K.card
  have h𝒮ne : 𝒮.Nonempty :=
    ⟨F.erase u, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.Subset.refl _), hJsubFu, hFu_lt⟩⟩
  rcases Finset.exists_min_image 𝒮 Finset.card h𝒮ne with ⟨Istar, hIstarS, hIstarMin⟩
  rcases Finset.mem_filter.1 hIstarS with ⟨hIstarPow, hJIstar, hIstarLt⟩
  have hIstarSubFu : Istar ⊆ F.erase u := Finset.mem_powerset.1 hIstarPow
  have hIstarNeJ : Istar ≠ J := by
    rintro rfl
    exact not_lt_of_ge hnotlt hIstarLt
  have hJIstarStrict : J ⊂ Istar := Finset.ssubset_iff_subset_ne.2 ⟨hJIstar, hIstarNeJ.symm⟩
  rcases Finset.exists_of_ssubset hJIstarStrict with ⟨v, hvIstar, hvJ⟩
  have hIstarSubF : Istar ⊂ F :=
    lt_of_le_of_lt hIstarSubFu (Finset.erase_ssubset huF)
  have hIstarIndep : Istar ∈ indepSets V_A ℋ_A :=
    ssubset_mem_indepSets_of_antichain hℋA hFhyp hIstarSubF
  have hkltI : k_next < Istar.card := lt_of_le_of_lt hJcard (Finset.card_lt_card hJIstarStrict)
  have hv_ge : (c * ρ') ^ (Istar.card - 1) ≤ hcMarg V_A ℋ_A ρ' (Istar.erase v) := by
    by_contra hlt
    push Not at hlt
    have hmem : Istar.erase v ∈ 𝒮 := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        ((Finset.erase_subset v Istar).trans hIstarSubFu),
        Finset.subset_erase.2 ⟨hJIstar, hvJ⟩, ?_⟩
      rwa [Finset.card_erase_of_mem hvIstar]
    have hle := hIstarMin (Istar.erase v) hmem
    have hcardlt : (Istar.erase v).card < Istar.card := Finset.card_erase_lt_of_mem hvIstar
    exact not_lt_of_ge hle hcardlt
  have hIstarCliff : Istar ∈ cCliffTop V ℋ 𝒢_rem k_next ρ γ c A :=
    Finset.mem_filter.2 ⟨hIstarIndep, hkltI, ⟨F, hFtop, hIstarSubF.subset⟩, hIstarLt,
      ⟨v, hvIstar, hv_ge⟩⟩
  exact hFnoCliff Istar hIstarCliff hIstarSubF.subset

end CliffDefsAndBounds

end HypergraphSpanning1DensityUniversality
