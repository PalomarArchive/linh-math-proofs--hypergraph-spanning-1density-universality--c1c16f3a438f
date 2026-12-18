module

public import Defs
public import MainCover
public import PreEmbedDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Universality: Spanning `1`-Density Universality in Random `k`-Uniform Hypergraphs (Section 5)

Formalizes Section 5 (Corollary 1.2' / `main_target`):
- Finite-sum bridge between `binomialRandomHypergraph k n p` (`setBernoulli`) and `bernProb`.
- Monotone upward coupling and two-round decomposition `G₁ ∪ G₂ ~ G^(k)(n, p_*(n))`.
- Verification that `maxDegree H ≤ Δ ∧ oneDensity H ≤ lam → InFamilyH k n Δ ε' p₁ H`.
- Second-round exposure via `MainCover.polylog_cover_probability_ineq_exp` combined with
  pre-embedding goodness (Lemma A) and the cover-weight lower bound (Lemma B).
- Hypergraph counting bound `≤ exp((Δ + 1) n log n)` and union bound yielding `Tendsto ... (nhds 1)`.
-/

@[expose] public section

namespace HypergraphSpanning1DensityUniversality

open scoped BigOperators Classical

/-! ## Section 1: Finite-Sum Bridge for `binomialRandomHypergraph k n p` -/

section BinomialBridge

private lemma binomialRandomHypergraph_real_eq_sum {k n : ℕ} (p : unitInterval)
    (S : Set (Set (Finset (Fin n)))) :
    (binomialRandomHypergraph k n p).real S =
      ∑ G ∈ (completeEdgesFinset k n).powerset.filter
          (fun G : Finset (Finset (Fin n)) => (G : Set (Finset (Fin n))) ∈ S),
        bernProb (completeEdgesFinset k n) (p : ℝ) G := by
  classical
  unfold binomialRandomHypergraph
  rw [MeasureTheory.measureReal_def, ProbabilityTheory.setBernoulli_apply_eq_apply_subsets,
    ← MeasureTheory.measureReal_def]
  set V₀ := completeEdgesFinset k n
  set A := V₀.powerset.filter (fun G : Finset (Finset (Fin n)) => (G : Set (Finset (Fin n))) ∈ S)
  have hS : { s ∈ S | s ⊆ completeEdges k n } =
      ⋃ G ∈ A, ({(G : Set (Finset (Fin n)))} : Set (Set (Finset (Fin n)))) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff, A, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · rintro ⟨hsS, hsub⟩
      refine ⟨s.toFinset, ⟨?_, by simpa using hsS⟩, by simp⟩
      intro e he
      have hes : e ∈ s := Set.mem_toFinset.1 he
      have := hsub hes
      rwa [← coe_completeEdgesFinset, Finset.mem_coe] at this
    · rintro ⟨G, ⟨hGV, hGS⟩, rfl⟩
      refine ⟨hGS, ?_⟩
      rw [← coe_completeEdgesFinset]
      exact Finset.coe_subset.2 hGV
  rw [hS, MeasureTheory.measureReal_biUnion_finset]
  · refine Finset.sum_congr rfl fun G hG => ?_
    have hGV : G ⊆ V₀ := Finset.mem_powerset.1 (Finset.mem_filter.1 hG).1
    have hsub : (G : Set (Finset (Fin n))) ⊆ completeEdges k n := by
      rw [← coe_completeEdgesFinset]
      exact Finset.coe_subset.2 hGV
    have hfin : (completeEdges k n).Finite := by
      rw [← coe_completeEdgesFinset]
      exact V₀.finite_toSet
    rw [ProbabilityTheory.setBernoulli_real_singleton p hsub hfin]
    have hdiff : (completeEdges k n \ (G : Set (Finset (Fin n)))).ncard = V₀.card - G.card := by
      rw [← coe_completeEdgesFinset, ← Finset.coe_sdiff, Set.ncard_coe_finset,
        Finset.card_sdiff_of_subset hGV]
    rw [Set.ncard_coe_finset, hdiff]
    simp [bernProb, hGV]
  · intro G₁ _ G₂ _ hne
    exact Set.disjoint_singleton.2 (Finset.coe_injective.ne hne)
  · intro G _
    simp

private lemma binomialRandomHypergraph_real_compl {k n : ℕ} (p : unitInterval)
    (S : Set (Set (Finset (Fin n)))) :
    (binomialRandomHypergraph k n p).real S + (binomialRandomHypergraph k n p).real Sᶜ = 1 := by
  classical
  rw [binomialRandomHypergraph_real_eq_sum, binomialRandomHypergraph_real_eq_sum]
  simpa [Set.mem_compl_iff] using
    (Finset.sum_filter_add_sum_filter_not (completeEdgesFinset k n).powerset
      (fun G : Finset (Finset (Fin n)) => (G : Set (Finset (Fin n))) ∈ S)
      (fun G => bernProb (completeEdgesFinset k n) (p : ℝ) G)).trans
      (sum_bernProb (completeEdgesFinset k n) (p : ℝ))

private lemma binomialRandomHypergraph_real_le_one {k n : ℕ} (p : unitInterval)
    (S : Set (Set (Finset (Fin n)))) :
    (binomialRandomHypergraph k n p).real S ≤ 1 := by
  classical
  rw [binomialRandomHypergraph_real_eq_sum]
  calc ∑ G ∈ (completeEdgesFinset k n).powerset.filter
          (fun G : Finset (Finset (Fin n)) => (G : Set (Finset (Fin n))) ∈ S),
        bernProb (completeEdgesFinset k n) (p : ℝ) G
      ≤ ∑ G ∈ (completeEdgesFinset k n).powerset,
          bernProb (completeEdgesFinset k n) (p : ℝ) G :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun G _ _ => bernProb_nonneg (completeEdgesFinset k n) p.2.1 p.2.2 G)
    _ = 1 := sum_bernProb (completeEdgesFinset k n) (p : ℝ)

private lemma binomialRandomHypergraph_mono_of_upward {k n : ℕ} (p₁ p₂ : unitInterval)
    (hp : (p₁ : ℝ) ≤ (p₂ : ℝ)) (S : Set (Set (Finset (Fin n))))
    (hup : ∀ G₁ G₂ : Set (Finset (Fin n)), G₁ ⊆ G₂ → G₁ ∈ S → G₂ ∈ S) :
    (binomialRandomHypergraph k n p₁).real S ≤ (binomialRandomHypergraph k n p₂).real S := by
  classical
  rw [binomialRandomHypergraph_real_eq_sum, binomialRandomHypergraph_real_eq_sum]
  exact sum_bernProb_filter_mono (completeEdgesFinset k n)
    (fun G : Finset (Finset (Fin n)) => (G : Set (Finset (Fin n))) ∈ S)
    (fun G₁ G₂ hsub _ hG₁ => hup (G₁ : Set _) (G₂ : Set _) (Finset.coe_subset.2 hsub) hG₁)
    p₁.2.1 hp p₂.2.2

private lemma binomialRandomHypergraph_two_round {k n : ℕ} (p₁ pStar : unitInterval)
    (hrel : (pStar : ℝ) = 1 - (1 - (p₁ : ℝ)) * (1 - (p₁ : ℝ)))
    (S : Set (Set (Finset (Fin n)))) :
    (binomialRandomHypergraph k n pStar).real S =
      ∑ G₁ ∈ (completeEdgesFinset k n).powerset,
        bernProb (completeEdgesFinset k n) (p₁ : ℝ) G₁ *
          (∑ G₂ ∈ (completeEdgesFinset k n).powerset.filter
              (fun G₂ => ((G₁ ∪ G₂ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) ∈ S),
            bernProb (completeEdgesFinset k n) (p₁ : ℝ) G₂) := by
  classical
  set V₀ := completeEdgesFinset k n
  let f : Finset (Finset (Fin n)) → ℝ := fun U => if (U : Set (Finset (Fin n))) ∈ S then 1 else 0
  rw [binomialRandomHypergraph_real_eq_sum]
  have hLHS :
      ∑ U ∈ V₀.powerset.filter (fun U : Finset (Finset (Fin n)) => (U : Set (Finset (Fin n))) ∈ S),
          bernProb V₀ (pStar : ℝ) U =
        ∑ U ∈ V₀.powerset, bernProb V₀ (pStar : ℝ) U * f U := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp [f]
  rw [hLHS, hrel, ← bernProb_union_conv V₀ (p₁ : ℝ) (p₁ : ℝ) f]
  refine Finset.sum_congr rfl fun G₁ _ => ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun G₂ _ => ?_
  simp only [f]
  split_ifs <;> ring

end BinomialBridge

/-! ## Section 2: Fragment Hypergraph Equivalence & Bounded-Degree Counting -/

section FragmentAndCounting

private lemma isUniversal_upward {k n Δ : ℕ} {lam : ℝ}
    {G₁ G₂ : Set (Finset (Fin n))} (hle : G₁ ⊆ G₂)
    (hU : IsUniversal k n Δ lam G₁) : IsUniversal k n Δ lam G₂ := by
  intro H hdeg hdens
  rcases hU H hdeg hdens with ⟨σ, hσ⟩
  exact ⟨σ, fun e he => hle (hσ e he)⟩

private lemma hasSpanningCopy_union_iff {k n : ℕ}
    (H : UniformHypergraph k (Fin n)) (G₁ G₂ : Finset (Finset (Fin n))) :
    HasSpanningCopy H ((G₁ ∪ G₂ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) ↔
      ∃ σ : Equiv.Perm (Fin n), (H.edges.image (Finset.image σ)) \ G₁ ⊆ G₂ := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun f hf => ?_⟩
    rcases Finset.mem_sdiff.1 hf with ⟨himg, hfG₁⟩
    rcases Finset.mem_image.1 himg with ⟨e, heH, rfl⟩
    have hmem : e.image σ ∈ G₁ ∪ G₂ := by
      simpa using hσ e heH
    rcases Finset.mem_union.1 hmem with h1 | h2
    · exact False.elim (hfG₁ h1)
    · exact h2
  · rintro ⟨σ, hsub⟩
    refine ⟨σ, fun e he => ?_⟩
    rw [Finset.mem_coe, Finset.mem_union]
    by_cases h1 : e.image σ ∈ G₁
    · exact Or.inl h1
    · exact Or.inr (hsub (Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ he, h1⟩))

private lemma not_hasSpanningCopy_union_iff_mem_indepSets {k n : ℕ}
    (H : UniformHypergraph k (Fin n)) (G₁ G₂ : Finset (Finset (Fin n)))
    (hG₂ : G₂ ⊆ completeEdgesFinset k n) :
    ¬ HasSpanningCopy H ((G₁ ∪ G₂ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) ↔
      G₂ ∈ indepSets (completeEdgesFinset k n) (fragmentHypergraphH H G₁) := by
  rw [hasSpanningCopy_union_iff, mem_indepSets]
  simp only [hG₂, true_and, fragmentHypergraphH, Finset.mem_image, Finset.mem_univ, true_and,
    not_exists, forall_exists_index, forall_apply_eq_imp_iff]

private lemma fragmentHypergraphH_isHypergraphOn {k n : ℕ}
    (H : UniformHypergraph k (Fin n)) (G₁ : Finset (Finset (Fin n)))
    (hnot : ¬ HasSpanningCopy H (G₁ : Set (Finset (Fin n)))) :
    IsHypergraphOn (completeEdgesFinset k n) (fragmentHypergraphH H G₁) := by
  intro E hE
  rcases Finset.mem_image.1 hE with ⟨σ, _, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro hEmpty
    apply hnot
    refine ⟨σ, fun e he => ?_⟩
    by_contra hnotG₁
    have hmem : e.image σ ∈ (H.edges.image (Finset.image σ)) \ G₁ :=
      Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ he, by simpa using hnotG₁⟩
    rw [hEmpty] at hmem
    exact Finset.notMem_empty _ hmem
  · intro f hf
    rcases Finset.mem_image.1 (Finset.mem_sdiff.1 hf).1 with ⟨e, heH, rfl⟩
    rw [mem_completeEdgesFinset, Finset.card_image_of_injective _ σ.injective]
    exact H.edge_card e heH

private lemma card_mem_fragmentHypergraphH_le {k n : ℕ}
    (H : UniformHypergraph k (Fin n)) (G₁ : Finset (Finset (Fin n)))
    {E : Finset (Finset (Fin n))} (hE : E ∈ fragmentHypergraphH H G₁) :
    E.card ≤ H.edges.card := by
  rcases Finset.mem_image.1 hE with ⟨σ, _, rfl⟩
  exact (Finset.card_le_card Finset.sdiff_subset).trans Finset.card_image_le

private lemma one_le_card_edges_of_not_hasSpanningCopy {k n : ℕ}
    (H : UniformHypergraph k (Fin n)) (G₁ : Finset (Finset (Fin n)))
    (hnot : ¬ HasSpanningCopy H (G₁ : Set (Finset (Fin n)))) :
    1 ≤ H.edges.card := by
  by_contra hlt
  have h0 : H.edges = ∅ := Finset.card_eq_zero.1 (by omega)
  exact hnot ⟨Equiv.refl _, fun _ he => by rw [h0] at he; exact False.elim (Finset.notMem_empty _ he)⟩

private lemma uniformHypergraph_ext {k n : ℕ} {H₁ H₂ : UniformHypergraph k (Fin n)}
    (h : H₁.edges = H₂.edges) : H₁ = H₂ := by
  cases H₁; cases H₂; congr

/-- Finite enumeration of all `k`-uniform hypergraphs on `Fin n`. -/
private noncomputable def allHypergraphs (k n : ℕ) : Finset (UniformHypergraph k (Fin n)) :=
  (completeEdgesFinset k n).powerset.attach.image fun E =>
    ⟨E.1, fun _ he => mem_completeEdgesFinset.1 (Finset.mem_powerset.1 E.2 he)⟩

private lemma mem_allHypergraphs {k n : ℕ} (H : UniformHypergraph k (Fin n)) :
    H ∈ allHypergraphs k n := by
  unfold allHypergraphs
  have hsub : H.edges ∈ (completeEdgesFinset k n).powerset :=
    Finset.mem_powerset.2 fun e he => mem_completeEdgesFinset.2 (H.edge_card e he)
  refine Finset.mem_image.2 ⟨⟨H.edges, hsub⟩, Finset.mem_attach _ _, ?_⟩
  exact uniformHypergraph_ext rfl

private lemma card_maxDegree_le_exp {k n Δ : ℕ} (hk : 3 ≤ k) (hn3 : 3 ≤ n) (hnΔ : Δ + 1 ≤ n) :
    (((allHypergraphs k n).filter (fun H => maxDegree H ≤ Δ)).card : ℝ) ≤
      Real.exp (((Δ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ)) := by
  classical
  set m := Δ * n / k
  have hcard_le : ((allHypergraphs k n).filter (fun H => maxDegree H ≤ Δ)).card ≤
      binomLe (n.choose k) m := by
    calc ((allHypergraphs k n).filter (fun H => maxDegree H ≤ Δ)).card
        ≤ ((completeEdgesFinset k n).powerset.filter fun E => E.card ≤ m).card :=
          Finset.card_le_card_of_injOn UniformHypergraph.edges
            (fun H hH => by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hH ⊢
              refine ⟨fun e he => mem_completeEdgesFinset.2 (H.edge_card e he), ?_⟩
              have hmul : k * H.edges.card ≤ Δ * n := card_edges_mul_le H hH.2
              exact (Nat.le_div_iff_mul_le (by omega : 0 < k)).2 (by rwa [Nat.mul_comm]))
            (fun _ _ _ _ h => uniformHypergraph_ext h)
      _ = binomLe (completeEdgesFinset k n).card m :=
          card_powerset_filter_le (completeEdgesFinset k n) m
      _ = binomLe (n.choose k) m := by rw [card_completeEdgesFinset]
  have hchoose_le : n.choose k ≤ n ^ k := Nat.choose_le_pow n k
  have hbinom_le : binomLe (n.choose k) m ≤ (m + 1) * (n ^ k) ^ m := by
    unfold binomLe
    calc ∑ b ∈ Finset.range (m + 1), (n.choose k).choose b
        ≤ ∑ _b ∈ Finset.range (m + 1), (n ^ k) ^ m := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hbm : b ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
          calc (n.choose k).choose b
              ≤ (n.choose k) ^ b := Nat.choose_le_pow (n.choose k) b
            _ ≤ (n ^ k) ^ b := Nat.pow_le_pow_left hchoose_le b
            _ ≤ (n ^ k) ^ m := Nat.pow_le_pow_right (by positivity) hbm
      _ = (m + 1) * (n ^ k) ^ m := by simp
  have hm_bound : m + 1 ≤ n ^ n := by
    have hm1 : m + 1 ≤ n ^ 2 := by
      have hm_le : m ≤ Δ * n := Nat.div_le_self (Δ * n) k
      have hΔn : Δ * n ≤ (n - 1) * n := Nat.mul_le_mul_right n (by omega)
      have hsq : (n - 1) * n + n = n ^ 2 := by
        zify [show 1 ≤ n by omega]; ring
      omega
    exact hm1.trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ n))
  have hkm_le : k * m ≤ Δ * n := Nat.mul_div_le (Δ * n) k
  have hnat_bound : ((allHypergraphs k n).filter (fun H => maxDegree H ≤ Δ)).card ≤
      n ^ ((Δ + 1) * n) := by
    calc ((allHypergraphs k n).filter (fun H => maxDegree H ≤ Δ)).card
        ≤ (m + 1) * (n ^ k) ^ m := hcard_le.trans hbinom_le
      _ = (m + 1) * n ^ (k * m) := by rw [← pow_mul]
      _ ≤ n ^ n * n ^ (Δ * n) :=
          Nat.mul_le_mul hm_bound (Nat.pow_le_pow_right (by omega) hkm_le)
      _ = n ^ (n + Δ * n) := (pow_add n n (Δ * n)).symm
      _ = n ^ ((Δ + 1) * n) := by ring_nf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc (((allHypergraphs k n).filter (fun H => maxDegree H ≤ Δ)).card : ℝ)
      ≤ ((n ^ ((Δ + 1) * n) : ℕ) : ℝ) := by exact_mod_cast hnat_bound
    _ = (n : ℝ) ^ ((Δ + 1) * n) := by push_cast; rfl
    _ = Real.exp ((((Δ + 1) * n : ℕ) : ℝ) * Real.log (n : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm]
    _ = Real.exp (((Δ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ)) := by push_cast; rfl

end FragmentAndCounting

/-! ## Section 3: Asymptotic Estimates & `InFamilyH` Verification -/

section AsymptoticsAndFamily

private lemma inFamilyH_of_oneDensity {k n Δ : ℕ} {lam ε' p₁ : ℝ}
    (hk : 3 ≤ k) (hlam : 1 ≤ lam) (hε' : 0 < ε') (hn : 2 ≤ n)
    (hp₁ : (n : ℝ) ^ (-(1 / lam) + 9 * ε') ≤ p₁)
    {H : UniformHypergraph k (Fin n)} (hdeg : maxDegree H ≤ Δ) (hdens : oneDensity H ≤ lam) :
    InFamilyH k n Δ ε' p₁ H := by
  refine ⟨hdeg, fun F hFH hFne => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  set W : Finset (Fin n) := edgeVerts F
  have hW2 : 2 ≤ W.card := by
    rcases hFne with ⟨e, heF⟩
    have hesub : e ⊆ W := fun v hv => mem_edgeVerts.2 ⟨e, heF, hv⟩
    have hecard : e.card = k := H.edge_card e (hFH heF)
    have := Finset.card_le_card hesub
    omega
  have hFind : F ⊆ H.edges.filter (fun e => e ⊆ W) := by
    intro e heF
    exact Finset.mem_filter.2 ⟨hFH heF, fun v hv => mem_edgeVerts.2 ⟨e, heF, hv⟩⟩
  let S : Set ℝ := { r : ℝ | ∃ U : Finset (Fin n), 2 ≤ U.card ∧
    r = ((H.edges.filter (fun e => e ⊆ U)).card : ℝ) / ((U.card : ℝ) - 1) }
  have hS_bdd : BddAbove S := by
    have hfin : S.Finite := by
      refine (Set.finite_univ.image (fun U : Finset (Fin n) =>
        ((H.edges.filter (fun e => e ⊆ U)).card : ℝ) / ((U.card : ℝ) - 1))).subset ?_
      rintro r ⟨U, _, rfl⟩
      exact ⟨U, Set.mem_univ U, rfl⟩
    exact hfin.bddAbove
  have hmemS : ((H.edges.filter (fun e => e ⊆ W)).card : ℝ) / ((W.card : ℝ) - 1) ∈ S :=
    ⟨W, hW2, rfl⟩
  have hW_sub_pos : (0 : ℝ) < (W.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW2
    linarith
  have hdensF : (F.card : ℝ) / ((W.card : ℝ) - 1) ≤ lam := by
    have hle1 : (F.card : ℝ) / ((W.card : ℝ) - 1) ≤
        ((H.edges.filter (fun e => e ⊆ W)).card : ℝ) / ((W.card : ℝ) - 1) := by
      gcongr
    exact hle1.trans ((le_csSup hS_bdd hmemS).trans hdens)
  have hlam0 : (0 : ℝ) < lam := by linarith
  have hve : 1 + (F.card : ℝ) / lam ≤ (W.card : ℝ) := by
    have h1 : (F.card : ℝ) ≤ lam * ((W.card : ℝ) - 1) := (div_le_iff₀ hW_sub_pos).1 hdensF
    have h2 : (F.card : ℝ) / lam ≤ (W.card : ℝ) - 1 := (div_le_iff₀ hlam0).2 (by linarith)
    linarith
  set e := F.card
  set v := W.card
  have hp₁_nonneg : 0 ≤ (n : ℝ) ^ (-(1 / lam) + 9 * ε') := Real.rpow_nonneg hn0.le _
  calc ((n : ℝ) ^ ε') ^ (8 * e) * (n : ℝ)
      = (n : ℝ) ^ (ε' * ((8 * e : ℕ) : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ ε'), ← Real.rpow_mul hn0.le, Real.rpow_one]
    _ = (n : ℝ) ^ (8 * ε' * (e : ℝ) + 1) := by
          rw [← Real.rpow_add hn0]; congr 1; push_cast; ring
    _ ≤ (n : ℝ) ^ (9 * ε' * (e : ℝ) + 1) := by
          apply Real.rpow_le_rpow_of_exponent_le hn1
          have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
          nlinarith
    _ = (n : ℝ) ^ (1 + (e : ℝ) / lam) * (n : ℝ) ^ ((-(1 / lam) + 9 * ε') * (e : ℝ)) := by
          rw [← Real.rpow_add hn0]; congr 1; field_simp; ring
    _ ≤ (n : ℝ) ^ (v : ℝ) * ((n : ℝ) ^ (-(1 / lam) + 9 * ε')) ^ e := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn0.le]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1 hve)
            (Real.rpow_nonneg hn0.le _)
    _ ≤ (n : ℝ) ^ v * p₁ ^ e := by
          rw [Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp₁_nonneg hp₁ e) (pow_nonneg hn0.le _)

private lemma eventually_polylog_le_rpow {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop,
      400000 * (Real.log ((n : ℝ) ^ k)) ^ 2 * Real.log (Real.exp 1 * (n : ℝ) ^ k) ≤
        (n : ℝ) ^ (3 * c) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set C : ℝ := 400000 * (k : ℝ) ^ 2 * ((k : ℝ) + 1)
  have hC_pos : 0 < C := by positivity
  have hlo : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ c) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hc).tendsto_div_nhds_zero
  have hlo_nat : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ c) Filter.atTop (nhds 0) :=
    hlo.comp tendsto_natCast_atTop_atTop
  have hcub : Filter.Tendsto (fun n : ℕ => (Real.log (n : ℝ) / (n : ℝ) ^ c) ^ 3) Filter.atTop (nhds 0) := by
    simpa using hlo_nat.pow 3
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n : ℝ) / (n : ℝ) ^ c) ^ 3 ≤ 1 / C :=
    hcub.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [hev1, Filter.eventually_ge_atTop 3] with n hle hn3
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := by
      have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) this
  have hlog_pow : Real.log ((n : ℝ) ^ k) = (k : ℝ) * Real.log (n : ℝ) := by
    rw [Real.log_pow]
  have hlog_epow : Real.log (Real.exp 1 * (n : ℝ) ^ k) ≤ ((k : ℝ) + 1) * Real.log (n : ℝ) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (pow_pos hn0 k).ne', Real.log_exp, hlog_pow]
    linarith
  have hrpow_pos : 0 < ((n : ℝ) ^ c) ^ 3 := pow_pos (Real.rpow_pos_of_pos hn0 c) 3
  have hpow3 : ((n : ℝ) ^ c) ^ 3 = (n : ℝ) ^ (3 * c) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ c), ← Real.rpow_mul hn0.le]
    congr 1; push_cast; ring
  have hcube_bound : C * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 * c) := by
    rw [div_pow, div_le_iff₀ hrpow_pos] at hle
    rw [← hpow3]
    have hmul := mul_le_mul_of_nonneg_left hle hC_pos.le
    have hcancel : C * (1 / C * ((n : ℝ) ^ c) ^ 3) = ((n : ℝ) ^ c) ^ 3 := by
      field_simp
    linarith
  calc 400000 * (Real.log ((n : ℝ) ^ k)) ^ 2 * Real.log (Real.exp 1 * (n : ℝ) ^ k)
      = 400000 * ((k : ℝ) * Real.log (n : ℝ)) ^ 2 * Real.log (Real.exp 1 * (n : ℝ) ^ k) := by
          rw [hlog_pow]
    _ ≤ 400000 * ((k : ℝ) * Real.log (n : ℝ)) ^ 2 * (((k : ℝ) + 1) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_epow (by positivity)
    _ = C * (Real.log (n : ℝ)) ^ 3 := by simp only [C]; ring
    _ ≤ (n : ℝ) ^ (3 * c) := hcube_bound

private lemma tendsto_union_bound_exp {k Δ : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto
      (fun n : ℕ =>
        Real.exp (((Δ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ) -
          (4 / (3 * (k : ℝ))) * (n : ℝ) ^ (1 + α)))
      Filter.atTop (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlo : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ α) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hΔpos : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) / (n : ℝ) ^ α ≤ (2 / (3 * (k : ℝ))) / ((Δ : ℝ) + 1) :=
    hlo.eventually (Iic_mem_nhds (by positivity))
  have hlin : Filter.Tendsto (fun n : ℕ => -(2 / (3 * (k : ℝ))) * (n : ℝ))
      Filter.atTop Filter.atBot := by
    have h1 : Filter.Tendsto (fun n : ℕ => (2 / (3 * (k : ℝ))) * (n : ℝ))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    exact (Filter.tendsto_neg_atTop_atBot.comp h1).congr fun n => by simp [neg_mul]
  refine Filter.tendsto_atBot_mono' Filter.atTop ?_ hlin
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hle hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hna_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn0 α
  have hna_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1r hα.le
  have hlog_le : ((Δ : ℝ) + 1) * Real.log (n : ℝ) ≤ (2 / (3 * (k : ℝ))) * (n : ℝ) ^ α := by
    rw [div_le_iff₀ hna_pos] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hΔpos.le
    have hcancel : ((Δ : ℝ) + 1) * ((2 / (3 * (k : ℝ))) / ((Δ : ℝ) + 1) * (n : ℝ) ^ α) =
        (2 / (3 * (k : ℝ))) * (n : ℝ) ^ α := by field_simp
    linarith
  have hrpow_split : (n : ℝ) ^ (1 + α) = (n : ℝ) * (n : ℝ) ^ α := by
    rw [Real.rpow_add hn0, Real.rpow_one]
  rw [hrpow_split]
  have hcoef_pos : (0 : ℝ) < 2 / (3 * (k : ℝ)) := by positivity
  have h4 : (4 / (3 * (k : ℝ))) = 2 * (2 / (3 * (k : ℝ))) := by ring
  have hterm1 : ((Δ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ) ≤
      (2 / (3 * (k : ℝ))) * ((n : ℝ) * (n : ℝ) ^ α) := by
    have := mul_le_mul_of_nonneg_left hlog_le hn0.le
    linarith
  have hterm2 : (2 / (3 * (k : ℝ))) * (n : ℝ) ≤ (2 / (3 * (k : ℝ))) * ((n : ℝ) * (n : ℝ) ^ α) := by
    have hna : (n : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ α := by nlinarith
    exact mul_le_mul_of_nonneg_left hna hcoef_pos.le
  rw [h4]
  linarith

private lemma tendsto_first_round_fail_exp {ε' : ℝ} (hε' : 0 < ε') :
    Filter.Tendsto
      (fun n : ℕ => Real.exp (-(1 / 4 : ℝ) * ((n : ℝ) ^ ε') ^ 4))
      Filter.atTop (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have hpow : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (4 * ε')) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 4 * ε')).comp tendsto_natCast_atTop_atTop
  have hmul : Filter.Tendsto (fun n : ℕ => (1 / 4 : ℝ) * (n : ℝ) ^ (4 * ε'))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) hpow
  refine (Filter.tendsto_neg_atTop_atBot.comp hmul).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h4 : ((n : ℝ) ^ ε') ^ 4 = (n : ℝ) ^ (4 * ε') := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ ε'), ← Real.rpow_mul hn0]
    congr 1; push_cast; ring
  simp [h4, neg_mul]

end AsymptoticsAndFamily

/-! ## Section 4: Per-Hypergraph Second-Round Exposure & Per-`n` Union Bound -/

section SecondRoundAndUnion

/-- Second-round exposure for a single target `k`-uniform hypergraph `H` and good first-round
hypergraph `G₁`: combines `polylog_cover_probability_ineq_exp` with Lemma A (deterministic)
and Lemma B (`hCoverBound`). -/
private lemma second_round_per_hypergraph_le
    {k n Δ : ℕ} {lam ε' : ℝ} (hk : 3 ≤ k) (hlam : 1 ≤ lam) (hε' : 0 < ε') (hn2 : 2 ≤ n)
    (p₁ : unitInterval) (hp1_pos : 0 < (p₁ : ℝ)) (hp1_lt1 : (p₁ : ℝ) < 1)
    (hp1_lower : (n : ℝ) ^ (-(1 / lam) + 9 * ε') ≤ (p₁ : ℝ))
    (hgap : 400000 * (Real.log ((n : ℝ) ^ k)) ^ 2 * Real.log (Real.exp 1 * (n : ℝ) ^ k) ≤
      (n : ℝ) ^ (3 * (2 * ε')))
    {G₁ : Finset (Finset (Fin n))}
    {H : UniformHypergraph k (Fin n)}
    (hdeg : maxDegree H ≤ Δ) (hdens : oneDensity H ≤ lam)
    (hCoverH : InFamilyH k n Δ ε' (p₁ : ℝ) H →
      ¬ HasSpanningCopy H (G₁ : Set (Finset (Fin n))) →
      (2 / (k : ℝ)) * ((n : ℝ) ^ (-ε') * (n : ℝ)) ≤
        minCoverWeight (completeEdgesFinset k n) (fragmentHypergraphH H G₁)
          ((p₁ : ℝ) / ((n : ℝ) ^ ε') ^ 6)) :
    (∑ G₂ ∈ (completeEdgesFinset k n).powerset.filter
        (fun G₂ => ¬ HasSpanningCopy H ((G₁ ∪ G₂ : Finset (Finset (Fin n))) : Set (Finset (Fin n)))),
      bernProb (completeEdgesFinset k n) (p₁ : ℝ) G₂) ≤
    Real.exp (-(4 / (3 * (k : ℝ))) * (n : ℝ) ^ (1 + 5 * ε')) := by
  classical
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  set V₀ := completeEdgesFinset k n
  by_cases hcont : HasSpanningCopy H (G₁ : Set (Finset (Fin n)))
  · have hempty : V₀.powerset.filter
        (fun G₂ => ¬ HasSpanningCopy H ((G₁ ∪ G₂ : Finset (Finset (Fin n))) : Set (Finset (Fin n)))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro G₂ _
      apply not_not.2
      rcases hcont with ⟨σ, hσ⟩
      exact ⟨σ, fun e he => Finset.mem_coe.2 (Finset.mem_union_left G₂ (Finset.mem_coe.1 (hσ e he)))⟩
    rw [hempty, Finset.sum_empty]
    exact (Real.exp_pos _).le
  · have hfilt_eq :
        V₀.powerset.filter
          (fun G₂ => ¬ HasSpanningCopy H ((G₁ ∪ G₂ : Finset (Finset (Fin n))) : Set (Finset (Fin n)))) =
        indepSets V₀ (fragmentHypergraphH H G₁) := by
      ext G₂
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hG₂, hnot⟩
        exact (not_hasSpanningCopy_union_iff_mem_indepSets H G₁ G₂ hG₂).1 hnot
      · intro hmem
        have hG₂ : G₂ ⊆ V₀ := (mem_indepSets.1 hmem).1
        exact ⟨hG₂, (not_hasSpanningCopy_union_iff_mem_indepSets H G₁ G₂ hG₂).2 hmem⟩
    rw [hfilt_eq]
    change indepProb V₀ (fragmentHypergraphH H G₁) (p₁ : ℝ) ≤ _
    have hℱ : IsHypergraphOn V₀ (fragmentHypergraphH H G₁) :=
      fragmentHypergraphH_isHypergraphOn H G₁ hcont
    have hr1 : 1 ≤ H.edges.card :=
      one_le_card_edges_of_not_hasSpanningCopy H G₁ hcont
    have hbound : ∀ E ∈ fragmentHypergraphH H G₁, E.card ≤ H.edges.card :=
      fun E hE => card_mem_fragmentHypergraphH_le H G₁ hE
    set qn : ℝ := (p₁ : ℝ) / ((n : ℝ) ^ ε') ^ 6
    have hpow6 : ((n : ℝ) ^ ε') ^ 6 = (n : ℝ) ^ (6 * ε') := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ε'), ← Real.rpow_mul hn0.le]
      congr 1; push_cast; ring
    have hqn_pos : 0 < qn := div_pos hp1_pos (pow_pos (Real.rpow_pos_of_pos hn0 ε') 6)
    have hch_le : n.choose k ≤ n ^ k := Nat.choose_le_pow n k
    have h2_le_nk : 2 ≤ n ^ k := by
      calc 2 ≤ 2 ^ 3 := by norm_num
        _ ≤ n ^ 3 := Nat.pow_le_pow_left hn2 3
        _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
    have hN_le : ((max 2 (activeVerts (fragmentHypergraphH H G₁)).card : ℕ) : ℝ) ≤ (n : ℝ) ^ k := by
      have hact_le : (activeVerts (fragmentHypergraphH H G₁)).card ≤ n.choose k := by
        calc (activeVerts (fragmentHypergraphH H G₁)).card
            ≤ V₀.card := Finset.card_le_card (activeVerts_subset hℱ)
          _ = n.choose k := card_completeEdgesFinset k n
      have hmax_le : max 2 (activeVerts (fragmentHypergraphH H G₁)).card ≤ n ^ k :=
        max_le h2_le_nk (hact_le.trans hch_le)
      exact_mod_cast hmax_le
    have hr_le : (H.edges.card : ℝ) ≤ (n : ℝ) ^ k := by
      have h1 : H.edges.card ≤ n.choose k := by
        rw [← card_completeEdgesFinset k n]
        exact Finset.card_le_card fun e he => mem_completeEdgesFinset.2 (H.edge_card e he)
      exact_mod_cast h1.trans hch_le
    have hN_pos : (0 : ℝ) < ((max 2 (activeVerts (fragmentHypergraphH H G₁)).card : ℕ) : ℝ) := by
      have : 2 ≤ max 2 (activeVerts (fragmentHypergraphH H G₁)).card := le_max_left _ _
      exact_mod_cast (by omega : 0 < max 2 (activeVerts (fragmentHypergraphH H G₁)).card)
    have hN_ge1 : (1 : ℝ) ≤ ((max 2 (activeVerts (fragmentHypergraphH H G₁)).card : ℕ) : ℝ) := by
      have : 2 ≤ max 2 (activeVerts (fragmentHypergraphH H G₁)).card := le_max_left _ _
      exact_mod_cast (by omega : 1 ≤ max 2 (activeVerts (fragmentHypergraphH H G₁)).card)
    have hr_pos : (0 : ℝ) < (H.edges.card : ℝ) := by
      exact_mod_cast (by omega : 0 < H.edges.card)
    have hgap_inst :
        min (30 * (H.edges.card : ℝ))
          (400000 * (Real.log ((max 2 (activeVerts (fragmentHypergraphH H G₁)).card : ℕ) : ℝ)) ^ 2 *
            Real.log (Real.exp 1 * (H.edges.card : ℝ))) * qn ≤ (p₁ : ℝ) := by
      have hlogN : Real.log ((max 2 (activeVerts (fragmentHypergraphH H G₁)).card : ℕ) : ℝ) ≤
          Real.log ((n : ℝ) ^ k) := Real.log_le_log hN_pos hN_le
      have hlogN_nonneg : 0 ≤ Real.log ((max 2 (activeVerts (fragmentHypergraphH H G₁)).card : ℕ) : ℝ) :=
        Real.log_nonneg hN_ge1
      have hlogr : Real.log (Real.exp 1 * (H.edges.card : ℝ)) ≤
          Real.log (Real.exp 1 * (n : ℝ) ^ k) :=
        Real.log_le_log (mul_pos (Real.exp_pos 1) hr_pos)
          (mul_le_mul_of_nonneg_left hr_le (Real.exp_pos 1).le)
      have hlogr_nonneg : 0 ≤ Real.log (Real.exp 1 * (H.edges.card : ℝ)) := by
        apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ (H.edges.card : ℝ) := by exact_mod_cast hr1
        have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        nlinarith
      have hpoly_le :
          400000 * (Real.log ((max 2 (activeVerts (fragmentHypergraphH H G₁)).card : ℕ) : ℝ)) ^ 2 *
            Real.log (Real.exp 1 * (H.edges.card : ℝ)) ≤ (n : ℝ) ^ (6 * ε') := by
        calc _ ≤ 400000 * (Real.log ((n : ℝ) ^ k)) ^ 2 * Real.log (Real.exp 1 * (n : ℝ) ^ k) := by
              apply mul_le_mul
              · apply mul_le_mul_of_nonneg_left
                · exact pow_le_pow_left₀ hlogN_nonneg hlogN 2
                · norm_num
              · exact hlogr
              · exact hlogr_nonneg
              · positivity
          _ ≤ (n : ℝ) ^ (3 * (2 * ε')) := hgap
          _ = (n : ℝ) ^ (6 * ε') := by congr 1; ring
      calc min (30 * (H.edges.card : ℝ))
            (400000 * (Real.log ((max 2 (activeVerts (fragmentHypergraphH H G₁)).card : ℕ) : ℝ)) ^ 2 *
              Real.log (Real.exp 1 * (H.edges.card : ℝ))) * qn
          ≤ (400000 * (Real.log ((max 2 (activeVerts (fragmentHypergraphH H G₁)).card : ℕ) : ℝ)) ^ 2 *
              Real.log (Real.exp 1 * (H.edges.card : ℝ))) * qn :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hqn_pos.le
        _ ≤ (n : ℝ) ^ (6 * ε') * qn := mul_le_mul_of_nonneg_right hpoly_le hqn_pos.le
        _ = (p₁ : ℝ) := by
            simp only [qn, hpow6]
            have hne : (n : ℝ) ^ (6 * ε') ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
            field_simp
    have hthm := polylog_cover_probability_ineq_exp V₀ (fragmentHypergraphH H G₁)
      hℱ H.edges.card hr1 hbound qn (p₁ : ℝ) hqn_pos hp1_pos hp1_lt1 hgap_inst
    have htau_ge : (2 / (k : ℝ)) * ((n : ℝ) ^ (-ε') * (n : ℝ)) ≤
        minCoverWeight V₀ (fragmentHypergraphH H G₁) qn :=
      hCoverH (inFamilyH_of_oneDensity hk hlam hε' hn2 hp1_lower hdeg hdens) hcont
    refine hthm.trans (Real.exp_le_exp.2 ?_)
    have hratio : 2 * (p₁ : ℝ) / (3 * qn) = (2 / 3) * (n : ℝ) ^ (6 * ε') := by
      simp only [qn, hpow6]
      have hpne : (p₁ : ℝ) ≠ 0 := hp1_pos.ne'
      have hne : (n : ℝ) ^ (6 * ε') ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
      field_simp
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hexp_prod :
        (2 / 3) * (n : ℝ) ^ (6 * ε') * ((2 / (k : ℝ)) * ((n : ℝ) ^ (-ε') * (n : ℝ))) =
          (4 / (3 * (k : ℝ))) * (n : ℝ) ^ (1 + 5 * ε') := by
      have h1 : (n : ℝ) ^ (6 * ε') * (n : ℝ) ^ (-ε') * (n : ℝ) = (n : ℝ) ^ (1 + 5 * ε') := by
        rw [← Real.rpow_add hn0, ← Real.rpow_add_one hn0.ne']
        congr 1; ring
      calc (2 / 3) * (n : ℝ) ^ (6 * ε') * ((2 / (k : ℝ)) * ((n : ℝ) ^ (-ε') * (n : ℝ)))
          = (4 / (3 * (k : ℝ))) * ((n : ℝ) ^ (6 * ε') * (n : ℝ) ^ (-ε') * (n : ℝ)) := by
              field_simp; ring
        _ = (4 / (3 * (k : ℝ))) * (n : ℝ) ^ (1 + 5 * ε') := by rw [h1]
    have hprod_le :
        (4 / (3 * (k : ℝ))) * (n : ℝ) ^ (1 + 5 * ε') ≤
          (2 * (p₁ : ℝ) / (3 * qn)) * minCoverWeight V₀ (fragmentHypergraphH H G₁) qn := by
      rw [hratio, ← hexp_prod]
      exact mul_le_mul_of_nonneg_left htau_ge (by positivity)
    linarith

/-- Per-`n` two-round union bound on failure of universality at density `pStar`. -/
private lemma badEvent_real_le_union
    {k n Δ : ℕ} {lam ε' : ℝ} (hk : 3 ≤ k) (hlam : 1 ≤ lam) (hε' : 0 < ε')
    (hn3 : 3 ≤ n) (hnΔ : Δ + 1 ≤ n)
    (p₁ pStar : unitInterval)
    (hrel : (pStar : ℝ) = 1 - (1 - (p₁ : ℝ)) * (1 - (p₁ : ℝ)))
    (hp1_pos : 0 < (p₁ : ℝ)) (hp1_lt1 : (p₁ : ℝ) < 1)
    (hp1_lower : (n : ℝ) ^ (-(1 / lam) + 9 * ε') ≤ (p₁ : ℝ))
    (hgap : 400000 * (Real.log ((n : ℝ) ^ k)) ^ 2 * Real.log (Real.exp 1 * (n : ℝ) ^ k) ≤
      (n : ℝ) ^ (3 * (2 * ε')))
    (hGoodCover : ∀ G₁, G₁ ⊆ completeEdgesFinset k n →
      HasLayerExtEvent k n Δ ε' (p₁ : ℝ) G₁ →
      ∀ H : UniformHypergraph k (Fin n), InFamilyH k n Δ ε' (p₁ : ℝ) H →
        ¬ HasSpanningCopy H (G₁ : Set (Finset (Fin n))) →
        (2 / (k : ℝ)) * ((n : ℝ) ^ (-ε') * (n : ℝ)) ≤
          minCoverWeight (completeEdgesFinset k n) (fragmentHypergraphH H G₁)
            ((p₁ : ℝ) / ((n : ℝ) ^ ε') ^ 6)) :
    (binomialRandomHypergraph k n pStar).real
        { G : Set (Finset (Fin n)) | ¬ IsUniversal k n Δ lam G } ≤
      layerExtFailProb k n Δ ε' (p₁ : ℝ) +
        Real.exp (((Δ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ) -
          (4 / (3 * (k : ℝ))) * (n : ℝ) ^ (1 + 5 * ε')) := by
  have hn2 : 2 ≤ n := by omega
  let bad : Set (Set (Finset (Fin n))) :=
    { G : Set (Finset (Fin n)) | ¬ IsUniversal k n Δ lam G }
  rw [binomialRandomHypergraph_two_round p₁ pStar hrel bad]
  set V₀ := completeEdgesFinset k n
  rw [← Finset.sum_filter_add_sum_filter_not V₀.powerset
    (fun G₁ => HasLayerExtEvent k n Δ ε' (p₁ : ℝ) G₁)]
  rw [add_comm]
  apply add_le_add
  · unfold layerExtFailProb
    refine Finset.sum_le_sum fun G₁ _ => ?_
    have hinner_le1 :
        (∑ G₂ ∈ V₀.powerset.filter (fun G₂ => ((G₁ ∪ G₂ : Finset _) : Set _) ∈ bad),
          bernProb V₀ (p₁ : ℝ) G₂) ≤ 1 := by
      calc _ ≤ ∑ G₂ ∈ V₀.powerset, bernProb V₀ (p₁ : ℝ) G₂ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun G₂ _ _ => bernProb_nonneg V₀ p₁.2.1 p₁.2.2 G₂)
        _ = 1 := sum_bernProb V₀ (p₁ : ℝ)
    simpa [mul_one] using mul_le_mul_of_nonneg_left hinner_le1
      (bernProb_nonneg V₀ p₁.2.1 p₁.2.2 G₁)
  · set B : ℝ := Real.exp (((Δ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ) -
      (4 / (3 * (k : ℝ))) * (n : ℝ) ^ (1 + 5 * ε'))
    have hB_nonneg : 0 ≤ B := (Real.exp_pos _).le
    have hgood_inner : ∀ G₁ ∈ V₀.powerset.filter (fun G₁ => HasLayerExtEvent k n Δ ε' (p₁ : ℝ) G₁),
        (∑ G₂ ∈ V₀.powerset.filter (fun G₂ => ((G₁ ∪ G₂ : Finset _) : Set _) ∈ bad),
          bernProb V₀ (p₁ : ℝ) G₂) ≤ B := by
      intro G₁ hG₁
      have hG₁_sub : G₁ ⊆ V₀ := Finset.mem_powerset.1 (Finset.mem_filter.1 hG₁).1
      have hG₁_ext : HasLayerExtEvent k n Δ ε' (p₁ : ℝ) G₁ := (Finset.mem_filter.1 hG₁).2
      let 𝒰 : Finset (UniformHypergraph k (Fin n)) :=
        (allHypergraphs k n).filter fun H => maxDegree H ≤ Δ ∧ oneDensity H ≤ lam
      have hsub_union :
          V₀.powerset.filter (fun G₂ => ((G₁ ∪ G₂ : Finset _) : Set _) ∈ bad) ⊆
            𝒰.biUnion (fun H => V₀.powerset.filter fun G₂ =>
              ¬ HasSpanningCopy H ((G₁ ∪ G₂ : Finset _) : Set _)) := by
        intro G₂ hG₂
        simp only [Finset.mem_filter, Finset.mem_powerset, bad, Set.mem_ofPred_eq,
          IsUniversal, not_forall] at hG₂
        rcases hG₂ with ⟨hG₂V, H, hdeg, hdens, hnot⟩
        exact Finset.mem_biUnion.2 ⟨H,
          Finset.mem_filter.2 ⟨mem_allHypergraphs H, hdeg, hdens⟩,
          Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hG₂V, hnot⟩⟩
      have hbiUnion_le : ∀ (s : Finset (UniformHypergraph k (Fin n)))
          (t : UniformHypergraph k (Fin n) → Finset (Finset (Finset (Fin n)))),
          ∑ G₂ ∈ s.biUnion t, bernProb V₀ (p₁ : ℝ) G₂ ≤
            ∑ H ∈ s, ∑ G₂ ∈ t H, bernProb V₀ (p₁ : ℝ) G₂ := by
        intro s t
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha, ← Finset.union_sdiff_self_eq_union,
            Finset.sum_union Finset.disjoint_sdiff]
          have hsdiff :
              ∑ G₂ ∈ s.biUnion t \ t a, bernProb V₀ (p₁ : ℝ) G₂ ≤
                ∑ G₂ ∈ s.biUnion t, bernProb V₀ (p₁ : ℝ) G₂ :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              (fun G₂ _ _ => bernProb_nonneg V₀ p₁.2.1 p₁.2.2 G₂)
          exact add_le_add le_rfl (hsdiff.trans ih)
      calc (∑ G₂ ∈ V₀.powerset.filter (fun G₂ => ((G₁ ∪ G₂ : Finset _) : Set _) ∈ bad),
              bernProb V₀ (p₁ : ℝ) G₂)
          ≤ ∑ G₂ ∈ 𝒰.biUnion (fun H => V₀.powerset.filter fun G₂ =>
              ¬ HasSpanningCopy H ((G₁ ∪ G₂ : Finset _) : Set _)),
              bernProb V₀ (p₁ : ℝ) G₂ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_union
              (fun G₂ _ _ => bernProb_nonneg V₀ p₁.2.1 p₁.2.2 G₂)
        _ ≤ ∑ H ∈ 𝒰, ∑ G₂ ∈ V₀.powerset.filter (fun G₂ =>
              ¬ HasSpanningCopy H ((G₁ ∪ G₂ : Finset _) : Set _)),
              bernProb V₀ (p₁ : ℝ) G₂ :=
            hbiUnion_le 𝒰 _
        _ ≤ ∑ _H ∈ 𝒰, Real.exp (-(4 / (3 * (k : ℝ))) * (n : ℝ) ^ (1 + 5 * ε')) := by
            refine Finset.sum_le_sum fun H hH => ?_
            rcases (Finset.mem_filter.1 hH).2 with ⟨hdeg, hdens⟩
            exact second_round_per_hypergraph_le hk hlam hε' hn2 p₁ hp1_pos hp1_lt1
              hp1_lower hgap hdeg hdens (hGoodCover G₁ hG₁_sub hG₁_ext H)
        _ = (𝒰.card : ℝ) * Real.exp (-(4 / (3 * (k : ℝ))) * (n : ℝ) ^ (1 + 5 * ε')) := by simp
        _ ≤ (((allHypergraphs k n).filter (fun H => maxDegree H ≤ Δ)).card : ℝ) *
              Real.exp (-(4 / (3 * (k : ℝ))) * (n : ℝ) ^ (1 + 5 * ε')) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            have h𝒰_sub : 𝒰 ⊆ (allHypergraphs k n).filter (fun H => maxDegree H ≤ Δ) := by
              intro H hH
              exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hH).1, (Finset.mem_filter.1 hH).2.1⟩
            exact_mod_cast Finset.card_le_card h𝒰_sub
        _ ≤ Real.exp (((Δ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ)) *
              Real.exp (-(4 / (3 * (k : ℝ))) * (n : ℝ) ^ (1 + 5 * ε')) :=
            mul_le_mul_of_nonneg_right (card_maxDegree_le_exp hk hn3 hnΔ) (Real.exp_pos _).le
        _ = B := by
            rw [← Real.exp_add]
            congr 1; ring
    refine le_trans (Finset.sum_le_sum fun G₁ hG₁ =>
      mul_le_mul_of_nonneg_left (by
        convert hgood_inner G₁ hG₁ using 2
        ext G₂; simp)
        (bernProb_nonneg V₀ p₁.2.1 p₁.2.2 G₁)) ?_
    calc (∑ G₁ ∈ V₀.powerset.filter (fun G₁ => HasLayerExtEvent k n Δ ε' (p₁ : ℝ) G₁),
            bernProb V₀ (p₁ : ℝ) G₁ * B)
        = (∑ G₁ ∈ V₀.powerset.filter (fun G₁ => HasLayerExtEvent k n Δ ε' (p₁ : ℝ) G₁),
            bernProb V₀ (p₁ : ℝ) G₁) * B :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * B := by
          apply mul_le_mul_of_nonneg_right _ hB_nonneg
          calc ∑ G₁ ∈ V₀.powerset.filter (fun G₁ => HasLayerExtEvent k n Δ ε' (p₁ : ℝ) G₁),
                bernProb V₀ (p₁ : ℝ) G₁
              ≤ ∑ G₁ ∈ V₀.powerset, bernProb V₀ (p₁ : ℝ) G₁ :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun G₁ _ _ => bernProb_nonneg V₀ p₁.2.1 p₁.2.2 G₁)
            _ = 1 := sum_bernProb V₀ (p₁ : ℝ)
      _ = B := one_mul B

end SecondRoundAndUnion

/-! ## Section 5: Master Theorem (`main_target_of_preEmbed_and_cover`) -/

/-- Section 5 master theorem parameterized by Lemma A (probabilistic + deterministic) and
Lemma B (deterministic cover-weight lower bound). -/
theorem main_target_of_preEmbed_and_cover
    (hPreEmbedProb : ∀ {k n Δ : ℕ} {ε' p₁ : ℝ},
      3 ≤ k → 1 ≤ Δ → 0 < ε' → ε' ≤ 1 / 20 → paramN0 k Δ ε' ≤ n → 0 < p₁ → p₁ < 1 →
      layerExtFailProb k n Δ ε' p₁ ≤
        Real.exp (-(1 / 4 : ℝ) * ((n : ℝ) ^ ε') ^ 4))
    (hPreEmbedDet : ∀ {k n Δ : ℕ} {ε' p₁ : ℝ},
      3 ≤ k → 1 ≤ Δ → 0 < ε' → ε' ≤ 1 / 20 → paramN0 k Δ ε' ≤ n → 0 < p₁ → p₁ < 1 →
      ∀ G₁, HasLayerExtEvent k n Δ ε' p₁ G₁ →
      ∀ H : UniformHypergraph k (Fin n), InFamilyH k n Δ ε' p₁ H →
        IsPreEmbedGood k n (paramK k Δ ε') (paramD k Δ ε') ε' p₁
          ((n : ℝ) ^ (-ε') * (n : ℝ)) H G₁)
    (hCoverBound : ∀ {k n Δ : ℕ} {ε' p₁ : ℝ},
      3 ≤ k → 1 ≤ Δ → 0 < ε' → ε' ≤ 1 / 20 → paramN0 k Δ ε' ≤ n → 0 < p₁ → p₁ < 1 →
      ∀ H : UniformHypergraph k (Fin n), InFamilyH k n Δ ε' p₁ H →
      ∀ G₁, G₁ ⊆ completeEdgesFinset k n →
        IsPreEmbedGood k n (paramK k Δ ε') (paramD k Δ ε') ε' p₁
          ((n : ℝ) ^ (-ε') * (n : ℝ)) H G₁ →
        ¬ HasSpanningCopy H (G₁ : Set (Finset (Fin n))) →
        (2 / (k : ℝ)) * ((n : ℝ) ^ (-ε') * (n : ℝ)) ≤
          minCoverWeight (completeEdgesFinset k n) (fragmentHypergraphH H G₁)
            (p₁ / ((n : ℝ) ^ ε') ^ 6))
    (k Delta : ℕ) (hk : 3 ≤ k) (hDelta : 2 ≤ Delta)
    (lam eps : ℝ) (hlam : 1 ≤ lam) (heps : 0 < eps)
    (p : ℕ → unitInterval)
    (hp : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (-(1 / lam) + eps) ≤ (p n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ =>
        (binomialRandomHypergraph k n (p n)).real
          { G : Set (Finset (Fin n)) | IsUniversal k n Delta lam G })
      Filter.atTop (nhds 1) := by
  -- Step 1: Monotone density normalization and exact two-round coupling.
  have hDelta1 : 1 ≤ Delta := by omega
  have hlam_pos : (0 : ℝ) < lam := by linarith
  set ε₀ : ℝ := min eps (min (1 / (2 * lam)) (1 / 2))
  have hε₀_pos : 0 < ε₀ := lt_min heps (lt_min (by positivity) (by norm_num))
  have hε₀_le_eps : ε₀ ≤ eps := min_le_left _ _
  have hε₀_le_half_lam : ε₀ ≤ 1 / (2 * lam) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε₀_le_half : ε₀ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hexp_le : -(1 / lam) + ε₀ ≤ -(1 / (2 * lam)) := by
    have : 1 / lam = 2 * (1 / (2 * lam)) := by field_simp
    linarith
  have hexp_neg : -(1 / lam) + ε₀ < 0 :=
    lt_of_le_of_lt hexp_le (neg_lt_zero.2 (by positivity))
  set ε' : ℝ := ε₀ / 10
  have hε'_pos : 0 < ε' := by positivity
  have hε'_le : ε' ≤ 1 / 20 := by
    dsimp only [ε']
    linarith
  have hpStar_mem : ∀ n : ℕ, (if 2 ≤ n then (n : ℝ) ^ (-(1 / lam) + ε₀) else 0) ∈ unitInterval := by
    intro n
    split_ifs with hn
    · have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      refine ⟨Real.rpow_nonneg (by positivity) _, ?_⟩
      exact Real.rpow_le_one_of_one_le_of_nonpos hn1.le hexp_neg.le
    · exact ⟨le_rfl, zero_le_one⟩
  let pStar : ℕ → unitInterval := fun n =>
    ⟨if 2 ≤ n then (n : ℝ) ^ (-(1 / lam) + ε₀) else 0, hpStar_mem n⟩
  have hpOne_mem : ∀ n : ℕ, 1 - Real.sqrt (1 - (pStar n : ℝ)) ∈ unitInterval := by
    intro n
    have h0 : 0 ≤ (pStar n : ℝ) := (pStar n).2.1
    have h1 : (pStar n : ℝ) ≤ 1 := (pStar n).2.2
    have hsq1 : Real.sqrt (1 - (pStar n : ℝ)) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    have hsq0 : 0 ≤ Real.sqrt (1 - (pStar n : ℝ)) := Real.sqrt_nonneg _
    exact ⟨by linarith, by linarith⟩
  let pOne : ℕ → unitInterval := fun n => ⟨1 - Real.sqrt (1 - (pStar n : ℝ)), hpOne_mem n⟩
  have hrel : ∀ n : ℕ, (pStar n : ℝ) = 1 - (1 - (pOne n : ℝ)) * (1 - (pOne n : ℝ)) := by
    intro n
    have h1 : 0 ≤ 1 - (pStar n : ℝ) := sub_nonneg.2 (pStar n).2.2
    change (pStar n : ℝ) = 1 - (1 - (1 - Real.sqrt (1 - (pStar n : ℝ)))) *
      (1 - (1 - Real.sqrt (1 - (pStar n : ℝ))))
    ring_nf
    rw [Real.sq_sqrt h1]
    ring
  have hpOne_bounds : ∀ n : ℕ, (pStar n : ℝ) / 2 ≤ (pOne n : ℝ) ∧ (pOne n : ℝ) ≤ (pStar n : ℝ) := by
    intro n
    have hr := hrel n
    have h0 : 0 ≤ (pOne n : ℝ) := (pOne n).2.1
    have h1 : (pOne n : ℝ) ≤ 1 := (pOne n).2.2
    constructor <;> nlinarith
  have hpStar_pos : ∀ n : ℕ, 2 ≤ n → 0 < (pStar n : ℝ) := by
    intro n hn
    change 0 < if 2 ≤ n then (n : ℝ) ^ (-(1 / lam) + ε₀) else 0
    simp only [hn, ↓reduceIte]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hpStar_lt1 : ∀ n : ℕ, 2 ≤ n → (pStar n : ℝ) < 1 := by
    intro n hn
    change (if 2 ≤ n then (n : ℝ) ^ (-(1 / lam) + ε₀) else 0) < 1
    simp only [hn, ↓reduceIte]
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact Real.rpow_lt_one_of_one_lt_of_neg hn1 hexp_neg
  have hpOne_lt1 : ∀ n : ℕ, 2 ≤ n → (pOne n : ℝ) < 1 := by
    intro n hn
    exact lt_of_le_of_lt (hpOne_bounds n).2 (hpStar_lt1 n hn)
  have hpStar_le_p : ∀ᶠ n : ℕ in Filter.atTop, (pStar n : ℝ) ≤ (p n : ℝ) := by
    filter_upwards [hp, Filter.eventually_ge_atTop 2] with n hpn hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hle : (pStar n : ℝ) ≤ (n : ℝ) ^ (-(1 / lam) + eps) := by
      change (if 2 ≤ n then (n : ℝ) ^ (-(1 / lam) + ε₀) else 0) ≤ _
      simp only [hn, ↓reduceIte]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    exact hle.trans hpn
  -- Step 2: Eventual two-round union bound via `badEvent_real_le_union` + Lemma A & Lemma B.
  have hpow_ge2 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ (n : ℝ) ^ ε' := by
    have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ε') Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hε'_pos).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (Filter.eventually_ge_atTop 2)
  have hpolylog := eventually_polylog_le_rpow (k := k) (by omega) (c := 2 * ε') (by positivity)
  let badEvent : ∀ n : ℕ, Set (Set (Finset (Fin n))) := fun n =>
    { G : Set (Finset (Fin n)) | ¬ IsUniversal k n Delta lam G }
  have hbad_le : ∀ᶠ n : ℕ in Filter.atTop,
      (binomialRandomHypergraph k n (pStar n)).real (badEvent n) ≤
        Real.exp (-(1 / 4 : ℝ) * ((n : ℝ) ^ ε') ^ 4) +
          Real.exp (((Delta : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ) -
            (4 / (3 * (k : ℝ))) * (n : ℝ) ^ (1 + 5 * ε')) := by
    filter_upwards [hpow_ge2, hpolylog,
      Filter.eventually_ge_atTop (max (paramN0 k Delta ε') (max 3 (Delta + 1)))] with n h2 hgap hnmax
    have hnN0 : paramN0 k Delta ε' ≤ n := le_trans (le_max_left _ _) hnmax
    have hn3 : 3 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnmax)
    have hnΔ : Delta + 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnmax)
    have hn2 : 2 ≤ n := by omega
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hp1_pos : 0 < (pOne n : ℝ) := by linarith [hpStar_pos n hn2, (hpOne_bounds n).1]
    have hp1_lt1 : (pOne n : ℝ) < 1 := hpOne_lt1 n hn2
    have hp1_lower : (n : ℝ) ^ (-(1 / lam) + 9 * ε') ≤ (pOne n : ℝ) := by
      have hsplit : (pStar n : ℝ) = (n : ℝ) ^ ε' * (n : ℝ) ^ (-(1 / lam) + 9 * ε') := by
        change (if 2 ≤ n then (n : ℝ) ^ (-(1 / lam) + ε₀) else 0) = _
        simp only [hn2, ↓reduceIte]
        rw [← Real.rpow_add hn0]
        congr 1; simp only [ε']; ring
      have hhalf : (1 : ℝ) ≤ (n : ℝ) ^ ε' / 2 := by linarith
      calc (n : ℝ) ^ (-(1 / lam) + 9 * ε')
          = 1 * (n : ℝ) ^ (-(1 / lam) + 9 * ε') := (one_mul _).symm
        _ ≤ ((n : ℝ) ^ ε' / 2) * (n : ℝ) ^ (-(1 / lam) + 9 * ε') :=
            mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hn0.le _)
        _ = (pStar n : ℝ) / 2 := by rw [hsplit]; ring
        _ ≤ (pOne n : ℝ) := (hpOne_bounds n).1
    have hunion := badEvent_real_le_union hk hlam hε'_pos hn3 hnΔ (pOne n) (pStar n) (hrel n)
      hp1_pos hp1_lt1 hp1_lower hgap
      (fun G₁ hG₁_sub hG₁_ext H hH hnot =>
        hCoverBound hk hDelta1 hε'_pos hε'_le hnN0 hp1_pos hp1_lt1 H hH G₁ hG₁_sub
          (hPreEmbedDet hk hDelta1 hε'_pos hε'_le hnN0 hp1_pos hp1_lt1 G₁ hG₁_ext H hH) hnot)
    have hfail := hPreEmbedProb hk hDelta1 hε'_pos hε'_le hnN0 hp1_pos hp1_lt1
    linarith
  -- Step 3: Conclude Pr_{G ~ G^(k)(n, p(n))}(IsUniversal k n Delta lam G) → 1.
  have hrhs_tendsto :
      Filter.Tendsto
        (fun n : ℕ =>
          Real.exp (-(1 / 4 : ℝ) * ((n : ℝ) ^ ε') ^ 4) +
            Real.exp (((Delta : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ) -
              (4 / (3 * (k : ℝ))) * (n : ℝ) ^ (1 + 5 * ε')))
        Filter.atTop (nhds 0) := by
    have h1 := tendsto_first_round_fail_exp hε'_pos
    have h2 := tendsto_union_bound_exp (k := k) (Δ := Delta) (by omega) (α := 5 * ε') (by positivity)
    simpa using h1.add h2
  have hbad_tendsto :
      Filter.Tendsto
        (fun n : ℕ => (binomialRandomHypergraph k n (pStar n)).real (badEvent n))
        Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tendsto
      (Filter.Eventually.of_forall fun _ => MeasureTheory.measureReal_nonneg) hbad_le
  have hstar_tendsto :
      Filter.Tendsto
        (fun n : ℕ =>
          (binomialRandomHypergraph k n (pStar n)).real
            { G : Set (Finset (Fin n)) | IsUniversal k n Delta lam G })
        Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto
        (fun n : ℕ => 1 - (binomialRandomHypergraph k n (pStar n)).real (badEvent n))
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad_tendsto
    refine h1.congr fun n => ?_
    have hsum := binomialRandomHypergraph_real_compl (k := k) (n := n) (pStar n)
      { G : Set (Finset (Fin n)) | IsUniversal k n Delta lam G }
    have hcompl :
        ({ G : Set (Finset (Fin n)) | IsUniversal k n Delta lam G } : Set (Set (Finset (Fin n))))ᶜ =
          badEvent n := rfl
    rw [hcompl] at hsum
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hstar_tendsto tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun n =>
      binomialRandomHypergraph_real_le_one (p n)
        { G : Set (Finset (Fin n)) | IsUniversal k n Delta lam G })
  filter_upwards [hpStar_le_p] with n hle
  exact binomialRandomHypergraph_mono_of_upward (pStar n) (p n) hle
    { G : Set (Finset (Fin n)) | IsUniversal k n Delta lam G }
    (fun _ _ hG hU => isUniversal_upward hG hU)

end HypergraphSpanning1DensityUniversality
