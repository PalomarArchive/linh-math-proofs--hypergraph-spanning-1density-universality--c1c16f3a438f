module

public import Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

/-!
# HypergraphBase: Shared Hypergraph, Hard-Core, Cover-Weight, and Thinning Definitions

This module provides the shared finite-set hypergraph definitions and basic combinatorial
identities used throughout Sections 2–5 of the formalization:
- Hypergraphs (`IsHypergraphOn`), antichains (`IsAntichainOn`), inclusion-minimal families
  (`minFamily`), independent sets (`indepSets`), and active vertex sets (`activeVerts`).
- Hard-core model quantities at density `ρ ∈ (0, 1)`: activity `activity`, partition function
  `hcPartition`, hard-core law `hcProb`, Bernoulli subset law `bernProb`, independent-set
  probability `indepProb`, log-probability `negLogIndep`, blocked set `blockedSet`,
  marginals `hcMarg`, vertex blocking probabilities `blockProb`, expected blocked vertices
  `expectedBlocked`, and normalized hard-core slack `hcSlack`.
- Minimum integral cover weight `minCoverWeight` (`IsCover` and `coverWeight`).
- `γ`-thinning primitives (`thinNextDensity`, `thinLaw`, `thinRemVerts`, `thinRemHyp`),
  outer-tree leaves (`OuterLeaf`), and prefix binomial sum (`binomLe`).
-/

@[expose] public section

namespace HypergraphSpanning1DensityUniversality

open scoped BigOperators

section HypergraphDefs

variable {α : Type*} [DecidableEq α]

/-- `IsHypergraphOn V ℋ` states that `ℋ` is a hypergraph on `V` with no empty hyperedges
($\mathcal{H} \subseteq 2^V \setminus \{\emptyset\}$). -/
def IsHypergraphOn (V : Finset α) (ℋ : Finset (Finset α)) : Prop :=
  ∀ E ∈ ℋ, E.Nonempty ∧ E ⊆ V

/-- `IsAntichainOn V ℋ` states that `ℋ` is an antichain on `V` with no empty hyperedges. -/
def IsAntichainOn (V : Finset α) (ℋ : Finset (Finset α)) : Prop :=
  IsHypergraphOn V ℋ ∧ ∀ E₁ ∈ ℋ, ∀ E₂ ∈ ℋ, E₁ ⊆ E₂ → E₁ = E₂

/-- The inclusion-minimal elements $\operatorname{Min}(\mathcal{A})$ of a finite set family. -/
def minFamily (𝒜 : Finset (Finset α)) : Finset (Finset α) :=
  𝒜.filter fun A => ∀ A' ∈ 𝒜, A' ⊆ A → A' = A

/-- The family of independent sets $\mathcal{I}_V(\mathcal{H})$ of `ℋ` inside `V`. -/
def indepSets (V : Finset α) (ℋ : Finset (Finset α)) : Finset (Finset α) :=
  V.powerset.filter fun Y => ∀ E ∈ ℋ, ¬ E ⊆ Y

/-- The active vertex set $V_{\mathrm{act}}(\mathcal{F}) = \bigcup_{E \in \mathcal{F}} E$. -/
def activeVerts (ℱ : Finset (Finset α)) : Finset α :=
  ℱ.biUnion id

/-- The hard-core fugacity $\lambda_\rho = \rho / (1 - \rho)$. -/
noncomputable def activity (ρ : ℝ) : ℝ :=
  ρ / (1 - ρ)

/-- The hard-core partition function $Z_{\mathcal{H}}(\lambda_\rho) = \sum_{Y \in \mathcal{I}(\mathcal{H})} \lambda_\rho^{|Y|}$. -/
noncomputable def hcPartition (V : Finset α) (ℋ : Finset (Finset α)) (ρ : ℝ) : ℝ :=
  ∑ Y ∈ indepSets V ℋ, (activity ρ) ^ Y.card

/-- The hard-core probability measure $\mu_\rho^{\mathcal{H}}(Y) = \lambda_\rho^{|Y|} / Z_{\mathcal{H}}(\lambda_\rho)$
on $\mathcal{I}_V(\mathcal{H})$ (extended by `0` outside $\mathcal{I}_V(\mathcal{H})$). -/
noncomputable def hcProb (V : Finset α) (ℋ : Finset (Finset α)) (ρ : ℝ) (Y : Finset α) : ℝ :=
  if Y ∈ indepSets V ℋ then (activity ρ) ^ Y.card / hcPartition V ℋ ρ else 0

/-- The product Bernoulli($\rho$) subset weight $V_\rho(Y) = \rho^{|Y|}(1-\rho)^{|V|-|Y|}$ on $2^V$. -/
noncomputable def bernProb (V : Finset α) (ρ : ℝ) (Y : Finset α) : ℝ :=
  if Y ⊆ V then ρ ^ Y.card * (1 - ρ) ^ (V.card - Y.card) else 0

/-- The probability $\Pr(V_\rho(V) \in \mathcal{I}_V(\mathcal{H}))$. -/
noncomputable def indepProb (V : Finset α) (ℋ : Finset (Finset α)) (ρ : ℝ) : ℝ :=
  ∑ Y ∈ indepSets V ℋ, bernProb V ρ Y

/-- The negative log-probability $M_\rho(\mathcal{H}) = -\ln \Pr(V_\rho(V) \in \mathcal{I}_V(\mathcal{H}))$. -/
noncomputable def negLogIndep (V : Finset α) (ℋ : Finset (Finset α)) (ρ : ℝ) : ℝ :=
  - Real.log (indepProb V ℋ ρ)

/-- The blocked vertex set $U_{\mathcal{H}}(Y) = \{u \in V \setminus Y : Y \cup \{u\} \notin \mathcal{I}_V(\mathcal{H})\}$. -/
def blockedSet (V : Finset α) (ℋ : Finset (Finset α)) (Y : Finset α) : Finset α :=
  (V \ Y).filter fun u => insert u Y ∉ indepSets V ℋ

/-- The marginal probability $p_I^{\mathcal{H}, \rho} = \Pr_{Y \sim \mu_\rho^{\mathcal{H}}}(I \subseteq Y)$. -/
noncomputable def hcMarg (V : Finset α) (ℋ : Finset (Finset α)) (ρ : ℝ) (I : Finset α) : ℝ :=
  ∑ Y ∈ (indepSets V ℋ).filter (I ⊆ ·), hcProb V ℋ ρ Y

/-- The vertex blocking probability $b_v(\mathcal{H}, \rho) = \Pr_{Y \sim \mu_\rho^{\mathcal{H}}}(v \in U_{\mathcal{H}}(Y))$. -/
noncomputable def blockProb (V : Finset α) (ℋ : Finset (Finset α)) (ρ : ℝ) (v : α) : ℝ :=
  ∑ Y ∈ (indepSets V ℋ).filter (fun Y => v ∈ blockedSet V ℋ Y), hcProb V ℋ ρ Y

/-- The expected number of blocked vertices $B_\rho(\mathcal{H}) = \mathbb{E}_{\mu_\rho^{\mathcal{H}}}[|U_{\mathcal{H}}(Y)|]$. -/
noncomputable def expectedBlocked (V : Finset α) (ℋ : Finset (Finset α)) (ρ : ℝ) : ℝ :=
  ∑ Y ∈ indepSets V ℋ, hcProb V ℋ ρ Y * (blockedSet V ℋ Y).card

/-- The normalized hard-core slack $\widetilde{D}(\mathcal{H}, \rho) = B_\rho(\mathcal{H}) - \frac{M_\rho(\mathcal{H})}{-\ln(1 - \rho)}$. -/
noncomputable def hcSlack (V : Finset α) (ℋ : Finset (Finset α)) (ρ : ℝ) : ℝ :=
  expectedBlocked V ℋ ρ - negLogIndep V ℋ ρ / (- Real.log (1 - ρ))

/-- `IsCover 𝒞 ℱ` holds when every hyperedge `E ∈ ℱ` contains a non-empty hyperedge `C ∈ 𝒞`. -/
def IsCover {α : Type*} (𝒞 ℱ : Finset (Finset α)) : Prop :=
  ∀ E ∈ ℱ, ∃ C ∈ 𝒞, C.Nonempty ∧ C ⊆ E

/-- The `q`-weight `w_q(𝒞) = ∑_{C ∈ 𝒞} q^{|C|}` of a finite hypergraph `𝒞`. -/
def coverWeight {α : Type*} (q : ℝ) (𝒞 : Finset (Finset α)) : ℝ :=
  ∑ C ∈ 𝒞, q ^ C.card

/-- All valid covers of `ℱ` consisting of nonempty subsets of `V`. -/
noncomputable def validCovers (V : Finset α) (ℱ : Finset (Finset α)) :
    Finset (Finset (Finset α)) :=
  open Classical in
  (V.powerset.erase ∅).powerset.filter fun 𝒞 => IsCover 𝒞 ℱ

/-- The minimum integral cover weight $\tau_q(\mathcal{F})$ over covers inside $2^V \setminus \{\emptyset\}$. -/
noncomputable def minCoverWeight (V : Finset α) (ℱ : Finset (Finset α)) (q : ℝ) : ℝ :=
  if h : (validCovers V ℱ).Nonempty then
    ((validCovers V ℱ).image (coverWeight q)).min' (h.image _)
  else 0

/-- The thinned residual density $\rho' = \frac{(1 - \gamma)\rho}{1 - \gamma\rho}$. -/
noncomputable def thinNextDensity (ρ γ : ℝ) : ℝ :=
  (1 - γ) * ρ / (1 - γ * ρ)

/-- The $\gamma$-thinned marginal law $\nu_\gamma(A)$ on $\mathcal{I}_V(\mathcal{H})$
(extended by `0` outside $\mathcal{I}_V(\mathcal{H})$). -/
noncomputable def thinLaw (V : Finset α) (ℋ : Finset (Finset α)) (ρ γ : ℝ) (A : Finset α) : ℝ :=
  if A ∈ indepSets V ℋ then
    ∑ Y ∈ (indepSets V ℋ).filter (A ⊆ ·),
      hcProb V ℋ ρ Y * γ ^ A.card * (1 - γ) ^ (Y.card - A.card)
  else 0

/-- Residual ground vertex set $V_A = V \setminus (A \cup U_{\mathcal{H}}(A))$ after $\gamma$-thinning. -/
def thinRemVerts (V : Finset α) (ℋ : Finset (Finset α)) (A : Finset α) : Finset α :=
  V \ (A ∪ blockedSet V ℋ A)

/-- Residual hypergraph $\mathcal{H}_A = \{F \in \operatorname{Min}\{E \setminus A : E \in \mathcal{H}\} : |F| \ge 2\}$. -/
def thinRemHyp (ℋ : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  (minFamily (ℋ.image (· \ A))).filter fun F => 2 ≤ F.card

/-- A leaf state of the 2-rule outer decision tree (Theorem 3.3). -/
structure OuterLeaf (α : Type*) where
  prob : ℝ
  V : Finset α
  ℋ : Finset (Finset α)
  C : Finset α
  D : Finset α

/-- Prefix binomial sum $\binom{n}{\le j} = \sum_{b=0}^{j} \binom{n}{b}$. -/
def binomLe (n j : ℕ) : ℕ :=
  ∑ b ∈ Finset.range (j + 1), n.choose b

end HypergraphDefs

/-! ## Basic Combinatorial & Hard-Core Lemmas -/

section BasicLemmas

variable {α : Type*} [DecidableEq α]

lemma isHypergraphOn_empty (V : Finset α) : IsHypergraphOn V ∅ := by
  intro E hE; simp at hE

lemma isAntichainOn_empty (V : Finset α) : IsAntichainOn V ∅ :=
  ⟨isHypergraphOn_empty V, by intro E₁ hE₁; simp at hE₁⟩

lemma isHypergraphOn_mono {V₁ V₂ : Finset α} {ℋ : Finset (Finset α)}
    (hV : V₁ ⊆ V₂) (hℋ : IsHypergraphOn V₁ ℋ) : IsHypergraphOn V₂ ℋ :=
  fun E hE => ⟨(hℋ E hE).1, (hℋ E hE).2.trans hV⟩

lemma isHypergraphOn_subset {V : Finset α} {ℋ₁ ℋ₂ : Finset (Finset α)}
    (hsub : ℋ₁ ⊆ ℋ₂) (hℋ₂ : IsHypergraphOn V ℋ₂) : IsHypergraphOn V ℋ₁ :=
  fun E hE => hℋ₂ E (hsub hE)

lemma isHypergraphOn_activeVerts {V : Finset α} {ℱ : Finset (Finset α)}
    (hℱ : IsHypergraphOn V ℱ) : IsHypergraphOn (activeVerts ℱ) ℱ := by
  intro E hE
  refine ⟨(hℱ E hE).1, ?_⟩
  intro x hx
  exact Finset.mem_biUnion.2 ⟨E, hE, hx⟩

lemma activeVerts_subset {V : Finset α} {ℱ : Finset (Finset α)}
    (hℱ : IsHypergraphOn V ℱ) : activeVerts ℱ ⊆ V := by
  intro x hx
  rcases Finset.mem_biUnion.1 hx with ⟨E, hE, hxE⟩
  exact (hℱ E hE).2 hxE

lemma minFamily_subset (𝒜 : Finset (Finset α)) : minFamily 𝒜 ⊆ 𝒜 :=
  Finset.filter_subset _ _

lemma exists_mem_minFamily_subset {𝒜 : Finset (Finset α)} {A : Finset α} (hA : A ∈ 𝒜) :
    ∃ A' ∈ minFamily 𝒜, A' ⊆ A := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases hmin : ∀ B ∈ 𝒜, B ⊆ A → B = A
    · exact ⟨A, Finset.mem_filter.2 ⟨hA, hmin⟩, Finset.Subset.refl A⟩
    · push Not at hmin
      rcases hmin with ⟨B, hB, hBA, hne⟩
      have hlt : B.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hBA, hne⟩)
      rcases ih B.card hlt hB rfl with ⟨A', hA', hA'B⟩
      exact ⟨A', hA', hA'B.trans hBA⟩

lemma minFamily_isAntichainOn {V : Finset α} {ℋ : Finset (Finset α)}
    (hℋ : IsHypergraphOn V ℋ) : IsAntichainOn V (minFamily ℋ) := by
  refine ⟨isHypergraphOn_subset (minFamily_subset ℋ) hℋ, ?_⟩
  intro E₁ hE₁ E₂ hE₂ hsub
  exact (Finset.mem_filter.1 hE₂).2 E₁ (Finset.mem_filter.1 hE₁).1 hsub

lemma mem_indepSets {V : Finset α} {ℋ : Finset (Finset α)} {Y : Finset α} :
    Y ∈ indepSets V ℋ ↔ Y ⊆ V ∧ ∀ E ∈ ℋ, ¬ E ⊆ Y := by
  simp [indepSets]

lemma empty_mem_indepSets {V : Finset α} {ℋ : Finset (Finset α)}
    (hℋ : IsHypergraphOn V ℋ) : ∅ ∈ indepSets V ℋ := by
  rw [mem_indepSets]
  refine ⟨Finset.empty_subset V, fun E hE hsub => ?_⟩
  rcases (hℋ E hE).1 with ⟨x, hx⟩
  exact Finset.notMem_empty x (hsub hx)

lemma indepSets_downward {V : Finset α} {ℋ : Finset (Finset α)} {Y Y' : Finset α}
    (hY : Y ∈ indepSets V ℋ) (hsub : Y' ⊆ Y) : Y' ∈ indepSets V ℋ := by
  rw [mem_indepSets] at hY ⊢
  exact ⟨hsub.trans hY.1, fun E hE hEY' => hY.2 E hE (hEY'.trans hsub)⟩

lemma indepSets_subset_of_hypergraph_subset {V : Finset α} {ℋ₁ ℋ₂ : Finset (Finset α)}
    (hsub : ℋ₁ ⊆ ℋ₂) : indepSets V ℋ₂ ⊆ indepSets V ℋ₁ := by
  intro Y hY
  rw [mem_indepSets] at hY ⊢
  exact ⟨hY.1, fun E hE => hY.2 E (hsub hE)⟩

lemma indepSets_minFamily (V : Finset α) (ℋ : Finset (Finset α)) :
    indepSets V (minFamily ℋ) = indepSets V ℋ := by
  ext Y
  simp only [mem_indepSets]
  constructor
  · rintro ⟨hYV, h⟩
    refine ⟨hYV, fun E hE hEY => ?_⟩
    rcases exists_mem_minFamily_subset hE with ⟨E', hE', hE'E⟩
    exact h E' hE' (hE'E.trans hEY)
  · rintro ⟨hYV, h⟩
    exact ⟨hYV, fun E hE => h E (minFamily_subset ℋ hE)⟩

lemma indepSets_empty (V : Finset α) : indepSets V ∅ = V.powerset := by
  ext Y; simp [indepSets]

lemma activity_pos {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : 0 < activity ρ :=
  div_pos h0 (sub_pos.2 h1)

lemma hcPartition_ge_one {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    1 ≤ hcPartition V ℋ ρ := by
  have hact : 0 ≤ activity ρ := (activity_pos h0 h1).le
  have hmem := empty_mem_indepSets hℋ
  calc (1 : ℝ) = (activity ρ) ^ (∅ : Finset α).card := by simp
    _ ≤ ∑ Y ∈ indepSets V ℋ, (activity ρ) ^ Y.card :=
      Finset.single_le_sum (fun Y _ => pow_nonneg hact Y.card) hmem

lemma hcPartition_pos {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    0 < hcPartition V ℋ ρ :=
  lt_of_lt_of_le zero_lt_one (hcPartition_ge_one hℋ h0 h1)

lemma hcProb_nonneg {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) (Y : Finset α) :
    0 ≤ hcProb V ℋ ρ Y := by
  unfold hcProb
  split_ifs
  · exact div_nonneg (pow_nonneg (activity_pos h0 h1).le _) (hcPartition_pos hℋ h0 h1).le
  · exact le_rfl

lemma hcProb_pos_of_mem {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1)
    {Y : Finset α} (hY : Y ∈ indepSets V ℋ) :
    0 < hcProb V ℋ ρ Y := by
  simp only [hcProb, if_pos hY]
  exact div_pos (pow_pos (activity_pos h0 h1) _) (hcPartition_pos hℋ h0 h1)

lemma sum_hcProb {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    ∑ Y ∈ indepSets V ℋ, hcProb V ℋ ρ Y = 1 := by
  have hZ : hcPartition V ℋ ρ ≠ 0 := (hcPartition_pos hℋ h0 h1).ne'
  calc ∑ Y ∈ indepSets V ℋ, hcProb V ℋ ρ Y
      = ∑ Y ∈ indepSets V ℋ, (activity ρ) ^ Y.card / hcPartition V ℋ ρ := by
        refine Finset.sum_congr rfl fun Y hY => ?_
        simp [hcProb, hY]
    _ = (∑ Y ∈ indepSets V ℋ, (activity ρ) ^ Y.card) / hcPartition V ℋ ρ := by
        rw [← Finset.sum_div]
    _ = 1 := div_self hZ

lemma bernProb_nonneg (V : Finset α) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (Y : Finset α) :
    0 ≤ bernProb V ρ Y := by
  unfold bernProb
  split_ifs
  · exact mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.2 h1) _)
  · exact le_rfl

lemma bernProb_eq_pow_mul_activity {V : Finset α} {ρ : ℝ} (h1 : ρ < 1)
    {Y : Finset α} (hY : Y ⊆ V) :
    bernProb V ρ Y = (1 - ρ) ^ V.card * (activity ρ) ^ Y.card := by
  have hne : (1 - ρ) ≠ 0 := (sub_pos.2 h1).ne'
  have hle : Y.card ≤ V.card := Finset.card_le_card hY
  simp only [bernProb, if_pos hY, activity, div_pow]
  rw [mul_div_assoc', eq_div_iff (pow_ne_zero _ hne)]
  have hpow : (1 - ρ) ^ (V.card - Y.card) * (1 - ρ) ^ Y.card = (1 - ρ) ^ V.card := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  calc ρ ^ Y.card * (1 - ρ) ^ (V.card - Y.card) * (1 - ρ) ^ Y.card
      = ρ ^ Y.card * ((1 - ρ) ^ (V.card - Y.card) * (1 - ρ) ^ Y.card) := by ring
    _ = ρ ^ Y.card * (1 - ρ) ^ V.card := by rw [hpow]
    _ = (1 - ρ) ^ V.card * ρ ^ Y.card := by ring

lemma sum_bernProb (V : Finset α) (ρ : ℝ) :
    ∑ Y ∈ V.powerset, bernProb V ρ Y = 1 := by
  induction V using Finset.induction_on with
  | empty =>
    simp [bernProb]
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ Y ∈ s.powerset, bernProb (insert a s) ρ Y =
          (1 - ρ) * ∑ Y ∈ s.powerset, bernProb s ρ Y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y hY => ?_
        have hYs : Y ⊆ s := Finset.mem_powerset.1 hY
        have hYins : Y ⊆ insert a s := hYs.trans (Finset.subset_insert a s)
        have hle : Y.card ≤ s.card := Finset.card_le_card hYs
        simp only [bernProb, if_pos hYs, if_pos hYins, Finset.card_insert_of_notMem ha]
        rw [Nat.succ_sub hle, pow_succ]
        ring
      have h2 : ∑ Y ∈ s.powerset.image (insert a), bernProb (insert a s) ρ Y =
          ρ * ∑ Y ∈ s.powerset, bernProb s ρ Y := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Y hY => ?_
          have hYs : Y ⊆ s := Finset.mem_powerset.1 hY
          have haY : a ∉ Y := fun h => ha (hYs h)
          have hYins : insert a Y ⊆ insert a s := Finset.insert_subset_insert a hYs
          simp only [bernProb, if_pos hYs, if_pos hYins,
            Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haY,
            Nat.succ_sub_succ_eq_sub, pow_succ]
          ring
        · intro Y₁ hY₁ Y₂ hY₂ heq
          have ha1 : a ∉ Y₁ := fun h => ha (Finset.mem_powerset.1 hY₁ h)
          have ha2 : a ∉ Y₂ := fun h => ha (Finset.mem_powerset.1 hY₂ h)
          have := congrArg (fun t => t.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro Y hY₁ hY₂
      rcases Finset.mem_image.1 hY₂ with ⟨Z, _, rfl⟩
      exact ha (Finset.mem_powerset.1 hY₁ (Finset.mem_insert_self a Z))

lemma indepProb_eq_mul_hcPartition (V : Finset α) (ℋ : Finset (Finset α)) {ρ : ℝ} (h1 : ρ < 1) :
    indepProb V ℋ ρ = (1 - ρ) ^ V.card * hcPartition V ℋ ρ := by
  unfold indepProb hcPartition
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y hY => ?_
  exact bernProb_eq_pow_mul_activity h1 (mem_indepSets.1 hY).1

lemma indepProb_pos {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    0 < indepProb V ℋ ρ := by
  rw [indepProb_eq_mul_hcPartition V ℋ h1]
  exact mul_pos (pow_pos (sub_pos.2 h1) _) (hcPartition_pos hℋ h0 h1)

lemma indepProb_le_one (V : Finset α) (ℋ : Finset (Finset α)) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    indepProb V ℋ ρ ≤ 1 := by
  calc indepProb V ℋ ρ
      ≤ ∑ Y ∈ V.powerset, bernProb V ρ Y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun Y _ _ => bernProb_nonneg V h0 h1 Y)
    _ = 1 := sum_bernProb V ρ

lemma negLogIndep_nonneg {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    0 ≤ negLogIndep V ℋ ρ := by
  unfold negLogIndep
  have hpos := indepProb_pos hℋ h0 h1
  have hle := indepProb_le_one V ℋ h0.le h1.le
  linarith [Real.log_nonpos hpos.le hle]

lemma negLogIndep_empty (V : Finset α) (ρ : ℝ) :
    negLogIndep V ∅ ρ = 0 := by
  simp [negLogIndep, indepProb, indepSets_empty, sum_bernProb]

lemma negLogIndep_eq_sub {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    negLogIndep V ℋ ρ = - (V.card : ℝ) * Real.log (1 - ρ) - Real.log (hcPartition V ℋ ρ) := by
  unfold negLogIndep
  rw [indepProb_eq_mul_hcPartition V ℋ h1,
    Real.log_mul (pow_pos (sub_pos.2 h1) _).ne' (hcPartition_pos hℋ h0 h1).ne',
    Real.log_pow]
  ring

lemma negLogIndep_mono_hypergraph {V : Finset α} {ℋ₁ ℋ₂ : Finset (Finset α)} {ρ : ℝ}
    (hℋ₂ : IsHypergraphOn V ℋ₂) (hsub : ℋ₁ ⊆ ℋ₂) (h0 : 0 < ρ) (h1 : ρ < 1) :
    negLogIndep V ℋ₁ ρ ≤ negLogIndep V ℋ₂ ρ := by
  unfold negLogIndep
  have hpos2 := indepProb_pos hℋ₂ h0 h1
  have hle : indepProb V ℋ₂ ρ ≤ indepProb V ℋ₁ ρ :=
    Finset.sum_le_sum_of_subset_of_nonneg (indepSets_subset_of_hypergraph_subset hsub)
      (fun Y _ _ => bernProb_nonneg V h0.le h1.le Y)
  linarith [Real.log_le_log hpos2 hle]

lemma negLogIndep_minFamily (V : Finset α) (ℋ : Finset (Finset α)) (ρ : ℝ) :
    negLogIndep V (minFamily ℋ) ρ = negLogIndep V ℋ ρ := by
  simp [negLogIndep, indepProb, indepSets_minFamily]

lemma blockedSet_subset (V : Finset α) (ℋ : Finset (Finset α)) (Y : Finset α) :
    blockedSet V ℋ Y ⊆ V :=
  (Finset.filter_subset _ _).trans Finset.sdiff_subset

lemma expectedBlocked_eq_sum_blockProb (V : Finset α) (ℋ : Finset (Finset α)) (ρ : ℝ) :
    expectedBlocked V ℋ ρ = ∑ v ∈ V, blockProb V ℋ ρ v := by
  unfold expectedBlocked blockProb
  calc ∑ Y ∈ indepSets V ℋ, hcProb V ℋ ρ Y * (blockedSet V ℋ Y).card
      = ∑ Y ∈ indepSets V ℋ, ∑ v ∈ V, if v ∈ blockedSet V ℋ Y then hcProb V ℋ ρ Y else 0 := by
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hfilt : V.filter (fun v => v ∈ blockedSet V ℋ Y) = blockedSet V ℋ Y := by
          ext v
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hv => blockedSet_subset V ℋ Y hv
        rw [hfilt]
    _ = ∑ v ∈ V, ∑ Y ∈ indepSets V ℋ, if v ∈ blockedSet V ℋ Y then hcProb V ℋ ρ Y else 0 :=
        Finset.sum_comm
    _ = ∑ v ∈ V, ∑ Y ∈ (indepSets V ℋ).filter (fun Y => v ∈ blockedSet V ℋ Y), hcProb V ℋ ρ Y := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_filter]

lemma expectedBlocked_nonneg {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    0 ≤ expectedBlocked V ℋ ρ :=
  Finset.sum_nonneg fun Y _ => mul_nonneg (hcProb_nonneg hℋ h0 h1 Y) (Nat.cast_nonneg _)

lemma expectedBlocked_empty (V : Finset α) (ρ : ℝ) :
    expectedBlocked V ∅ ρ = 0 := by
  unfold expectedBlocked
  refine Finset.sum_eq_zero fun Y hY => ?_
  have hblk : blockedSet V ∅ Y = ∅ := by
    ext u
    simp only [blockedSet, Finset.mem_filter, Finset.mem_sdiff, indepSets_empty,
      Finset.mem_powerset, Finset.notMem_empty, iff_false, not_and, not_not]
    intro hu
    exact Finset.insert_subset hu.1 (Finset.mem_powerset.1 (by simpa [indepSets_empty] using hY))
  simp [hblk]

lemma hcMarg_nonneg {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) (I : Finset α) :
    0 ≤ hcMarg V ℋ ρ I :=
  Finset.sum_nonneg fun Y _ => hcProb_nonneg hℋ h0 h1 Y

lemma hcMarg_le_one {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) (I : Finset α) :
    hcMarg V ℋ ρ I ≤ 1 := by
  calc hcMarg V ℋ ρ I
      ≤ ∑ Y ∈ indepSets V ℋ, hcProb V ℋ ρ Y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun Y _ _ => hcProb_nonneg hℋ h0 h1 Y)
    _ = 1 := sum_hcProb hℋ h0 h1

lemma hcMarg_empty {V : Finset α} {ℋ : Finset (Finset α)} {ρ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    hcMarg V ℋ ρ ∅ = 1 := by
  simp [hcMarg, sum_hcProb hℋ h0 h1]

/-! ### Minimum Cover Weight (`minCoverWeight`) Lemmas -/

lemma coverWeight_nonneg {q : ℝ} (hq : 0 ≤ q) (𝒞 : Finset (Finset α)) :
    0 ≤ coverWeight q 𝒞 :=
  Finset.sum_nonneg fun C _ => pow_nonneg hq C.card

lemma coverWeight_empty (q : ℝ) : coverWeight q (∅ : Finset (Finset α)) = 0 := by
  simp [coverWeight]

lemma coverWeight_union_le {q : ℝ} (hq : 0 ≤ q) (𝒞₁ 𝒞₂ : Finset (Finset α)) :
    coverWeight q (𝒞₁ ∪ 𝒞₂) ≤ coverWeight q 𝒞₁ + coverWeight q 𝒞₂ := by
  classical
  unfold coverWeight
  calc ∑ C ∈ 𝒞₁ ∪ 𝒞₂, q ^ C.card
      = (∑ C ∈ 𝒞₁, q ^ C.card) + (∑ C ∈ 𝒞₂ \ 𝒞₁, q ^ C.card) := by
        rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
    _ ≤ (∑ C ∈ 𝒞₁, q ^ C.card) + (∑ C ∈ 𝒞₂, q ^ C.card) :=
        add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun (C : Finset α) _ _ => pow_nonneg hq C.card))

lemma coverWeight_mono {q : ℝ} (hq : 0 ≤ q) {𝒞₁ 𝒞₂ : Finset (Finset α)} (hsub : 𝒞₁ ⊆ 𝒞₂) :
    coverWeight q 𝒞₁ ≤ coverWeight q 𝒞₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun C _ _ => pow_nonneg hq C.card)

lemma isCover_self {V : Finset α} {ℱ : Finset (Finset α)} (hℱ : IsHypergraphOn V ℱ) :
    IsCover ℱ ℱ :=
  fun E hE => ⟨E, hE, (hℱ E hE).1, Finset.Subset.refl E⟩

lemma mem_validCovers_self {V : Finset α} {ℱ : Finset (Finset α)} (hℱ : IsHypergraphOn V ℱ) :
    ℱ ∈ validCovers V ℱ := by
  classical
  simp only [validCovers, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun E hE => ?_, isCover_self hℱ⟩
  rw [Finset.mem_erase, Finset.mem_powerset]
  exact ⟨(hℱ E hE).1.ne_empty, (hℱ E hE).2⟩

lemma validCovers_nonempty {V : Finset α} {ℱ : Finset (Finset α)} (hℱ : IsHypergraphOn V ℱ) :
    (validCovers V ℱ).Nonempty :=
  ⟨ℱ, mem_validCovers_self hℱ⟩

lemma minCoverWeight_le_coverWeight {V : Finset α} {ℱ : Finset (Finset α)} {q : ℝ}
    (hℱ : IsHypergraphOn V ℱ) (hq : 0 ≤ q) {𝒞 : Finset (Finset α)} (h𝒞 : IsCover 𝒞 ℱ) :
    minCoverWeight V ℱ q ≤ coverWeight q 𝒞 := by
  classical
  have hne := validCovers_nonempty hℱ
  let 𝒞' := 𝒞.filter fun C => C.Nonempty ∧ C ⊆ V
  have h𝒞'_mem : 𝒞' ∈ validCovers V ℱ := by
    simp only [validCovers, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun C hC => ?_, fun E hE => ?_⟩
    · rcases (Finset.mem_filter.1 hC).2 with ⟨hCne, hCV⟩
      exact Finset.mem_erase.2 ⟨hCne.ne_empty, Finset.mem_powerset.2 hCV⟩
    · rcases h𝒞 E hE with ⟨C, hC, hCne, hCE⟩
      exact ⟨C, Finset.mem_filter.2 ⟨hC, hCne, hCE.trans (hℱ E hE).2⟩, hCne, hCE⟩
  calc minCoverWeight V ℱ q
      = ((validCovers V ℱ).image (coverWeight q)).min' (hne.image _) := dif_pos hne
    _ ≤ coverWeight q 𝒞' := Finset.min'_le _ _ (Finset.mem_image_of_mem _ h𝒞'_mem)
    _ ≤ coverWeight q 𝒞 := coverWeight_mono hq (Finset.filter_subset _ _)

lemma exists_minCoverWeight {V : Finset α} {ℱ : Finset (Finset α)} (q : ℝ)
    (hℱ : IsHypergraphOn V ℱ) :
    ∃ 𝒞 : Finset (Finset α),
      IsHypergraphOn V 𝒞 ∧ IsCover 𝒞 ℱ ∧ coverWeight q 𝒞 = minCoverWeight V ℱ q := by
  classical
  have hne := validCovers_nonempty hℱ
  have hmem := Finset.min'_mem ((validCovers V ℱ).image (coverWeight q)) (hne.image _)
  rcases Finset.mem_image.1 hmem with ⟨𝒞, h𝒞, heq⟩
  simp only [validCovers, Finset.mem_filter, Finset.mem_powerset] at h𝒞
  refine ⟨𝒞, fun C hC => ?_, h𝒞.2, ?_⟩
  · have := h𝒞.1 hC
    rw [Finset.mem_erase, Finset.mem_powerset] at this
    exact ⟨Finset.nonempty_iff_ne_empty.2 this.1, this.2⟩
  · rw [minCoverWeight, dif_pos hne, heq]

lemma minCoverWeight_nonneg {V : Finset α} {ℱ : Finset (Finset α)} {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ minCoverWeight V ℱ q := by
  unfold minCoverWeight
  split_ifs with h
  · apply Finset.le_min'
    intro w hw
    rcases Finset.mem_image.1 hw with ⟨𝒞, _, rfl⟩
    exact coverWeight_nonneg hq 𝒞
  · exact le_rfl

lemma minCoverWeight_empty (V : Finset α) {q : ℝ} (hq : 0 ≤ q) :
    minCoverWeight V ∅ q = 0 := by
  apply le_antisymm
  · calc minCoverWeight V ∅ q ≤ coverWeight q ∅ :=
          minCoverWeight_le_coverWeight (isHypergraphOn_empty V) hq (fun E hE => by simp at hE)
      _ = 0 := coverWeight_empty q
  · exact minCoverWeight_nonneg hq

lemma minCoverWeight_le_of_cover_refines {V : Finset α} {ℱ₁ ℱ₂ : Finset (Finset α)} {q : ℝ}
    (hℱ₁ : IsHypergraphOn V ℱ₁) (hℱ₂ : IsHypergraphOn V ℱ₂) (hq : 0 ≤ q)
    (href : ∀ E ∈ ℱ₁, ∃ E' ∈ ℱ₂, E' ⊆ E) :
    minCoverWeight V ℱ₁ q ≤ minCoverWeight V ℱ₂ q := by
  rcases exists_minCoverWeight q hℱ₂ with ⟨𝒞, _, h𝒞, hEq⟩
  rw [← hEq]
  refine minCoverWeight_le_coverWeight hℱ₁ hq fun E hE => ?_
  rcases href E hE with ⟨E', hE', hE'E⟩
  rcases h𝒞 E' hE' with ⟨C, hC, hCne, hCE'⟩
  exact ⟨C, hC, hCne, hCE'.trans hE'E⟩

lemma minCoverWeight_minFamily {V : Finset α} {ℱ : Finset (Finset α)} {q : ℝ}
    (hℱ : IsHypergraphOn V ℱ) (hq : 0 ≤ q) :
    minCoverWeight V (minFamily ℱ) q = minCoverWeight V ℱ q := by
  have hmin : IsHypergraphOn V (minFamily ℱ) := isHypergraphOn_subset (minFamily_subset ℱ) hℱ
  apply le_antisymm
  · exact minCoverWeight_le_of_cover_refines hmin hℱ hq
      (fun E hE => ⟨E, minFamily_subset ℱ hE, Finset.Subset.refl E⟩)
  · exact minCoverWeight_le_of_cover_refines hℱ hmin hq
      (fun E hE => exists_mem_minFamily_subset hE)

lemma minCoverWeight_union_le {V : Finset α} {ℱ₁ ℱ₂ : Finset (Finset α)} {q : ℝ}
    (hℱ₁ : IsHypergraphOn V ℱ₁) (hℱ₂ : IsHypergraphOn V ℱ₂) (hq : 0 ≤ q) :
    minCoverWeight V (ℱ₁ ∪ ℱ₂) q ≤ minCoverWeight V ℱ₁ q + minCoverWeight V ℱ₂ q := by
  have hU : IsHypergraphOn V (ℱ₁ ∪ ℱ₂) := by
    intro E hE
    rcases Finset.mem_union.1 hE with h | h
    · exact hℱ₁ E h
    · exact hℱ₂ E h
  rcases exists_minCoverWeight q hℱ₁ with ⟨𝒞₁, _, h𝒞₁, hEq₁⟩
  rcases exists_minCoverWeight q hℱ₂ with ⟨𝒞₂, _, h𝒞₂, hEq₂⟩
  rw [← hEq₁, ← hEq₂]
  calc minCoverWeight V (ℱ₁ ∪ ℱ₂) q
      ≤ coverWeight q (𝒞₁ ∪ 𝒞₂) := by
        refine minCoverWeight_le_coverWeight hU hq fun E hE => ?_
        rcases Finset.mem_union.1 hE with h | h
        · rcases h𝒞₁ E h with ⟨C, hC, hCne, hCE⟩
          exact ⟨C, Finset.mem_union_left _ hC, hCne, hCE⟩
        · rcases h𝒞₂ E h with ⟨C, hC, hCne, hCE⟩
          exact ⟨C, Finset.mem_union_right _ hC, hCne, hCE⟩
    _ ≤ coverWeight q 𝒞₁ + coverWeight q 𝒞₂ := coverWeight_union_le hq 𝒞₁ 𝒞₂

lemma minCoverWeight_ground_eq {V₁ V₂ : Finset α} {ℱ : Finset (Finset α)} {q : ℝ}
    (hV : V₁ ⊆ V₂) (hℱ : IsHypergraphOn V₁ ℱ) (hq : 0 ≤ q) :
    minCoverWeight V₁ ℱ q = minCoverWeight V₂ ℱ q := by
  have hℱ₂ := isHypergraphOn_mono hV hℱ
  apply le_antisymm
  · rcases exists_minCoverWeight q hℱ₂ with ⟨𝒞, _, h𝒞, hEq⟩
    rw [← hEq]
    exact minCoverWeight_le_coverWeight hℱ hq h𝒞
  · rcases exists_minCoverWeight q hℱ with ⟨𝒞, _, h𝒞, hEq⟩
    rw [← hEq]
    exact minCoverWeight_le_coverWeight hℱ₂ hq h𝒞

lemma minCoverWeight_le_of_avg {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    {V : Finset α} {ℱ : Finset (Finset α)} {q : ℝ}
    (hℱ : IsHypergraphOn V ℱ) (hq : 0 ≤ q)
    (𝒞 : ι → Finset (Finset α)) (h𝒞 : ∀ i ∈ s, 0 < w i → IsCover (𝒞 i) ℱ) :
    minCoverWeight V ℱ q ≤ ∑ i ∈ s, w i * coverWeight q (𝒞 i) := by
  calc minCoverWeight V ℱ q
      = (∑ i ∈ s, w i) * minCoverWeight V ℱ q := by rw [hw1, one_mul]
    _ = ∑ i ∈ s, w i * minCoverWeight V ℱ q := Finset.sum_mul _ _ _
    _ ≤ ∑ i ∈ s, w i * coverWeight q (𝒞 i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rcases eq_or_lt_of_le (hw0 i hi) with hzero | hpos
        · simp [← hzero]
        · exact mul_le_mul_of_nonneg_left
            (minCoverWeight_le_coverWeight hℱ hq (h𝒞 i hi hpos)) hpos.le

lemma card_powerset_filter_le (V : Finset α) (j : ℕ) :
    (V.powerset.filter fun T => T.card ≤ j).card = binomLe V.card j := by
  unfold binomLe
  have hpart : V.powerset.filter (fun T => T.card ≤ j) =
      (Finset.range (j + 1)).biUnion (fun b => V.powersetCard b) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hTV, hle⟩
      exact ⟨T.card, hle, hTV, rfl⟩
    · rintro ⟨b, hle, hTV, rfl⟩
      exact ⟨hTV, hle⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun b _ => Finset.card_powersetCard b V
  · intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T h1 h2
    have c1 := (Finset.mem_powersetCard.1 h1).2
    have c2 := (Finset.mem_powersetCard.1 h2).2
    exact hne (c1.symm.trans c2)

end BasicLemmas

end HypergraphSpanning1DensityUniversality
