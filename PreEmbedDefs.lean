module

public import Defs
public import HypergraphBase
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Relation

/-!
# PreEmbedDefs: Shared Hypergraph Geometry, Parameters, and Interfaces (Sections 3–5)

This module provides all shared definitions, numerical consequences, and 2-section geometry
lemmas (Lemma 3.1) used across the pre-embedding (Section 3), injection LLL cover bound
(Section 4), and spanning universality assembly (Section 5):
- Complete `k`-uniform edge finset `completeEdgesFinset`, active vertices `edgeVerts`,
  induced edges `inducedEdges`, and fragment hypergraph `fragmentHypergraphH`.
- 2-section neighborhood `closedNbhd`, interior `interiorVerts` ($W_\bullet$), boundary
  `boundaryVerts` ($\partial W$), relative boundary `relBoundary`, 2-section reachability
  `TwoSecReach`, connectedness `TwoSecConn`, bounded-length walks `TwoSecDistLE`, closed
  balls `closedBall`, and set distance `DistAtLeast`.
- Lemma 3.1 (all 4 parts): degree/ball cardinality bounds, connectedness of closed
  neighborhoods, filtration interior/boundary containment, and disjoint decomposition of
  well-separated sets.
- Explicit parameters (`paramS`, `paramT`, `paramK`, `paramD`, `paramNgad`, `paramOmega0`,
  `paramN0`) and their numerical consequences (NC1)–(NC2).
- Legality (`IsLegal`, `InFamilyH`), extensions (`IsExtension`, `IsEasyExt`, `NoHardExt`),
  suitability (`IsSuitable`), pre-embedding goodness (`IsPreEmbedGood`), canonical
  `t`-gadgets (`HasWellSeparatedGadgets`), admissible pairs (`IsAdmissiblePair`), the
  layer-extension event (`HasLayerExtEvent`), and LLL/DFS interfaces.
-/

@[expose] public section

namespace HypergraphSpanning1DensityUniversality

open scoped BigOperators Classical

/-! ## Section 1: Hypergraph Finset Primitives & Degree Counting -/

section HypergraphPrimitives

/-- The finset of all `k`-element subsets of `Fin n`. -/
def completeEdgesFinset (k n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard k

lemma mem_completeEdgesFinset {k n : ℕ} {e : Finset (Fin n)} :
    e ∈ completeEdgesFinset k n ↔ e.card = k := by
  simp [completeEdgesFinset, Finset.mem_powersetCard]

lemma coe_completeEdgesFinset (k n : ℕ) :
    (completeEdgesFinset k n : Set (Finset (Fin n))) = completeEdges k n := by
  ext e
  simp [completeEdgesFinset, completeEdges, Finset.mem_powersetCard]

lemma card_completeEdgesFinset (k n : ℕ) :
    (completeEdgesFinset k n).card = n.choose k := by
  simp [completeEdgesFinset]

/-- The active vertex set `⋃_{e ∈ E} e` of an edge finset `E`. -/
def edgeVerts {V : Type*} [DecidableEq V] (E : Finset (Finset V)) : Finset V :=
  E.biUnion id

lemma mem_edgeVerts {V : Type*} [DecidableEq V] {E : Finset (Finset V)} {v : V} :
    v ∈ edgeVerts E ↔ ∃ e ∈ E, v ∈ e := by
  simp [edgeVerts]

lemma edgeVerts_mono {V : Type*} [DecidableEq V] {E₁ E₂ : Finset (Finset V)} (h : E₁ ⊆ E₂) :
    edgeVerts E₁ ⊆ edgeVerts E₂ := by
  intro v hv
  rcases mem_edgeVerts.1 hv with ⟨e, he, hve⟩
  exact mem_edgeVerts.2 ⟨e, h he, hve⟩

lemma card_edgeVerts_le {V : Type*} [DecidableEq V] {k : ℕ} {E : Finset (Finset V)}
    (hcard : ∀ e ∈ E, e.card = k) :
    (edgeVerts E).card ≤ k * E.card := by
  calc (edgeVerts E).card
      ≤ ∑ e ∈ E, e.card := Finset.card_biUnion_le
    _ = ∑ _e ∈ E, k := Finset.sum_congr rfl fun e he => hcard e he
    _ = E.card * k := by simp
    _ = k * E.card := Nat.mul_comm _ _

/-- Edges of `H` contained in vertex subset `W`. -/
def inducedEdges {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (W : Finset V) : Finset (Finset V) :=
  H.edges.filter (fun e => e ⊆ W)

lemma mem_inducedEdges {k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {W e : Finset V} :
    e ∈ inducedEdges H W ↔ e ∈ H.edges ∧ e ⊆ W := by
  simp [inducedEdges]

lemma inducedEdges_subset {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (W : Finset V) :
    inducedEdges H W ⊆ H.edges :=
  Finset.filter_subset _ _

lemma inducedEdges_mono {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) {W₁ W₂ : Finset V} (h : W₁ ⊆ W₂) :
    inducedEdges H W₁ ⊆ inducedEdges H W₂ := by
  intro e he
  rcases mem_inducedEdges.1 he with ⟨heH, heW₁⟩
  exact mem_inducedEdges.2 ⟨heH, heW₁.trans h⟩

/-- The induced subhypergraph `H[W]` on `V`. -/
def inducedSubhypergraph {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (W : Finset V) : UniformHypergraph k V where
  edges := inducedEdges H W
  edge_card := fun e he => H.edge_card e (inducedEdges_subset H W he)

/-- The fragment hypergraph `ℱ_H(G₁) = { E(σ(H)) \ G₁ : σ ∈ Perm(Fin n) }` on `completeEdgesFinset k n`. -/
noncomputable def fragmentHypergraphH {k n : ℕ}
    (H : UniformHypergraph k (Fin n)) (G₁ : Finset (Finset (Fin n))) :
    Finset (Finset (Finset (Fin n))) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin n) =>
    (H.edges.image (Finset.image σ)) \ G₁

lemma vertexDegree_le_maxDegree {k n : ℕ} (H : UniformHypergraph k (Fin n)) (v : Fin n) :
    vertexDegree H v ≤ maxDegree H :=
  Finset.le_sup (f := vertexDegree H) (Finset.mem_univ v)

lemma sum_vertexDegree_eq {k n : ℕ} (H : UniformHypergraph k (Fin n)) :
    ∑ v : Fin n, vertexDegree H v = k * H.edges.card := by
  have h1 : ∑ v : Fin n, vertexDegree H v =
      ∑ v : Fin n, ∑ e ∈ H.edges, if v ∈ e then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [vertexDegree, Finset.card_filter]
  rw [h1, Finset.sum_comm]
  calc ∑ e ∈ H.edges, ∑ v : Fin n, (if v ∈ e then (1 : ℕ) else 0)
      = ∑ e ∈ H.edges, e.card := by
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ _e ∈ H.edges, k := Finset.sum_congr rfl fun e he => H.edge_card e he
    _ = H.edges.card * k := by simp
    _ = k * H.edges.card := Nat.mul_comm _ _

lemma card_edges_mul_le {k n Δ : ℕ} (H : UniformHypergraph k (Fin n))
    (hΔ : maxDegree H ≤ Δ) :
    k * H.edges.card ≤ Δ * n := by
  rw [← sum_vertexDegree_eq H]
  calc ∑ v : Fin n, vertexDegree H v
      ≤ ∑ _v : Fin n, Δ := Finset.sum_le_sum fun v _ => (vertexDegree_le_maxDegree H v).trans hΔ
    _ = n * Δ := by simp
    _ = Δ * n := Nat.mul_comm _ _

end HypergraphPrimitives

/-! ## Section 2: 2-Section Geometry and Lemma 3.1 -/

section TwoSectionGeometry

variable {V : Type*} [DecidableEq V]

/-- Closed 2-section neighborhood `N_E[A] = A ∪ ⋃_{e ∈ E, e ∩ A ≠ ∅} e`. -/
def closedNbhdOf (E : Finset (Finset V)) (A : Finset V) : Finset V :=
  A ∪ (E.filter (fun e => (e ∩ A).Nonempty)).biUnion id

/-- Closed 2-section neighborhood `N_H[A]` in a `k`-uniform hypergraph `H`. -/
abbrev closedNbhd {k : ℕ} (H : UniformHypergraph k V) (A : Finset V) : Finset V :=
  closedNbhdOf H.edges A

lemma subset_closedNbhdOf (E : Finset (Finset V)) (A : Finset V) :
    A ⊆ closedNbhdOf E A :=
  Finset.subset_union_left

lemma mem_closedNbhdOf {E : Finset (Finset V)} {A : Finset V} {x : V} :
    x ∈ closedNbhdOf E A ↔ x ∈ A ∨ ∃ e ∈ E, x ∈ e ∧ ∃ a ∈ A, a ∈ e := by
  simp only [closedNbhdOf, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.Nonempty, Finset.mem_inter, id_eq]
  constructor
  · rintro (hx | ⟨e, ⟨he, ⟨a, hae, haA⟩⟩, hxe⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨e, he, hxe, a, haA, hae⟩
  · rintro (hx | ⟨e, he, hxe, a, haA, hae⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨e, ⟨he, ⟨a, hae, haA⟩⟩, hxe⟩

lemma closedNbhdOf_mono {E : Finset (Finset V)} {A B : Finset V} (h : A ⊆ B) :
    closedNbhdOf E A ⊆ closedNbhdOf E B := by
  intro x hx
  rcases mem_closedNbhdOf.1 hx with hxA | ⟨e, he, hxe, a, haA, hae⟩
  · exact mem_closedNbhdOf.2 (Or.inl (h hxA))
  · exact mem_closedNbhdOf.2 (Or.inr ⟨e, he, hxe, a, h haA, hae⟩)

/-- Interior vertices `W_bullet = { w ∈ W : N_H[{w}] ⊆ W }`. -/
def interiorVerts {k : ℕ} (H : UniformHypergraph k V) (W : Finset V) : Finset V :=
  W.filter (fun w => closedNbhd H {w} ⊆ W)

/-- Boundary vertices `∂W = W \ W_bullet`. -/
def boundaryVerts {k : ℕ} (H : UniformHypergraph k V) (W : Finset V) : Finset V :=
  W \ interiorVerts H W

lemma mem_interiorVerts {k : ℕ} {H : UniformHypergraph k V} {W : Finset V} {w : V} :
    w ∈ interiorVerts H W ↔ w ∈ W ∧ ∀ e ∈ H.edges, w ∈ e → e ⊆ W := by
  simp only [interiorVerts, Finset.mem_filter]
  constructor
  · rintro ⟨hw, hsub⟩
    refine ⟨hw, fun e he hwe x hxe => hsub ?_⟩
    exact mem_closedNbhdOf.2 (Or.inr ⟨e, he, hxe, w, Finset.mem_singleton_self w, hwe⟩)
  · rintro ⟨hw, hall⟩
    refine ⟨hw, fun x hx => ?_⟩
    rcases mem_closedNbhdOf.1 hx with hx | ⟨e, he, hxe, a, ha, hae⟩
    · rw [Finset.mem_singleton.1 hx]; exact hw
    · rw [Finset.mem_singleton.1 ha] at hae
      exact hall e he hae hxe

/-- Relative boundary `∂_L J = { w ∈ V_small : ∃ e ∈ E_big \ E_small, w ∈ e }`. -/
def relBoundary (E_big E_small : Finset (Finset V)) (V_small : Finset V) : Finset V :=
  V_small.filter (fun w => ∃ e ∈ E_big \ E_small, w ∈ e)

lemma mem_relBoundary {E_big E_small : Finset (Finset V)} {V_small : Finset V} {w : V} :
    w ∈ relBoundary E_big E_small V_small ↔ w ∈ V_small ∧ ∃ e ∈ E_big, e ∉ E_small ∧ w ∈ e := by
  simp only [relBoundary, Finset.mem_filter, Finset.mem_sdiff, and_assoc]

/-- 2-section adjacency: `u` and `v` lie in a common edge of `E`. -/
def TwoSecAdj (E : Finset (Finset V)) (u v : V) : Prop :=
  ∃ e ∈ E, u ∈ e ∧ v ∈ e

lemma twoSecAdj_symm {E : Finset (Finset V)} {u v : V} (h : TwoSecAdj E u v) :
    TwoSecAdj E v u := by
  rcases h with ⟨e, he, hu, hv⟩
  exact ⟨e, he, hv, hu⟩

lemma twoSecAdj_mono {E₁ E₂ : Finset (Finset V)} (h : E₁ ⊆ E₂) {u v : V}
    (hadj : TwoSecAdj E₁ u v) : TwoSecAdj E₂ u v := by
  rcases hadj with ⟨e, he, hu, hv⟩
  exact ⟨e, h he, hu, hv⟩

/-- 2-section reachability: reflexive-transitive closure of `TwoSecAdj E`. -/
def TwoSecReach (E : Finset (Finset V)) : V → V → Prop :=
  Relation.ReflTransGen (TwoSecAdj E)

lemma twoSecReach_refl (E : Finset (Finset V)) (u : V) : TwoSecReach E u u :=
  Relation.ReflTransGen.refl

lemma twoSecReach_trans {E : Finset (Finset V)} {u v w : V}
    (h1 : TwoSecReach E u v) (h2 : TwoSecReach E v w) : TwoSecReach E u w :=
  Relation.ReflTransGen.trans h1 h2

lemma twoSecReach_symm {E : Finset (Finset V)} {u v : V} (h : TwoSecReach E u v) :
    TwoSecReach E v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (twoSecAdj_symm hab) ih

lemma twoSecReach_mono {E₁ E₂ : Finset (Finset V)} (h : E₁ ⊆ E₂) {u v : V}
    (hr : TwoSecReach E₁ u v) : TwoSecReach E₂ u v := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.tail ih (twoSecAdj_mono h hab)

/-- `TwoSecConn E S` holds when the 2-section of `E[S]` on vertex set `S` is connected. -/
def TwoSecConn (E : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, TwoSecReach (E.filter (fun e => e ⊆ S)) u v

/-- Existence of a 2-section walk in `E` of length at most `r` from `u` to `v`. -/
def TwoSecDistLE (E : Finset (Finset V)) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | r + 1, u, v => TwoSecDistLE E r u v ∨ ∃ w, TwoSecDistLE E r u w ∧ TwoSecAdj E w v

lemma twoSecDistLE_refl (E : Finset (Finset V)) (r : ℕ) (u : V) :
    TwoSecDistLE E r u u := by
  induction r with
  | zero => rfl
  | succ r ih => exact Or.inl ih

lemma twoSecDistLE_mono {E : Finset (Finset V)} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {u v : V}
    (h : TwoSecDistLE E r₁ u v) : TwoSecDistLE E r₂ u v := by
  induction hr with
  | refl => exact h
  | step _ ih => exact Or.inl ih

lemma twoSecDistLE_trans {E : Finset (Finset V)} {r₁ r₂ : ℕ} {u v w : V}
    (h1 : TwoSecDistLE E r₁ u v) (h2 : TwoSecDistLE E r₂ v w) :
    TwoSecDistLE E (r₁ + r₂) u w := by
  induction r₂ generalizing w with
  | zero =>
    subst h2
    simpa using h1
  | succ r₂ ih =>
    rcases h2 with h2 | ⟨z, h2z, hzw⟩
    · exact Or.inl (ih h2)
    · exact Or.inr ⟨z, ih h2z, hzw⟩

lemma twoSecDistLE_one_of_adj {E : Finset (Finset V)} {u v : V} (h : TwoSecAdj E u v) :
    TwoSecDistLE E 1 u v :=
  Or.inr ⟨u, rfl, h⟩

lemma twoSecDistLE_symm {E : Finset (Finset V)} {r : ℕ} {u v : V}
    (h : TwoSecDistLE E r u v) : TwoSecDistLE E r v u := by
  induction r generalizing v with
  | zero => exact h.symm
  | succ r ih =>
    rcases h with h | ⟨w, huw, hwv⟩
    · exact Or.inl (ih h)
    · have h1 : TwoSecDistLE E 1 v w := twoSecDistLE_one_of_adj (twoSecAdj_symm hwv)
      have h2 : TwoSecDistLE E r w u := ih huw
      have hsum := twoSecDistLE_trans h1 h2
      rwa [Nat.add_comm] at hsum

lemma twoSecReach_iff_exists_distLE {E : Finset (Finset V)} {u v : V} :
    TwoSecReach E u v ↔ ∃ r : ℕ, TwoSecDistLE E r u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hab ih =>
      rcases ih with ⟨r, hr⟩
      exact ⟨r + 1, Or.inr ⟨_, hr, hab⟩⟩
  · rintro ⟨r, hr⟩
    induction r generalizing v with
    | zero => rw [hr]; exact Relation.ReflTransGen.refl
    | succ r ih =>
      rcases hr with hr | ⟨w, huw, hwv⟩
      · exact ih hr
      · exact Relation.ReflTransGen.tail (ih huw) hwv

/-- Closed 2-section ball `B_H(v, R) = { u : d_H(v, u) ≤ R }`. -/
noncomputable def closedBall {k : ℕ} [Fintype V]
    (H : UniformHypergraph k V) (v : V) (R : ℕ) : Finset V :=
  Finset.univ.filter (fun u => TwoSecDistLE H.edges R v u)

/-- `DistAtLeast H D A B` states that every pair `(u, v) ∈ A × B` has 2-section distance `≥ D`. -/
def DistAtLeast {k : ℕ} (H : UniformHypergraph k V) (D : ℕ) (A B : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ B, ∀ r < D, ¬ TwoSecDistLE H.edges r u v

lemma distAtLeast_symm {k : ℕ} {H : UniformHypergraph k V} {D : ℕ} {A B : Finset V}
    (h : DistAtLeast H D A B) : DistAtLeast H D B A :=
  fun u hu v hv r hr hd => h v hv u hu r hr (twoSecDistLE_symm hd)

lemma distAtLeast_mono {k : ℕ} {H : UniformHypergraph k V} {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    {A B : Finset V} (h : DistAtLeast H D₂ A B) : DistAtLeast H D₁ A B :=
  fun u hu v hv r hr => h u hu v hv r (lt_of_lt_of_le hr hD)

lemma distAtLeast_disjoint {k : ℕ} {H : UniformHypergraph k V} {D : ℕ} (hD : 1 ≤ D)
    {A B : Finset V} (h : DistAtLeast H D A B) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  exact h x hxA x hxB 0 (by omega) rfl

/-! ### Lemma 3.1 (2-Section Geometry) -/

/-- Lemma 3.1(1a): `|N_H[A]| ≤ ((k - 1) Δ + 1) |A| ≤ k Δ |A|`. -/
theorem closedNbhd_card_le {k n Δ : ℕ} (hk : 1 ≤ k) (hΔ_pos : 1 ≤ Δ)
    (H : UniformHypergraph k (Fin n)) (hΔ : maxDegree H ≤ Δ) (A : Finset (Fin n)) :
    (closedNbhd H A).card ≤ k * Δ * A.card := by
  have hsub : closedNbhd H A ⊆
      A ∪ A.biUnion (fun a => (H.edges.filter (fun e => a ∈ e)).biUnion (fun e => e.erase a)) := by
    intro x hx
    rcases mem_closedNbhdOf.1 hx with hxA | ⟨e, he, hxe, a, haA, hae⟩
    · exact Finset.mem_union_left _ hxA
    · by_cases hxa : x = a
      · rw [hxa]; exact Finset.mem_union_left _ haA
      · refine Finset.mem_union_right _ ?_
        rw [Finset.mem_biUnion]
        refine ⟨a, haA, ?_⟩
        rw [Finset.mem_biUnion]
        exact ⟨e, Finset.mem_filter.2 ⟨he, hae⟩, Finset.mem_erase.2 ⟨hxa, hxe⟩⟩
  have hcard1 : (closedNbhd H A).card ≤
      A.card + ∑ a ∈ A, ∑ e ∈ H.edges.filter (fun e => a ∈ e), (e.erase a).card := by
    calc (closedNbhd H A).card
        ≤ (A ∪ A.biUnion (fun a => (H.edges.filter (fun e => a ∈ e)).biUnion (fun e => e.erase a))).card :=
            Finset.card_le_card hsub
      _ ≤ A.card + (A.biUnion (fun a => (H.edges.filter (fun e => a ∈ e)).biUnion (fun e => e.erase a))).card :=
            Finset.card_union_le _ _
      _ ≤ A.card + ∑ a ∈ A, ((H.edges.filter (fun e => a ∈ e)).biUnion (fun e => e.erase a)).card := by
            gcongr; exact Finset.card_biUnion_le
      _ ≤ A.card + ∑ a ∈ A, ∑ e ∈ H.edges.filter (fun e => a ∈ e), (e.erase a).card := by
            gcongr; exact Finset.card_biUnion_le
  have hinner : ∀ a ∈ A,
      ∑ e ∈ H.edges.filter (fun e => a ∈ e), (e.erase a).card ≤ (k - 1) * Δ := by
    intro a _
    calc ∑ e ∈ H.edges.filter (fun e => a ∈ e), (e.erase a).card
        = ∑ _e ∈ H.edges.filter (fun e => a ∈ e), (k - 1) := by
            refine Finset.sum_congr rfl fun e he => ?_
            rcases Finset.mem_filter.1 he with ⟨heH, hae⟩
            rw [Finset.card_erase_of_mem hae, H.edge_card e heH]
      _ = vertexDegree H a * (k - 1) := by simp [vertexDegree]
      _ ≤ Δ * (k - 1) := Nat.mul_le_mul_right _ ((vertexDegree_le_maxDegree H a).trans hΔ)
      _ = (k - 1) * Δ := Nat.mul_comm _ _
  have hsum : ∑ a ∈ A, ∑ e ∈ H.edges.filter (fun e => a ∈ e), (e.erase a).card ≤
      A.card * ((k - 1) * Δ) := by
    calc _ ≤ ∑ _a ∈ A, ((k - 1) * Δ) := Finset.sum_le_sum hinner
      _ = A.card * ((k - 1) * Δ) := by simp
  have hcoeff : 1 + (k - 1) * Δ ≤ k * Δ := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    calc 1 + (k - 1) * Δ ≤ Δ + (k - 1) * Δ := by omega
      _ = ((k - 1) + 1) * Δ := by ring
      _ = k * Δ := by rw [← hk1]
  calc (closedNbhd H A).card
      ≤ A.card + A.card * ((k - 1) * Δ) := by omega
    _ = (1 + (k - 1) * Δ) * A.card := by ring
    _ ≤ (k * Δ) * A.card := Nat.mul_le_mul_right _ hcoeff

lemma closedBall_zero {k : ℕ} [Fintype V] (H : UniformHypergraph k V) (v : V) :
    closedBall H v 0 = {v} := by
  ext u
  rw [closedBall, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, TwoSecDistLE, Finset.mem_singleton, eq_comm]

lemma closedBall_succ_eq_closedNbhd {k : ℕ} [Fintype V]
    (H : UniformHypergraph k V) (v : V) (R : ℕ) :
    closedBall H v (R + 1) = closedNbhd H (closedBall H v R) := by
  ext u
  rw [closedBall, Finset.mem_filter, mem_closedNbhdOf]
  simp only [Finset.mem_univ, true_and, TwoSecDistLE, TwoSecAdj, closedBall, Finset.mem_filter]
  constructor
  · rintro (h | ⟨w, hw, ⟨e, he, hwe, hue⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, he, hue, w, hw, hwe⟩
  · rintro (h | ⟨e, he, hue, w, hw, hwe⟩)
    · exact Or.inl h
    · exact Or.inr ⟨w, hw, ⟨e, he, hwe, hue⟩⟩

/-- Lemma 3.1(1b): `|B_H(v, R)| ≤ (k Δ)^R`. -/
theorem closedBall_card_le {k n Δ : ℕ} (hk : 1 ≤ k) (hΔ_pos : 1 ≤ Δ)
    (H : UniformHypergraph k (Fin n)) (hΔ : maxDegree H ≤ Δ) (v : Fin n) (R : ℕ) :
    (closedBall H v R).card ≤ (k * Δ) ^ R := by
  induction R with
  | zero => simp [closedBall_zero]
  | succ R ih =>
    rw [closedBall_succ_eq_closedNbhd, pow_succ']
    exact (closedNbhd_card_le hk hΔ_pos H hΔ (closedBall H v R)).trans
      (Nat.mul_le_mul_left _ ih)

/-- Lemma 3.1(2): If `A` is nonempty and `H[A]` is 2-section connected, then `H[N_H[A]]` is
2-section connected. -/
theorem twoSecConn_closedNbhd {k : ℕ} (H : UniformHypergraph k V) {A : Finset V}
    (_hA_ne : A.Nonempty) (hA : TwoSecConn H.edges A) :
    TwoSecConn H.edges (closedNbhd H A) := by
  have hsubA : A ⊆ closedNbhd H A := subset_closedNbhdOf H.edges A
  have hreach_to_A : ∀ x ∈ closedNbhd H A, ∃ a ∈ A,
      TwoSecReach (H.edges.filter (fun e => e ⊆ closedNbhd H A)) x a := by
    intro x hx
    rcases mem_closedNbhdOf.1 hx with hxA | ⟨e, he, hxe, a, haA, hae⟩
    · exact ⟨x, hxA, twoSecReach_refl _ x⟩
    · refine ⟨a, haA, Relation.ReflTransGen.single ?_⟩
      refine ⟨e, Finset.mem_filter.2 ⟨he, ?_⟩, hxe, hae⟩
      intro y hye
      exact mem_closedNbhdOf.2 (Or.inr ⟨e, he, hye, a, haA, hae⟩)
  intro u hu v hv
  rcases hreach_to_A u hu with ⟨a, haA, hua⟩
  rcases hreach_to_A v hv with ⟨b, hbA, hvb⟩
  have hab : TwoSecReach (H.edges.filter (fun e => e ⊆ closedNbhd H A)) a b :=
    twoSecReach_mono
      (fun e he => by
        rcases Finset.mem_filter.1 he with ⟨heH, heA⟩
        exact Finset.mem_filter.2 ⟨heH, heA.trans hsubA⟩)
      (hA a haA b hbA)
  exact twoSecReach_trans (twoSecReach_trans hua hab) (twoSecReach_symm hvb)

/-- Lemma 3.1(3a): If `T_prev ⊆ T_cur` and `N_H[T_prev] ⊆ T_cur`, then `T_prev ⊆ (T_cur)_bullet`
and `∂(T_cur) ⊆ T_cur \ T_prev`. -/
theorem filtration_interior_subset {k : ℕ} (H : UniformHypergraph k V)
    {T_prev T_cur : Finset V} (hsub : T_prev ⊆ T_cur) (hnbhd : closedNbhd H T_prev ⊆ T_cur) :
    T_prev ⊆ interiorVerts H T_cur ∧ boundaryVerts H T_cur ⊆ T_cur \ T_prev := by
  have hint : T_prev ⊆ interiorVerts H T_cur := by
    intro w hw
    rw [mem_interiorVerts]
    refine ⟨hsub hw, fun e he hwe x hxe => hnbhd ?_⟩
    exact mem_closedNbhdOf.2 (Or.inr ⟨e, he, hxe, w, hw, hwe⟩)
  refine ⟨hint, ?_⟩
  intro w hw
  rcases Finset.mem_sdiff.1 hw with ⟨hwcur, hwnint⟩
  exact Finset.mem_sdiff.2 ⟨hwcur, fun hwprev => hwnint (hint hwprev)⟩

/-- Lemma 3.1(3b): If `N_H[T_0] ⊆ T_1`, then `∂_{H[T_2]}(H[T_1]) ⊆ T_1 \ T_0`. -/
theorem filtration_relBoundary_subset {k : ℕ} (H : UniformHypergraph k V)
    {T₀ T₁ T₂ : Finset V} (hnbhd : closedNbhd H T₀ ⊆ T₁) :
    relBoundary (inducedEdges H T₂) (inducedEdges H T₁) T₁ ⊆ T₁ \ T₀ := by
  intro w hw
  rcases mem_relBoundary.1 hw with ⟨hw1, e, he2, hne1, hwe⟩
  refine Finset.mem_sdiff.2 ⟨hw1, fun hw0 => hne1 ?_⟩
  refine mem_inducedEdges.2 ⟨(mem_inducedEdges.1 he2).1, fun x hxe => hnbhd ?_⟩
  exact mem_closedNbhdOf.2 (Or.inr ⟨e, (mem_inducedEdges.1 he2).1, hxe, w, hw0, hwe⟩)

/-- Lemma 3.1(4): If `k ≥ 1`, `parts` have pairwise distance `≥ 2` in `H`, and
`W = parts.biUnion id`, then `parts` are pairwise disjoint and edges of `H[W]`,
interior vertices `W_bullet`, and boundary vertices `∂W` decompose disjointly across `parts`. -/
theorem disjoint_parts_decomp {k : ℕ} (hk : 1 ≤ k) (H : UniformHypergraph k V)
    (parts : Finset (Finset V))
    (hdist : ∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → DistAtLeast H 2 P Q) :
    let W := parts.biUnion id
    (∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → Disjoint P Q) ∧
    (∀ e, e ∈ inducedEdges H W ↔ ∃ P ∈ parts, e ∈ inducedEdges H P) ∧
    (interiorVerts H W = parts.biUnion (interiorVerts H)) ∧
    (boundaryVerts H W = parts.biUnion (boundaryVerts H)) := by
  intro W
  have hdisj : ∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → Disjoint P Q :=
    fun P hP Q hQ hne => distAtLeast_disjoint (by omega) (hdist P hP Q hQ hne)
  have hedge_in_part : ∀ e ∈ H.edges, ∀ P ∈ parts, ∀ w ∈ P, w ∈ e → e ⊆ W → e ⊆ P := by
    intro e he P hP w hwP hwe heW x hxe
    have hxW : x ∈ W := heW hxe
    rcases Finset.mem_biUnion.1 hxW with ⟨Q, hQ, hxQ⟩
    by_cases hPQ : P = Q
    · rwa [hPQ]
    · exfalso
      exact hdist P hP Q hQ hPQ w hwP x hxQ 1 (by omega)
        (twoSecDistLE_one_of_adj ⟨e, he, hwe, hxe⟩)
  have hind : ∀ e, e ∈ inducedEdges H W ↔ ∃ P ∈ parts, e ∈ inducedEdges H P := by
    intro e
    constructor
    · intro heW
      rcases mem_inducedEdges.1 heW with ⟨heH, hesub⟩
      have hne : e.Nonempty := Finset.card_pos.1 (by rw [H.edge_card e heH]; omega)
      rcases hne with ⟨w, hwe⟩
      rcases Finset.mem_biUnion.1 (hesub hwe) with ⟨P, hP, hwP⟩
      exact ⟨P, hP, mem_inducedEdges.2 ⟨heH, hedge_in_part e heH P hP w hwP hwe hesub⟩⟩
    · rintro ⟨P, hP, heP⟩
      rcases mem_inducedEdges.1 heP with ⟨heH, hesub⟩
      exact mem_inducedEdges.2 ⟨heH, hesub.trans (Finset.subset_biUnion_of_mem id hP)⟩
  have hint : interiorVerts H W = parts.biUnion (interiorVerts H) := by
    ext w
    rw [mem_interiorVerts, Finset.mem_biUnion (t := interiorVerts H)]
    constructor
    · rintro ⟨hwW, hall⟩
      rcases Finset.mem_biUnion.1 hwW with ⟨P, hP, hwP⟩
      refine ⟨P, hP, mem_interiorVerts.2 ⟨hwP, fun e he hwe => ?_⟩⟩
      exact hedge_in_part e he P hP w hwP hwe (hall e he hwe)
    · rintro ⟨P, hP, hwint⟩
      rcases mem_interiorVerts.1 hwint with ⟨hwP, hall⟩
      refine ⟨Finset.mem_biUnion.2 ⟨P, hP, hwP⟩, fun e he hwe => ?_⟩
      exact (hall e he hwe).trans (Finset.subset_biUnion_of_mem id hP)
  have hbnd : boundaryVerts H W = parts.biUnion (boundaryVerts H) := by
    ext w
    rw [boundaryVerts, Finset.mem_sdiff, hint, Finset.mem_biUnion (t := boundaryVerts H)]
    constructor
    · rintro ⟨hwW, hnot⟩
      rcases Finset.mem_biUnion.1 hwW with ⟨P, hP, hwP⟩
      refine ⟨P, hP, Finset.mem_sdiff.2 ⟨hwP, fun hwint => hnot ?_⟩⟩
      exact Finset.mem_biUnion.2 ⟨P, hP, hwint⟩
    · rintro ⟨P, hP, hwb⟩
      rcases Finset.mem_sdiff.1 hwb with ⟨hwP, hwnint⟩
      refine ⟨Finset.mem_biUnion.2 ⟨P, hP, hwP⟩, fun hmem => ?_⟩
      rcases Finset.mem_biUnion.1 hmem with ⟨Q, hQ, hwQint⟩
      have hwQ : w ∈ Q := (mem_interiorVerts.1 hwQint).1
      by_cases hPQ : P = Q
      · subst hPQ; exact hwnint hwQint
      · exact Finset.disjoint_left.1 (hdisj P hP Q hQ hPQ) hwP hwQ
  exact ⟨hdisj, hind, hint, hbnd⟩

end TwoSectionGeometry

/-! ## Section 3: Explicit Parameters and Numerical Consequences (NC1)–(NC2) -/

section Parameters

/-- Number of partition slices `s = ⌈1 / ε'⌉`. -/
noncomputable def paramS (ε' : ℝ) : ℕ := Nat.ceil (1 / ε')

/-- Gadget depth `t = ⌈2 / ε'⌉ + 1`. -/
noncomputable def paramT (ε' : ℝ) : ℕ := Nat.ceil (2 / ε') + 1

/-- Gadget size bound `K = ⌈k^2 Δ / ε'⌉^t`. -/
noncomputable def paramK (k Δ : ℕ) (ε' : ℝ) : ℕ :=
  (Nat.ceil (((k ^ 2 * Δ : ℕ) : ℝ) / ε')) ^ (paramT ε')

/-- Gadget separation distance `D = 2 ⌈2 K / ε'⌉ + 1`. -/
noncomputable def paramD (k Δ : ℕ) (ε' : ℝ) : ℕ :=
  2 * Nat.ceil ((2 * (paramK k Δ ε' : ℝ)) / ε') + 1

/-- Upper bound `N_gad` on the number of canonical `t`-gadget isomorphism types. -/
noncomputable def paramNgad (k Δ : ℕ) (ε' : ℝ) : ℕ :=
  (paramK k Δ ε' + 1) * (paramT ε' + 1) ^ (paramK k Δ ε') *
    2 ^ ((paramK k Δ ε').choose k)

/-- Threshold `Ω_0(k, Δ, ε')` ensuring all numerical inequalities (NC1)–(NC2) hold for `ω ≥ Ω_0`. -/
noncomputable def paramOmega0 (k Δ : ℕ) (ε' : ℝ) : ℝ :=
  let s := paramS ε'
  let K := paramK k Δ ε'
  let D := paramD k Δ ε'
  let Ng := paramNgad k Δ ε'
  max ((Ng : ℝ) * (((k * Δ : ℕ) : ℝ) ^ (D + 2 * K)))
    (max (2 * (8 * (s : ℝ)) ^ K * (K : ℝ) ^ (K + 3))
      (max (32 * (k : ℝ) * (s : ℝ) * ((K.choose k : ℕ) : ℝ))
        (max (8 * (s : ℝ) * (K : ℝ) * (2 : ℝ) ^ (K + K.choose k))
          (max ((32 / ε') ^ 2)
            (max (64 * (s : ℝ) ^ 2 * (K : ℝ) ^ 4)
              (1000 * (s : ℝ) * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 * (K : ℝ) ^ 2 *
                (11 : ℝ) ^ (2 * k) * (k.factorial : ℝ)))))))

/-- Vertex threshold `n_0(k, Δ, ε') = max 24 ⌈Ω_0^(1 / ε')⌉`. -/
noncomputable def paramN0 (k Δ : ℕ) (ε' : ℝ) : ℕ :=
  max 24 (Nat.ceil ((paramOmega0 k Δ ε') ^ (1 / ε')))

lemma paramS_ge {ε' : ℝ} (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20) : 20 ≤ paramS ε' := by
  have h1 : (20 : ℝ) ≤ 1 / ε' := by rw [le_div_iff₀ hε0]; linarith
  have h2 : (20 : ℝ) ≤ (paramS ε' : ℝ) := h1.trans (Nat.le_ceil _)
  exact_mod_cast h2

lemma paramS_pos {ε' : ℝ} (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20) : 0 < paramS ε' :=
  lt_of_lt_of_le (by omega) (paramS_ge hε0 hε1)

lemma one_div_le_paramS {ε' : ℝ} : 1 / ε' ≤ (paramS ε' : ℝ) :=
  Nat.le_ceil _

lemma paramT_ge {ε' : ℝ} (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20) : 41 ≤ paramT ε' := by
  unfold paramT
  have h1 : (40 : ℝ) ≤ 2 / ε' := by rw [le_div_iff₀ hε0]; linarith
  have h2 : (40 : ℝ) ≤ (Nat.ceil (2 / ε') : ℝ) := h1.trans (Nat.le_ceil _)
  have h40 : 40 ≤ Nat.ceil (2 / ε') := by exact_mod_cast h2
  omega

lemma two_div_le_paramT_sub_one {ε' : ℝ} : 2 / ε' ≤ ((paramT ε' - 1 : ℕ) : ℝ) := by
  unfold paramT
  simp only [Nat.add_sub_cancel]
  exact Nat.le_ceil _

lemma paramK_ge_two {k Δ : ℕ} {ε' : ℝ} (hk : 3 ≤ k) (hΔ : 1 ≤ Δ)
    (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20) : 2 ≤ paramK k Δ ε' := by
  unfold paramK
  have h1 : (9 : ℝ) ≤ ((k ^ 2 * Δ : ℕ) : ℝ) := by
    have : 9 ≤ k ^ 2 * Δ := by nlinarith
    exact_mod_cast this
  have h2 : (2 : ℝ) ≤ ((k ^ 2 * Δ : ℕ) : ℝ) / ε' := by
    rw [le_div_iff₀ hε0]; linarith
  have h3 : (2 : ℝ) ≤ (Nat.ceil (((k ^ 2 * Δ : ℕ) : ℝ) / ε') : ℝ) := h2.trans (Nat.le_ceil _)
  have hbase : 2 ≤ Nat.ceil (((k ^ 2 * Δ : ℕ) : ℝ) / ε') := by exact_mod_cast h3
  have ht : 1 ≤ paramT ε' := le_trans (by omega) (paramT_ge hε0 hε1)
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ paramT ε' := Nat.pow_le_pow_right (by omega) ht
    _ ≤ (Nat.ceil (((k ^ 2 * Δ : ℕ) : ℝ) / ε')) ^ paramT ε' := Nat.pow_le_pow_left hbase _

lemma paramD_ge_three {k Δ : ℕ} {ε' : ℝ} (hk : 3 ≤ k) (hΔ : 1 ≤ Δ)
    (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20) : 3 ≤ paramD k Δ ε' := by
  unfold paramD
  have hK : 2 ≤ paramK k Δ ε' := paramK_ge_two hk hΔ hε0 hε1
  have hK' : (2 : ℝ) ≤ (paramK k Δ ε' : ℝ) := by exact_mod_cast hK
  have h1 : (1 : ℝ) ≤ (2 * (paramK k Δ ε' : ℝ)) / ε' := by
    rw [le_div_iff₀ hε0]; linarith
  have h2 : (1 : ℝ) ≤ (Nat.ceil ((2 * (paramK k Δ ε' : ℝ)) / ε') : ℝ) := h1.trans (Nat.le_ceil _)
  have hceil : 1 ≤ Nat.ceil ((2 * (paramK k Δ ε' : ℝ)) / ε') := by exact_mod_cast h2
  omega

lemma paramOmega0_ge_64s2K4 {k Δ : ℕ} {ε' : ℝ} :
    64 * (paramS ε' : ℝ) ^ 2 * (paramK k Δ ε' : ℝ) ^ 4 ≤ paramOmega0 k Δ ε' := by
  unfold paramOmega0
  exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

lemma paramOmega0_ge_Ngad_ball {k Δ : ℕ} {ε' : ℝ} :
    (paramNgad k Δ ε' : ℝ) * (((k * Δ : ℕ) : ℝ) ^ (paramD k Δ ε' + 2 * paramK k Δ ε')) ≤
      paramOmega0 k Δ ε' := by
  unfold paramOmega0
  exact le_max_left _ _

lemma paramOmega0_ge_doubleCount {k Δ : ℕ} {ε' : ℝ} :
    2 * (8 * (paramS ε' : ℝ)) ^ (paramK k Δ ε') * (paramK k Δ ε' : ℝ) ^ (paramK k Δ ε' + 3) ≤
      paramOmega0 k Δ ε' := by
  unfold paramOmega0
  exact le_trans (le_max_left _ _) (le_max_right _ _)

lemma paramOmega0_ge_32ksChoose {k Δ : ℕ} {ε' : ℝ} :
    32 * (k : ℝ) * (paramS ε' : ℝ) * (((paramK k Δ ε').choose k : ℕ) : ℝ) ≤
      paramOmega0 k Δ ε' := by
  unfold paramOmega0
  exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

lemma paramOmega0_ge_unionPrefactor {k Δ : ℕ} {ε' : ℝ} :
    8 * (paramS ε' : ℝ) * (paramK k Δ ε' : ℝ) *
        (2 : ℝ) ^ (paramK k Δ ε' + (paramK k Δ ε').choose k) ≤
      paramOmega0 k Δ ε' := by
  unfold paramOmega0
  exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _)))

lemma paramOmega0_ge_invEpsSq {k Δ : ℕ} {ε' : ℝ} :
    (32 / ε') ^ 2 ≤ paramOmega0 k Δ ε' := by
  unfold paramOmega0
  exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))))

lemma paramOmega0_ge_1000fac {k Δ : ℕ} {ε' : ℝ} :
    1000 * (paramS ε' : ℝ) * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 * (paramK k Δ ε' : ℝ) ^ 2 *
        (11 : ℝ) ^ (2 * k) * (k.factorial : ℝ) ≤
      paramOmega0 k Δ ε' := by
  unfold paramOmega0
  exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

lemma paramOmega0_pos {k Δ : ℕ} {ε' : ℝ} (hε0 : 0 < ε') : 0 < paramOmega0 k Δ ε' := by
  have h : 0 < (32 / ε') ^ 2 := by positivity
  exact lt_of_lt_of_le h paramOmega0_ge_invEpsSq

lemma omega_ge_paramOmega0 {k Δ n : ℕ} {ε' : ℝ} (hε0 : 0 < ε') (hn : paramN0 k Δ ε' ≤ n) :
    paramOmega0 k Δ ε' ≤ (n : ℝ) ^ ε' := by
  have hceil : Nat.ceil ((paramOmega0 k Δ ε') ^ (1 / ε')) ≤ n :=
    le_trans (le_max_right _ _) hn
  have h1 : (paramOmega0 k Δ ε') ^ (1 / ε') ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hpos : 0 ≤ paramOmega0 k Δ ε' := (paramOmega0_pos hε0).le
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hpos _) h1 hε0.le
  rw [← Real.rpow_mul hpos, one_div_mul_cancel hε0.ne', Real.rpow_one] at h2
  exact h2

lemma omega_le_n {n : ℕ} {ε' : ℝ} (hn : 1 ≤ n) (hε1 : ε' ≤ 1) :
    (n : ℝ) ^ ε' ≤ (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc (n : ℝ) ^ ε' ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hε1
    _ = (n : ℝ) := Real.rpow_one _

lemma omega_ge_two {k Δ n : ℕ} {ε' : ℝ} (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n) : (2 : ℝ) ≤ (n : ℝ) ^ ε' := by
  have h1 := omega_ge_paramOmega0 hε0 hn
  have h2 : (32 / ε') ^ 2 ≤ paramOmega0 k Δ ε' := paramOmega0_ge_invEpsSq
  have h3 : (640 : ℝ) ≤ 32 / ε' := by rw [le_div_iff₀ hε0]; linarith
  nlinarith

lemma union_exponent_bound {k Δ n : ℕ} {ε' : ℝ} (hk : 3 ≤ k) (hΔ : 1 ≤ Δ)
    (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20) (hn : paramN0 k Δ ε' ≤ n) :
    ((paramK k Δ ε' : ℝ) + 3 * ((n : ℝ) ^ ε') ^ 3 + 1) * Real.log (n : ℝ) ≤
      (1 / 2 : ℝ) * ((n : ℝ) ^ ε') ^ 4 := by
  set ω : ℝ := (n : ℝ) ^ ε'
  have hω_ge_O : paramOmega0 k Δ ε' ≤ ω := omega_ge_paramOmega0 hε0 hn
  have hω_ge_2 : 2 ≤ ω := omega_ge_two hε0 hε1 hn
  have hω_pos : 0 < ω := by linarith
  have hK_le_ω : (paramK k Δ ε' : ℝ) ≤ ω := by
    have hK2 : (2 : ℝ) ≤ (paramK k Δ ε' : ℝ) := by exact_mod_cast paramK_ge_two hk hΔ hε0 hε1
    have hs1 : (1 : ℝ) ≤ (paramS ε' : ℝ) := by exact_mod_cast (paramS_pos hε0 hε1)
    have h64 : 64 * (paramS ε' : ℝ) ^ 2 * (paramK k Δ ε' : ℝ) ^ 4 ≤ ω :=
      paramOmega0_ge_64s2K4.trans hω_ge_O
    have hK4 : (paramK k Δ ε' : ℝ) ≤ (paramK k Δ ε' : ℝ) ^ 4 := by
      have : (paramK k Δ ε' : ℝ) ^ 1 ≤ (paramK k Δ ε' : ℝ) ^ 4 :=
        pow_le_pow_right₀ (by linarith) (by omega)
      simpa using this
    have hs2 : (1 : ℝ) ≤ (paramS ε' : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hsum_le : (paramK k Δ ε' : ℝ) + 3 * ω ^ 3 + 1 ≤ 4 * ω ^ 3 := by
    have hω2 : 2 * ω ≤ ω ^ 2 := by nlinarith
    have hω3 : 4 * ω ≤ ω ^ 3 := by
      have : ω ^ 3 = ω ^ 2 * ω := by ring
      nlinarith
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 24 ≤ n := le_trans (le_max_left _ _) hn
    positivity
  have hlog_n : Real.log (n : ℝ) ≤ (4 / ε') * ω ^ (1 / 4 : ℝ) := by
    have hlog_ω : Real.log ω = ε' * Real.log (n : ℝ) := by
      simp only [ω, Real.log_rpow hn_pos]
    have hlog_q : Real.log (ω ^ (1 / 4 : ℝ)) = (1 / 4 : ℝ) * Real.log ω :=
      Real.log_rpow hω_pos (1 / 4 : ℝ)
    have hle_exp : Real.log (ω ^ (1 / 4 : ℝ)) ≤ ω ^ (1 / 4 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hω_pos (1 / 4 : ℝ))]
    have hmul : (ε' / 4) * Real.log (n : ℝ) ≤ ω ^ (1 / 4 : ℝ) := by
      linarith
    have : Real.log (n : ℝ) ≤ (4 / ε') * ω ^ (1 / 4 : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε0]
      linarith
    exact this
  have h32_le : 32 / ε' ≤ ω ^ (3 / 4 : ℝ) := by
    have hsq : (32 / ε') ^ 2 ≤ ω := paramOmega0_ge_invEpsSq.trans hω_ge_O
    have h1 : (32 / ε') ≤ ω ^ (1 / 2 : ℝ) := by
      have hpos32 : 0 ≤ 32 / ε' := by positivity
      have := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (32 / ε') 2, ← Real.rpow_mul hpos32] at this
      norm_num at this
      exact this
    have h2 : ω ^ (1 / 2 : ℝ) ≤ ω ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact h1.trans h2
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := by
    apply Real.log_nonneg
    have : 24 ≤ n := le_trans (le_max_left _ _) hn
    exact_mod_cast (by omega : 1 ≤ n)
  have hpow_eq : ω ^ (3 : ℝ) * ω ^ (3 / 4 : ℝ) * ω ^ (1 / 4 : ℝ) = ω ^ 4 := by
    rw [← Real.rpow_add hω_pos, ← Real.rpow_add hω_pos]
    norm_num
  have hω3 : ω ^ (3 : ℝ) = ω ^ 3 := Real.rpow_natCast ω 3
  calc ((paramK k Δ ε' : ℝ) + 3 * ω ^ 3 + 1) * Real.log (n : ℝ)
      ≤ (4 * ω ^ 3) * ((4 / ε') * ω ^ (1 / 4 : ℝ)) :=
        mul_le_mul hsum_le hlog_n hlog_nonneg (by positivity)
    _ = (1 / 2 : ℝ) * (ω ^ (3 : ℝ) * (32 / ε') * ω ^ (1 / 4 : ℝ)) := by rw [hω3]; ring
    _ ≤ (1 / 2 : ℝ) * (ω ^ (3 : ℝ) * ω ^ (3 / 4 : ℝ) * ω ^ (1 / 4 : ℝ)) := by
        gcongr
    _ = (1 / 2 : ℝ) * ω ^ 4 := by rw [hpow_eq]

lemma union_prefactor_le_exp {k Δ n : ℕ} {ε' : ℝ}
    (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20) (hn : paramN0 k Δ ε' ≤ n) :
    8 * (paramS ε' : ℝ) * (paramK k Δ ε' : ℝ) *
        (2 : ℝ) ^ (paramK k Δ ε' + (paramK k Δ ε').choose k) ≤
      Real.exp ((1 / 4 : ℝ) * ((n : ℝ) ^ ε') ^ 4) := by
  set ω : ℝ := (n : ℝ) ^ ε'
  have h1 : 8 * (paramS ε' : ℝ) * (paramK k Δ ε' : ℝ) *
      (2 : ℝ) ^ (paramK k Δ ε' + (paramK k Δ ε').choose k) ≤ ω :=
    paramOmega0_ge_unionPrefactor.trans (omega_ge_paramOmega0 hε0 hn)
  have h2 : 2 ≤ ω := omega_ge_two hε0 hε1 hn
  have h3 : ω ≤ (1 / 4 : ℝ) * ω ^ 4 := by
    have hω2 : 2 * ω ≤ ω ^ 2 := by nlinarith
    have hω4 : 4 * ω ^ 2 ≤ ω ^ 4 := by
      have : ω ^ 4 = (ω ^ 2) ^ 2 := by ring
      nlinarith
    nlinarith
  have h4 : (1 / 4 : ℝ) * ω ^ 4 ≤ Real.exp ((1 / 4 : ℝ) * ω ^ 4) := by
    linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * ω ^ 4)]
  linarith

end Parameters

/-! ## Section 4: Legality, Extensions, Gadgets, Admissible Pairs & Shared Interfaces -/

section Interfaces

/-- Legality of an edge finset `E`: every nonempty `F ⊆ E` satisfies
`ω^(8 |F|) * n ≤ n^(|V(F)|) * p₁^(|F|)`. -/
def IsLegal (n : ℕ) (ε' p₁ : ℝ) {V : Type*} [DecidableEq V] (E : Finset (Finset V)) : Prop :=
  ∀ F ⊆ E, F.Nonempty →
    ((n : ℝ) ^ ε') ^ (8 * F.card) * (n : ℝ) ≤ (n : ℝ) ^ (edgeVerts F).card * p₁ ^ F.card

/-- Membership in `ℋ_n^(k)(Δ, ε', p₁)`: `Δ(H) ≤ Δ` and `H.edges` is legal. -/
def InFamilyH (k n Δ : ℕ) (ε' p₁ : ℝ) (H : UniformHypergraph k (Fin n)) : Prop :=
  maxDegree H ≤ Δ ∧ IsLegal n ε' p₁ H.edges

/-- `IsExtension E R F`: `F ⊆ E` is a nonempty collection of edges not contained in `R` such that
every vertex of `F` is 2-section reachable in `F` from some vertex of `R`. -/
def IsExtension {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (R : Finset V) (F : Finset (Finset V)) : Prop :=
  F ⊆ E ∧ F.Nonempty ∧ (∀ e ∈ F, ¬ e ⊆ R) ∧
    ∀ v ∈ edgeVerts F, ∃ r ∈ R, TwoSecReach F r v

/-- `IsEasyExt n ε' p₁ R F`: `ω^(7 |F|) ≤ n^(|V(F) \ R|) * p₁^(|F|)`. -/
def IsEasyExt (n : ℕ) (ε' p₁ : ℝ) {V : Type*} [DecidableEq V]
    (R : Finset V) (F : Finset (Finset V)) : Prop :=
  ((n : ℝ) ^ ε') ^ (7 * F.card) ≤ (n : ℝ) ^ ((edgeVerts F) \ R).card * p₁ ^ F.card

/-- `NoHardExt n ε' p₁ E R`: every extension `F` of `R` in `E` is easy. -/
def NoHardExt (n : ℕ) (ε' p₁ : ℝ) {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (R : Finset V) : Prop :=
  ∀ F, IsExtension E R F → IsEasyExt n ε' p₁ R F

/-- `IsSuitable k n K D ε' p₁ H W`: `W` decomposes into parts of size `1 ≤ |P| ≤ K` at pairwise
2-section distance `≥ D` in `H`, each having no hard extensions in `H`. -/
def IsSuitable (k n K D : ℕ) (ε' p₁ : ℝ) (H : UniformHypergraph k (Fin n))
    (W : Finset (Fin n)) : Prop :=
  ∃ parts : Finset (Finset (Fin n)),
    (∀ P ∈ parts, 1 ≤ P.card ∧ P.card ≤ K ∧ NoHardExt n ε' p₁ H.edges P) ∧
    (∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → DistAtLeast H D P Q) ∧
    W = parts.biUnion id

/-- Uncoloured `s₀`-goodness of `G₁` for embedding `H` (Section 3.1 / Lemma A). -/
def IsPreEmbedGood (k n K D : ℕ) (ε' p₁ s₀ : ℝ)
    (H : UniformHypergraph k (Fin n)) (G₁ : Finset (Finset (Fin n))) : Prop :=
  ∀ X : Finset (Fin n), (X.card : ℝ) ≤ s₀ →
    ∃ W : Finset (Fin n),
      IsSuitable k n K D ε' p₁ H W ∧ W.card ≤ K * X.card ∧
      ∃ φ₀ : Fin n → Fin n,
        Set.InjOn φ₀ (W : Set (Fin n)) ∧
        (∀ e ∈ inducedEdges H W, e.image φ₀ ∈ G₁) ∧
        X ⊆ (interiorVerts H W).image φ₀

/-- Balanced partition slice `V_j = { x : Fin n | x.val % s = j.val }` of `Fin n`. -/
def partSlice (n s : ℕ) (j : Fin s) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => x.val % s = j.val

lemma partSlice_disjoint {n s : ℕ} {j₁ j₂ : Fin s} (h : j₁ ≠ j₂) :
    Disjoint (partSlice n s j₁) (partSlice n s j₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have h1 : x.val % s = j₁.val := (Finset.mem_filter.1 hx₁).2
  have h2 : x.val % s = j₂.val := (Finset.mem_filter.1 hx₂).2
  exact h (Fin.ext (h1.symm.trans h2))

lemma card_partSlice_ge {n s : ℕ} (hs : 0 < s) (j : Fin s) :
    n / s ≤ (partSlice n s j).card := by
  let f : Fin (n / s) → Fin n := fun i =>
    ⟨i.val * s + j.val, by
      have h1 : (i.val + 1) * s ≤ (n / s) * s := Nat.mul_le_mul_right s i.isLt
      have h2 : (n / s) * s ≤ n := Nat.div_mul_le_self n s
      have h3 : i.val * s + j.val < (i.val + 1) * s := by
        have := j.isLt; rw [Nat.add_mul, Nat.one_mul]; omega
      omega⟩
  have hmaps : Set.MapsTo f (Finset.univ : Finset (Fin (n / s))) (partSlice n s j) := by
    intro i _
    simp only [Finset.mem_coe, partSlice, Finset.mem_filter, Finset.mem_univ, true_and, f]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin (n / s))) := by
    intro i₁ _ i₂ _ heq
    have hval : i₁.val * s + j.val = i₂.val * s + j.val := congrArg Fin.val heq
    have hmul : i₁.val * s = i₂.val * s := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hs hmul)
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  simpa using hcard

/-- Existence of `⌈δ n⌉` pairwise-distance-`≥ D` isomorphic copies of a single canonical
`t`-gadget type in `H` (conclusion of Lemma 3.3(3)). -/
def HasWellSeparatedGadgets (k n Δ : ℕ) (ε' p₁ : ℝ)
    (H : UniformHypergraph k (Fin n)) : Prop :=
  let t := paramT ε'
  let K := paramK k Δ ε'
  let D := paramD k Δ ε'
  let m := Nat.ceil ((n : ℝ) ^ (-ε') * (n : ℝ))
  ∃ (r : ℕ) (hr1 : 1 ≤ r) (_hrK : r ≤ K)
    (J : UniformHypergraph k (Fin r))
    (v₀ : Fin r)
    (T : Fin (t + 1) → Finset (Fin r))
    (t_star : ℕ) (_ht_star : t_star ≤ t),
    IsLegal n ε' p₁ J.edges ∧
    T ⟨0, Nat.zero_lt_succ t⟩ = {v₀} ∧
    T ⟨t, Nat.lt_succ_self t⟩ = Finset.univ ∧
    (∀ i (hi : i < t), T ⟨i, by omega⟩ ⊆ T ⟨i + 1, by omega⟩) ∧
    (∀ i (hi : i < t), closedNbhd J (T ⟨i, by omega⟩) ⊆ T ⟨i + 1, by omega⟩) ∧
    (∀ i : Fin (t + 1), NoHardExt n ε' p₁ J.edges (T i)) ∧
    (∀ i (hi : i ≤ t), t_star ≤ i → T ⟨i, by omega⟩ = Finset.univ) ∧
    (∀ i (hi : i < t_star),
      T ⟨i, by omega⟩ ≠ T ⟨i + 1, by omega⟩ ∧
      (inducedEdges J (T ⟨i, by omega⟩)).card < (inducedEdges J (T ⟨i + 1, by omega⟩)).card ∧
      (relBoundary (inducedEdges J (T ⟨i + 1, by omega⟩))
        (inducedEdges J (T ⟨i, by omega⟩)) (T ⟨i, by omega⟩)).Nonempty) ∧
    ∃ τ : Fin m → (Fin r → Fin n),
      (∀ a : Fin m, Function.Injective (τ a)) ∧
      (∀ a : Fin m, NoHardExt n ε' p₁ H.edges (Finset.univ.image (τ a))) ∧
      (∀ a : Fin m, inducedEdges H (Finset.univ.image (τ a)) =
        J.edges.image (Finset.image (τ a))) ∧
      (∀ a : Fin m, (T ⟨t - 1, by omega⟩).image (τ a) ⊆
        interiorVerts H (Finset.univ.image (τ a))) ∧
      (∀ a b : Fin m, a ≠ b →
        DistAtLeast H D (Finset.univ.image (τ a)) (Finset.univ.image (τ b)))

/-- Admissible pair `(J, L)` on `Fin r` (`1 ≤ r ≤ K`): `L` is legal, `V_J ⊂neq Fin r` is nonempty,
`e(L) > e(L[V_J])`, and `V_J` has no hard extensions in `L`. -/
def IsAdmissiblePair (k n K : ℕ) (ε' p₁ : ℝ) {r : ℕ}
    (L : UniformHypergraph k (Fin r)) (V_J : Finset (Fin r)) : Prop :=
  1 ≤ r ∧ r ≤ K ∧ IsLegal n ε' p₁ L.edges ∧ V_J.Nonempty ∧ V_J ≠ Finset.univ ∧
    (inducedEdges L V_J).card < L.edges.card ∧ NoHardExt n ε' p₁ L.edges V_J

/-- A singleton root `{v₀}` inside any legal `L` (`1 < r ≤ K`, `L.edges.Nonempty`) is
automatically an admissible pair. -/
lemma admissiblePair_singleton {k n K r : ℕ} {ε' p₁ : ℝ}
    (hk : 3 ≤ k) (hn : 2 ≤ n) (hε0 : 0 < ε') (hp₁ : 0 ≤ p₁)
    (hr1 : 1 < r) (hrK : r ≤ K)
    (L : UniformHypergraph k (Fin r)) (hlegal : IsLegal n ε' p₁ L.edges)
    (hne : L.edges.Nonempty) (v₀ : Fin r) :
    IsAdmissiblePair k n K ε' p₁ L {v₀} := by
  have hind0 : inducedEdges L {v₀} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rcases mem_inducedEdges.1 he with ⟨heL, hesub⟩
    have hcard : e.card ≤ 1 := (Finset.card_le_card hesub).trans (by simp)
    rw [L.edge_card e heL] at hcard
    omega
  refine ⟨by omega, hrK, hlegal, Finset.singleton_nonempty v₀, ?_, ?_, ?_⟩
  · intro heq
    have hcard := congrArg Finset.card heq
    simp at hcard
    omega
  · rw [hind0, Finset.card_empty]
    exact Finset.card_pos.2 hne
  · intro F ⟨hFE, hFne, _, _⟩
    unfold IsEasyExt
    have hleg := hlegal F hFE hFne
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hω_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ε' :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hε0.le
    have hcard_sdiff : (edgeVerts F).card ≤ ((edgeVerts F) \ {v₀}).card + 1 := by
      have hsub : edgeVerts F ⊆ ((edgeVerts F) \ {v₀}) ∪ {v₀} := by
        intro x hx
        by_cases h : x = v₀
        · exact Finset.mem_union_right _ (Finset.mem_singleton.2 h)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, by simp [h]⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp))
    have hpow_le : (n : ℝ) ^ (edgeVerts F).card ≤ (n : ℝ) ^ ((edgeVerts F) \ {v₀}).card * (n : ℝ) := by
      calc (n : ℝ) ^ (edgeVerts F).card
          ≤ (n : ℝ) ^ (((edgeVerts F) \ {v₀}).card + 1) :=
            pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) hcard_sdiff
        _ = (n : ℝ) ^ ((edgeVerts F) \ {v₀}).card * (n : ℝ) := pow_succ _ _
    have hω78 : ((n : ℝ) ^ ε') ^ (7 * F.card) ≤ ((n : ℝ) ^ ε') ^ (8 * F.card) :=
      pow_le_pow_right₀ hω_ge1 (by omega)
    have hmul : ((n : ℝ) ^ ε') ^ (7 * F.card) * (n : ℝ) ≤
        ((n : ℝ) ^ ((edgeVerts F) \ {v₀}).card * p₁ ^ F.card) * (n : ℝ) := by
      calc ((n : ℝ) ^ ε') ^ (7 * F.card) * (n : ℝ)
          ≤ ((n : ℝ) ^ ε') ^ (8 * F.card) * (n : ℝ) := by gcongr
        _ ≤ (n : ℝ) ^ (edgeVerts F).card * p₁ ^ F.card := hleg
        _ ≤ ((n : ℝ) ^ ((edgeVerts F) \ {v₀}).card * (n : ℝ)) * p₁ ^ F.card :=
            mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hp₁ _)
        _ = ((n : ℝ) ^ ((edgeVerts F) \ {v₀}).card * p₁ ^ F.card) * (n : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul hn_pos

/-- Extension boundary `∂_L J = relBoundary L.edges (inducedEdges L V_J) V_J`. -/
def extBoundary {k r : ℕ} (L : UniformHypergraph k (Fin r)) (V_J : Finset (Fin r)) :
    Finset (Fin r) :=
  relBoundary L.edges (inducedEdges L V_J) V_J

/-- First boundary degree `d_𝒥^*(x)` of an `m`-tuple `ψs : Fin m → (Fin r → Fin n)` on `B`. -/
def tupleDeg1 {m r n : ℕ} (ψs : Fin m → (Fin r → Fin n)) (B : Finset (Fin r)) (x : Fin n) : ℕ :=
  (Finset.univ.filter fun α : Fin m => x ∈ B.image (ψs α)).card

/-- Pair boundary degree `d_𝒥^*(x, y)` of an `m`-tuple `ψs : Fin m → (Fin r → Fin n)` on `B`. -/
def tupleDeg2 {m r n : ℕ} (ψs : Fin m → (Fin r → Fin n)) (B : Finset (Fin r))
    (x y : Fin n) : ℕ :=
  (Finset.univ.filter fun α : Fin m => x ∈ B.image (ψs α) ∧ y ∈ B.image (ψs α)).card

/-- The deterministic event of uncoloured Lemma 3.7 on a `k`-graph `G₁`:
every admissible layer extension admits an avoiding copy in `G₁`. -/
def HasLayerExtEvent (k n Δ : ℕ) (ε' p₁ : ℝ) (G₁ : Finset (Finset (Fin n))) : Prop :=
  let s := paramS ε'
  let K := paramK k Δ ε'
  let ω := (n : ℝ) ^ ε'
  ∀ (j : Fin s) (r : ℕ) (L : UniformHypergraph k (Fin r)) (V_J : Finset (Fin r)),
    IsAdmissiblePair k n K ε' p₁ L V_J →
    ∀ (m : ℕ), 1 ≤ m → m ≤ n →
    ∀ (ψs : Fin m → (Fin r → Fin n)),
      (∀ α : Fin m, Set.InjOn (ψs α) (V_J : Set (Fin r))) →
      (∀ x : Fin n, (tupleDeg1 ψs (extBoundary L V_J) x : ℝ) ≤
        ((K ^ 2 * m : ℕ) : ℝ) / (n : ℝ) + 1) →
      (∀ x y : Fin n, x ≠ y → tupleDeg2 ψs (extBoundary L V_J) x y ≤ 1) →
    ∀ (S : Finset (Fin n)) (Y : Finset (Finset (Fin n))),
      (∀ e ∈ Y, e.card = 2) →
      (S.card : ℝ) ≤ (n : ℝ) / (2 * (s : ℝ)) →
      ((S.card + Y.card : ℕ) : ℝ) ≤ ω ^ 3 * (m : ℝ) →
      (Y.card : ℝ) ≤ ((K ^ 2 * n : ℕ) : ℝ) →
      ∃ (α : Fin m) (ψ' : Fin r → Fin n),
        Function.Injective ψ' ∧
        (∀ u ∈ V_J, ψ' u = ψs α u) ∧
        (∀ u : Fin r, u ∉ V_J → ψ' u ∈ partSlice n s j \ S) ∧
        (∀ u v : Fin r, u ∉ V_J → v ∉ V_J → u ≠ v → ({ψ' u, ψ' v} : Finset (Fin n)) ∉ Y) ∧
        (∀ e ∈ L.edges \ inducedEdges L V_J, e.image ψ' ∈ G₁)

/-- Failure probability of `HasLayerExtEvent k n Δ ε' p₁` under `G₁ ~ V_{p₁}(completeEdgesFinset k n)`. -/
noncomputable def layerExtFailProb (k n Δ : ℕ) (ε' p₁ : ℝ) : ℝ :=
  ∑ G₁ ∈ (completeEdgesFinset k n).powerset.filter
      (fun G₁ => ¬ HasLayerExtEvent k n Δ ε' p₁ G₁),
    bernProb (completeEdgesFinset k n) p₁ G₁

/-- Shared interface statement for the Injection LLL avoidance corollary (Lemma 4.1(1)–(3)). -/
def InjectionLLLAvoidSpec : Prop :=
  ∀ {n : ℕ} {U V : Finset (Fin n)} (_hcard : U.card = V.card) (_hU : 1 ≤ U.card)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (dom : ι → Finset (Fin n)) (val : ι → (Fin n → Fin n))
    (_hdom_ne : ∀ i, (dom i).Nonempty)
    (_hdom_sub : ∀ i, dom i ⊆ U)
    (_hval_inj : ∀ i, Set.InjOn (val i) (dom i : Set (Fin n)))
    (_hval_sub : ∀ i, (dom i).image (val i) ⊆ V)
    (x : ι → ℝ)
    (_hx0 : ∀ i, 0 ≤ x i) (_hx_lt : ∀ i, x i < 1 / 2)
    (_hlll : ∀ i,
      ((U.card - (dom i).card).factorial : ℝ) / (U.card.factorial : ℝ) ≤
        x i * (4 : ℝ) ^ (-(∑ j ∈ Finset.univ.filter (fun j : ι =>
          j ≠ i ∧ ((dom i ∩ dom j).Nonempty ∨
            ((dom i).image (val i) ∩ (dom j).image (val j)).Nonempty)), x j))),
    ∃ φ : { u : Fin n // u ∈ U } ≃ { v : Fin n // v ∈ V },
      ∀ i : ι, ∃ u : { u : Fin n // u ∈ U }, u.1 ∈ dom i ∧ (φ u).1 ≠ val i u.1

/-- Shared interface statement for the rooted connected `s`-edge sub-hypergraph count (Section 4.2). -/
def ConnectedRootedCountSpec : Prop :=
  ∀ {k n Δ : ℕ} (_hk : 3 ≤ k) (_hΔ_pos : 1 ≤ Δ)
    (H : UniformHypergraph k (Fin n)) (_hΔ : maxDegree H ≤ Δ)
    (z : Fin n) (s : ℕ) (_hs : 1 ≤ s),
    ((H.edges.powerset.filter fun B =>
        B.card = s ∧ z ∈ edgeVerts B ∧ TwoSecConn B (edgeVerts B)).card : ℝ) ≤
      ((4 * k * Δ : ℕ) : ℝ) ^ s

end Interfaces

end HypergraphSpanning1DensityUniversality

