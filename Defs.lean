module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Probability.Distributions.SetBernoulli

/-!
# Shared Definitions for Spanning 1-Density Universality in Random k-Uniform Hypergraphs

This file mirrors verbatim the custom definitions from `Challenge.lean` (with zero `sorry`s) so
that `Solution.lean` and helper modules can `public import Defs` while `Challenge.lean` stays
standalone for Palomar.

Source references:
- Parczyk and Person, *Spanning structures and universality in sparse hypergraphs*,
  Random Structures & Algorithms, 2016 (`arXiv:1504.02243`, Theorem 1.2 and Section 6).
- Campos, Morris, Morris, and Riordan (`arXiv:2612.11595`, Conjecture 6.1).
-/

@[expose] public section

namespace HypergraphSpanning1DensityUniversality

/-- A finite simple `k`-uniform hypergraph on vertex type `V`: a finite set of edges, each of
cardinality exactly `k`. -/
structure UniformHypergraph (k : ℕ) (V : Type*) where
  /-- The finite set of hyperedges. -/
  edges : Finset (Finset V)
  /-- Every hyperedge has cardinality `k`. -/
  edge_card : ∀ e ∈ edges, e.card = k

/-- The degree `deg_H(v)` of a vertex `v` in a `k`-uniform hypergraph `H` on `Fin n`:
the number of hyperedges of `H` containing `v`. -/
def vertexDegree {k n : ℕ} (H : UniformHypergraph k (Fin n)) (v : Fin n) : ℕ :=
  (H.edges.filter (fun e => v ∈ e)).card

/-- The maximum vertex degree `Δ(H) = max_{v ∈ Fin n} deg_H(v)` of `H` (`0` when `n = 0`). -/
def maxDegree {k n : ℕ} (H : UniformHypergraph k (Fin n)) : ℕ :=
  (Finset.univ : Finset (Fin n)).sup (vertexDegree H)

/-- The `1`-density `m₁(H) = max { e(F) / (v(F) - 1) : F ⊆ H, v(F) ≥ 2 }` of a `k`-uniform
hypergraph `H` on `Fin n`. Because every subhypergraph `F` with vertex set `W` satisfies
`e(F) ≤ |{e ∈ E(H) : e ⊆ W}|`, the supremum over all subhypergraphs with `v(F) ≥ 2` equals the
supremum over induced subhypergraphs `H[W]` with `|W| ≥ 2`. Takes value `0` when `n < 2`. -/
noncomputable def oneDensity {k n : ℕ} (H : UniformHypergraph k (Fin n)) : ℝ :=
  sSup { r : ℝ | ∃ W : Finset (Fin n), 2 ≤ W.card ∧
    r = ((H.edges.filter (fun e => e ⊆ W)).card : ℝ) / ((W.card : ℝ) - 1) }

/-- A hypergraph edge set `G` on `Fin n` contains a spanning copy of `H` if there exists a
bijection `σ : Equiv.Perm (Fin n)` mapping every edge of `H` to an edge in `G`. -/
def HasSpanningCopy {k n : ℕ} (H : UniformHypergraph k (Fin n))
    (G : Set (Finset (Fin n))) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ e ∈ H.edges, e.image σ ∈ G

/-- The set of all `k`-element subsets of `Fin n` (the edges of the complete `k`-uniform
hypergraph on `Fin n`). -/
def completeEdges (k n : ℕ) : Set (Finset (Fin n)) :=
  { e : Finset (Fin n) | e.card = k }

/-- The binomial random `k`-uniform hypergraph `G^(k)(n, p)` on `Fin n`: the probability measure
on `Set (Finset (Fin n))` under which each `k`-element subset of `Fin n` is included independently
with probability `p`, and non-`k`-element subsets are almost surely absent. -/
noncomputable def binomialRandomHypergraph (k n : ℕ) (p : unitInterval) :
    MeasureTheory.Measure (Set (Finset (Fin n))) :=
  ProbabilityTheory.setBernoulli (completeEdges k n) p

/-- A hypergraph edge set `G` on `Fin n` is universal for the family of `n`-vertex `k`-uniform
hypergraphs with maximum degree at most `Delta` and `1`-density at most `lam`. -/
def IsUniversal (k n Delta : ℕ) (lam : ℝ) (G : Set (Finset (Fin n))) : Prop :=
  ∀ H : UniformHypergraph k (Fin n),
    maxDegree H ≤ Delta → oneDensity H ≤ lam → HasSpanningCopy H G

end HypergraphSpanning1DensityUniversality
