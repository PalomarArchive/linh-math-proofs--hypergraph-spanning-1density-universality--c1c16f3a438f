module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Probability.Distributions.SetBernoulli

/-!
# Spanning 1-Density and Bounded-Degree Universality in Random k-Uniform Hypergraphs

This file formalizes the spanning `1`-density universality theorem for binomial random `k`-uniform
hypergraphs `G^(k)(n, p)`, extending the bounded-degree hypergraph universality problem of
Parczyk and Person (*Spanning structures and universality in sparse hypergraphs*, Random Structures
& Algorithms, 2016, `arXiv:1504.02243`, Theorem 1.2 and Section 6) and the `1`-density universality
conjecture of Campos, Morris, Morris, and Riordan (`arXiv:2612.11595`, Conjecture 6.1) to `k ≥ 3`.

## Notation Dictionary

- `UniformHypergraph k V`: a finite simple `k`-uniform hypergraph on vertex type `V`, consisting of
  a finite set of `k`-element subsets of `V` (no repeated edges, no multi-vertices).
- `vertexDegree H v`: the vertex degree `deg_H(v) = |{e ∈ E(H) : v ∈ e}|`.
- `maxDegree H`: the maximum vertex degree `Δ(H) = max_{v ∈ Fin n} deg_H(v)` (`0` if `n = 0`).
- `oneDensity H`: the `1`-density `m₁(H) = max { e(F) / (v(F) - 1) : F ⊆ H, v(F) ≥ 2 }`.
  Since every subhypergraph `F ⊆ H` on vertex set `W` has at most as many edges as the induced
  subhypergraph `H[W]`, this maximum equals `max { |{e ∈ E(H) : e ⊆ W}| / (|W| - 1) : |W| ≥ 2 }`.
- `HasSpanningCopy H G`: there is a vertex bijection `σ : Equiv.Perm (Fin n)` sending every edge
  of `H` into `G` (a non-induced spanning subhypergraph copy of `H` in `G`).
- `completeEdges k n`: the set of all `k`-element subsets of `Fin n`, i.e., `E(K_n^(k))`.
- `binomialRandomHypergraph k n p`: the binomial random `k`-uniform hypergraph `G^(k)(n, p)` on
  `Fin n`, defined via Mathlib's `ProbabilityTheory.setBernoulli` as the `p`-Bernoulli random
  subset of `completeEdges k n` (each `k`-subset included independently with probability `p`).
- `IsUniversal k n Delta lam G`: `G` contains a spanning copy of every `k`-uniform hypergraph `H`
  on `Fin n` with `maxDegree H ≤ Delta` and `oneDensity H ≤ lam`.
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

/-- Main target theorem: For fixed integers `k ≥ 3` and `Delta ≥ 2`, real `lam ≥ 1`, and `eps > 0`,
if `p(n) ≥ n^(-1/lam + eps)` for all sufficiently large `n`, then asymptotically almost surely the
binomial random `k`-uniform hypergraph `G^(k)(n, p(n))` contains a spanning copy of every
`n`-vertex `k`-uniform hypergraph `H` with `Δ(H) ≤ Delta` and `m₁(H) ≤ lam`. -/
theorem main_target
    (k Delta : ℕ) (hk : 3 ≤ k) (hDelta : 2 ≤ Delta)
    (lam eps : ℝ) (hlam : 1 ≤ lam) (heps : 0 < eps)
    (p : ℕ → unitInterval)
    (hp : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (-(1 / lam) + eps) ≤ (p n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ =>
        (binomialRandomHypergraph k n (p n)).real
          { G : Set (Finset (Fin n)) | IsUniversal k n Delta lam G })
      Filter.atTop (nhds 1) := by
  sorry

end HypergraphSpanning1DensityUniversality
