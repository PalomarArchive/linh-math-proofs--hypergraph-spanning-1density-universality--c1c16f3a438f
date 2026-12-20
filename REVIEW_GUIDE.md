# Review guide: Simultaneous Rainbow and Uncoloured Spanning 1-Density Universality in Random k-Uniform Hypergraphs

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-19-000298](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000298&version=1)
- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25365181](https://doi.org/10.5281/zenodo.25365181)
- **Source problem:** [arXiv:1504.02243](https://arxiv.org/abs/1504.02243)
- **Pinned toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577fe`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 105 | `73a32a864ddcbbaeed41e7f5b346b1f772b7cb88b04eb9490ac67293c3c80262` |
| [`Defs.lean`](Defs.lean) | 74 | `42a4323df7563465012e5d8cf6ef2b365e194bf4a4439bbd10b7e7f5cc414b18` |
| [`comparator.json`](comparator.json) | 12 | `e0728ca8a21c8816101e438427b2f855adb7c10c64a055a58f9446e3fc6344dd` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `HypergraphSpanning1DensityUniversality.main_target`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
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
```

## 2. Dictionary to the paper and mechanization boundary

| Lean | Paper |
|---|---|
| `HypergraphSpanning1DensityUniversality.UniformHypergraph` | Finite simple k-uniform hypergraph H = (V(H), E(H)) with every hyperedge of cardinality k |
| `HypergraphSpanning1DensityUniversality.vertexDegree` | Vertex degree d_H(v) = |{e in E(H) : v in e}| |
| `HypergraphSpanning1DensityUniversality.maxDegree` | Maximum vertex degree Delta(H) = max_{v in V(H)} d_H(v) |
| `HypergraphSpanning1DensityUniversality.oneDensity` | 1-density m_1(H) = max_{F <= H, v(F) >= 2} e(F)/(v(F) - 1) |
| `HypergraphSpanning1DensityUniversality.HasSpanningCopy` | Spanning containment H <= G via a vertex bijection phi : V(H) -> [n] |
| `HypergraphSpanning1DensityUniversality.completeEdges` | Edge set of the complete k-uniform hypergraph K_n^(k) on [n] |
| `HypergraphSpanning1DensityUniversality.binomialRandomHypergraph` | Binomial random k-uniform hypergraph G^(k)(n, p) on [n] |
| `HypergraphSpanning1DensityUniversality.IsUniversal` | Spanning universality of G for the family U_n^(k)(Delta, lambda) |
| `HypergraphSpanning1DensityUniversality.polylog_cover_probability_ineq` | Theorem 1.6 (log form): delta-free polylogarithmic cover-probability inequality M_p(F) >= (2(-ln(1-p))/(3q)) tau_q(F) |
| `HypergraphSpanning1DensityUniversality.polylog_cover_probability_ineq_exp` | Theorem 1.6 (exponential form): P(V_p in I(F)) <= exp(-(2p/(3q)) tau_q(F)) |
| `HypergraphSpanning1DensityUniversality.exists_hard_ext_closure` | Lemma 3.2: hard-extension closure of a 2-section connected subset |
| `HypergraphSpanning1DensityUniversality.exists_well_separated_gadgets` | Lemma 3.3: existence of ceil(delta n) well-separated copies of a common t-gadget type |
| `HypergraphSpanning1DensityUniversality.layerExt_prob_bound` | Lemma 3.6 (uncoloured): high-probability pair-avoiding admissible layer extension in G_1 |
| `HypergraphSpanning1DensityUniversality.lemmaA_of_layerExt` | Proposition 3.1 (uncoloured): deterministic layered-gadget pre-embedding goodness from layer extension |
| `HypergraphSpanning1DensityUniversality.injection_lll_avoid` | Lemma 4.1 (bijection case |U| = |V|): Lu-Szekely Local Lemma on random bijections (4^(-sum x_j) form for x_i < 1/2) |
| `HypergraphSpanning1DensityUniversality.lemmaB_cover_weight_lower_bound` | Proposition 4.2 (uncoloured): deterministic rooted k-graph cover-weight lower bound tau_q(F_H(G_1)) >= (2/k) delta n |
| `HypergraphSpanning1DensityUniversality.main_target` | Corollary 1.2 (for k >= 3, Delta >= 2, lambda >= 1): uncoloured spanning 1-density universality in G^(k)(n, p(n)) |

- **Formalized scope:** Formally proves HypergraphSpanning1DensityUniversality.main_target (Corollary 1.2 of the Research Note for fixed k >= 3, Delta >= 2, lam >= 1, and eps > 0): if p(n) >= n^(-1/lam + eps) for all sufficiently large n, then asymptotically almost surely G^(k)(n, p(n)) contains a spanning copy of every n-vertex k-uniform hypergraph H with maxDegree H <= Delta and oneDensity H <= lam. Also formally proves the full delta-free polylogarithmic cover-probability inequality (Theorem 1.6, HypergraphSpanning1DensityUniversality.polylog_cover_probability_ineq in MainCover.lean) and the complete uncoloured pre-embedding (Proposition 3.1) and Lu-Szekely LLL cover-bound (Proposition 4.2) engines. Verified independently using only standard Lean axioms (propext, Quot.sound, Classical.choice).
- **Mechanization boundary:** Completely mechanized in Lean using only standard axioms (propext, Quot.sound, Classical.choice): Corollary 1.2 for k >= 3, Delta >= 2, lam >= 1, eps > 0 (Solution.lean, Universality.lean), Theorem 1.6 (HypergraphBase.lean, HardCore.lean, SmallEdge.lean, ParkPham.lean, Thinning.lean, CliffSwitching.lean, OuterTree.lean, BackwardInd.lean, MainCover.lean), and the uncoloured pre-embedding and cover-bound engines (PreEmbedDefs.lean, GadgetGeometry.lean, LayerExtension.lean, PreEmbedAssembly.lean, InjectionLLL.lean, CoverBound.lean). Prose-only in RESEARCH_NOTE.tex: the simultaneous rainbow coupling across Q >= 32 Delta 11^(2k) max(1, e(H)) (Theorem 1.1), the sub-1 density and Delta = 1 regimes, and the extremal/structured threshold theorems and matching lower bounds (Theorems 1.3, 1.4, and 1.5).
- **Statement divergences from source paper:** The archived Lean formalization verifies the core uncoloured spanning 1-density universality theorem (Corollary 1.2 for k >= 3, Delta >= 2, lam >= 1) together with Theorem 1.6 and the uncoloured versions of Propositions 3.1 and 4.2. Five scope, proof-structure, or citation differences exist relative to RESEARCH_NOTE.tex and the motivating background literature: (1) the simultaneous rainbow extension across Q >= 32 Delta 11^(2k) max(1, e(H)) (Theorem 1.1), the sub-1 density extension 0 < lam < 1 and Delta = 1, and the extremal/structured threshold deductions with matching lower bounds (Theorems 1.3, 1.4, and 1.5) are proved on paper and are not formalized in Lean; (2) Challenge.lean / Solution.lean main_target takes p(n) >= n^(-1/lam + eps) directly (agreeing with Corollary 1.2's min(1, n^(-1/lam + eps)) for 0 < eps <= 1/lam and vacuous for eps > 1/lam since p(n) lies in unitInterval); (3) CliffSwitching.lean formalizes split two-family switching (fTopRout / routable_switching_bound and cCliffTop / cliff_switching_bound on indepSets) rather than the merged unified cliff family of Lemma 2.5 in RESEARCH_NOTE.tex; (4) InjectionLLL.lean (InjectionLLLAvoidSpec / injection_lll_avoid) assumes |U| = |V| and proves the bijection case (U equiv V, in the 4^(-sum x_j) form for x_i < 1/2) rather than general injections 1 <= |U| <= |V|; and (5) the frozen header comments in Challenge.lean (line 15) and Defs.lean (line 18) erroneously print 'Conjecture 6.1' of arXiv:2612.11595 (left unmodified to preserve the verified specification file digests), whereas the intended motivating k = 2 statement is Conjecture 5.1 of Campos, Morris, Morris, and Riordan, arXiv:2612.11595v2 (identical numbering in arXiv:2612.11595v1), which conjectures that for fixed Delta >= 2, lambda >= 1, and epsilon > 0, if p >= n^(-1/lambda + epsilon) then asymptotically almost surely G(n, p) contains a spanning copy of every n-vertex graph H with Delta(H) <= Delta and m_1(H) <= lambda.

## 3. Proof architecture and module map

Defs.lean mirrors Challenge.lean's standalone definitions of k-uniform hypergraphs, vertex degree, 1-density, spanning containment, G^(k)(n, p), and spanning universality. HypergraphBase.lean through MainCover.lean prove Theorem 1.6 from first principles via hard-core detailed balance, the small-edge u-MVT inequality, uniform-sprinkle small-probability covers, gamma-thinning KL drift, routable and non-minimal cliff switching, a two-rule outer decision tree, and multi-sub-step backward induction. PreEmbedDefs.lean, GadgetGeometry.lean, LayerExtension.lean, and PreEmbedAssembly.lean formalize 2-section geometry, hard-extension closure, well-separated t-gadgets, pair-avoiding admissible layer extension, and pre-embedding goodness (uncoloured Proposition 3.1). InjectionLLL.lean and CoverBound.lean establish swap-bijection negative dependency on random bijections (|U| = |V|), connected rooted sub-hypergraph counting, and the deterministic cover-weight lower bound (uncoloured Proposition 4.2). Universality.lean and Solution.lean combine two-round coupling G_1 U G_2 with Theorem 1.6 and a union bound over bounded-degree k-graphs to prove main_target.

Total Lean source: **19 modules** (**20,422 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`BackwardInd.lean`](BackwardInd.lean) | 2052 | BackwardInd: Multi-Sub-Step Backward Induction (Proposition 4.1) — `backward_induction_at_zero` (L1806) |
| [`Challenge.lean`](Challenge.lean) | 105 | Spanning 1-Density and Bounded-Degree Universality in Random k-Uniform Hypergraphs — `UniformHypergraph` (L42), `vertexDegree` (L50), `maxDegree` (L54), `oneDensity` (L61), `HasSpanningCopy` (L67), `completeEdges` (L73), +3 more |
| [`CliffSwitching.lean`](CliffSwitching.lean) | 936 | CliffSwitching: Non-Minimal Cliff Switching and Uniform Large-Subset $c$-Badness — `gRemStar` (L29), `kAStar` (L34), `fTop` (L39), `fTopRout` (L44), `cCliffTop` (L52), `fSurvStar` (L64), +3 more |
| [`CoverBound.lean`](CoverBound.lean) | 2167 | CoverBound: Deterministic Rooted `k`-Graph Cover-Weight Lower Bound (Section 4.2, Lemma B) — `lemmaB_cover_weight_lower_bound` (L1422) |
| [`Defs.lean`](Defs.lean) | 74 | Shared Definitions for Spanning 1-Density Universality in Random k-Uniform Hypergraphs — `UniformHypergraph` (L27), `vertexDegree` (L35), `maxDegree` (L39), `oneDensity` (L46), `HasSpanningCopy` (L52), `completeEdges` (L58), +2 more |
| [`GadgetGeometry.lean`](GadgetGeometry.lean) | 1295 | GadgetGeometry: Hard-Extension Closure and Well-Separated `t`-Gadgets (Section 3.2) — `exists_hard_ext_closure` (L248), `exists_well_separated_gadgets` (L815) |
| [`HardCore.lean`](HardCore.lean) | 919 | HardCore: Hard-Core Calculus, Russo Identity, KL Upper Bound, and Bernoulli Helpers — `blockProb_eq_one_sub_marg_div` (L41), `hcMarg_singleton_le` (L122), `expectedBlocked_eq_card_sub_expected_card_div` (L133), `hasDerivAt_negLogIndep` (L200), `hasDerivAt_negLogIndep_u` (L239), `negLogIndep_le_neg_log_one_sub_mul_expectedBlocked` (L332), +7 more |
| [`HypergraphBase.lean`](HypergraphBase.lean) | 660 | HypergraphBase: Shared Hypergraph, Hard-Core, Cover-Weight, and Thinning Definitions — `IsHypergraphOn` (L41), `IsAntichainOn` (L45), `minFamily` (L49), `indepSets` (L53), `activeVerts` (L57), `activity` (L61), +76 more |
| [`InjectionLLL.lean`](InjectionLLL.lean) | 965 | InjectionLLL: Swap-Bijection Injection LLL and Rooted Connected Counting (Section 4) — `falling_factorial_inv_le` (L93), `injection_lll_avoid` (L469), `connected_rooted_count` (L867) |
| [`LayerExtension.lean`](LayerExtension.lean) | 1979 | LayerExtension: Pair-Avoiding Admissible Layer Extension (Section 3.3, Lemma 3.7) — `layerExt_prob_bound` (L1603) |
| [`MainCover.lean`](MainCover.lean) | 584 | MainCover: $\delta$-Free Polylogarithmic and Linear-$r$ Hypergraph Cover-Probability Inequality — `polylog_cover_probability_ineq` (L367), `polylog_cover_probability_ineq_exp` (L560) |
| [`OuterTree.lean`](OuterTree.lean) | 1279 | OuterTree: Simplified 2-Rule Outer-Tree Drift ($K_0 = 1$) and 4-Line Survival Contraction — `OuterTreeResult` (L31), `exists_outer_tree` (L1012), `outerTree_survival_contraction` (L1096), `outerTree_perEdge_survival_decay` (L1152) |
| [`ParkPham.lean`](ParkPham.lean) | 1456 | ParkPham: Elementary Uniform-Sprinkle Small-Probability Park–Pham Bound — `parkPham_smallProb_bound` (L1190) |
| [`PreEmbedAssembly.lean`](PreEmbedAssembly.lean) | 1765 | PreEmbedAssembly: Layered Gadget Pre-Embedding (Section 3.3, Lemma A) — `lemmaA_of_layerExt` (L1633) |
| [`PreEmbedDefs.lean`](PreEmbedDefs.lean) | 1057 | PreEmbedDefs: Shared Hypergraph Geometry, Parameters, and Interfaces (Sections 3–5) — `completeEdgesFinset` (L47), `mem_completeEdgesFinset` (L50), `coe_completeEdgesFinset` (L54), `card_completeEdgesFinset` (L59), `edgeVerts` (L64), `mem_edgeVerts` (L67), +97 more |
| [`SmallEdge.lean`](SmallEdge.lean) | 652 | SmallEdge: Small-Edge Single-Density and $u$-MVT Inequality — `smallEdge_pointwise_bound` (L394), `smallEdge_uMVT_bound` (L437), `smallEdge_spec1` (L536), `smallEdge_spec2` (L572), `smallEdge_exp_bound` (L617) |
| [`Solution.lean`](Solution.lean) | 61 | Solution: Spanning `1`-Density Universality in Random `k`-Uniform Hypergraphs — `main_target` (L39) |
| [`Thinning.lean`](Thinning.lean) | 1454 | Thinning: $\gamma$-Thinning Coupling and Universal Thinning-KL Drift — `thinNextDensity_pos` (L27), `thinNextDensity_lt_one` (L32), `thinNextDensity_ge_mul` (L38), `thinRemVerts_subset` (L47), `thinRemHyp_isAntichainOn` (L52), `thinLaw_nonneg` (L102), +6 more |
| [`Universality.lean`](Universality.lean) | 962 | Universality: Spanning `1`-Density Universality in Random `k`-Uniform Hypergraphs (Section 5) — `main_target_of_preEmbed_and_cover` (L774) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=19 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **Palomar Registry:** Independently verified and registered as [`PALOMAR-2026-12-19-000298`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000298&version=1).
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`fc4f59e577`), `plausible` (`054b228ce0`), `LeanSearchClient` (`4fb58e749e`), `importGraph` (`8370c640af`), `proofwidgets` (`2f0f3520da`), `aesop` (`66ff77cf0c`), `Qq` (`ff055a2fcc`), `batteries` (`b4b25a3886`), `Cli` (`50810f72af`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.36.0` kernel.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms HypergraphSpanning1DensityUniversality.main_target'
```
