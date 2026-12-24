# Simultaneous Rainbow and Uncoloured Spanning 1-Density Universality in Random k-Uniform Hypergraphs

[![Palomar Verified (PALOMAR-2026-12-19-000298)](https://img.shields.io/badge/Palomar-Verified-2ea44f)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000298&version=1) [![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/hypergraph-spanning-1density-universality/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/hypergraph-spanning-1density-universality/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Palomar Registry (Lean-verified):** [PALOMAR-2026-12-19-000298](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000298&version=1)  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25365181](https://doi.org/10.5281/zenodo.25365181)  
**Source Problem:** [arXiv:1504.02243](https://arxiv.org/abs/1504.02243)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md) · [Palomar Registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000298&version=1)

## Quick Idea (Overview)

[![Research Overview (page 1)](OVERVIEW-1.png)](OVERVIEW.pdf)
[![Research Overview (page 2)](OVERVIEW-2.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/hypergraph-spanning-1density-universality/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/hypergraph-spanning-1density-universality/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25365181)

This Lean 4 formalization mechanically verifies uncoloured spanning 1-density universality (HypergraphSpanning1DensityUniversality.main_target, Corollary 1.2 of the accompanying research note) for fixed integers k >= 3 and Delta >= 2, real lambda >= 1, and epsilon > 0: if p(n) >= n^(-1/lambda + epsilon) for all sufficiently large n, then asymptotically almost surely the binomial random k-uniform hypergraph G^(k)(n, p(n)) contains a spanning copy of every n-vertex k-graph H with maximum degree Delta(H) <= Delta and 1-density m_1(H) <= lambda. The Lean development also verifies the underlying delta-free polylogarithmic cover-probability inequality (Theorem 1.6), uncoloured layered-gadget pre-embedding (Proposition 3.1), and the Lu-Szekely Local Lemma cover-weight bound on random bijections (Proposition 4.2) using only standard axioms. The accompanying research note (RESEARCH_NOTE.pdf) further proves on paper (not formalized in Lean) a simultaneous rainbow spanning universality theorem across independent uniform edge labels U_e in [0, 1] inducing uniform Q-colourings chi_Q(e) = ceil(Q U_e) for all Q >= 32 Delta 11^(2k) max(1, e(H)), extends both rainbow and uncoloured universality to wider parameter regimes (Delta = 1 and sub-1 density 0 < lambda < 1 under p(n) >= min(1, n^(-1/lambda + epsilon))), and deduces matching optimal thresholds up to n^(o(1)) for bounded-degree, d-degenerate, k-partite, linear, high-Berge-girth (upper bound requiring Delta >= 2 and a girth threshold g_0(epsilon) growing as epsilon -> 0), and incidence-planar k-graphs (lower bound requiring Delta >= 6, and for k-uniform 2-spheres requiring Delta >= 7 and admissible orders (k - 2)/gcd(k - 2, 2) | (n - 2)). In particular, for bounded-degree k-graphs (Delta(H) <= Delta), the accompanying research note determines the spanning and rainbow spanning universality threshold n^(-1/lambda_max(k, Delta) + o(1)), matched by an F*-factor lower bound (probability tending to 0 whenever p = o(n^(-1/lambda_max(k, Delta))), where the factor component is a finite 1-balanced k-graph with maximum degree at most Delta attaining m_1 = lambda_max(k, Delta) > Delta/k); this improves the 1/Delta exponent of Parczyk and Person to 1/lambda_max(k, Delta) >= (k - 1)/Delta, with 1/lambda_max(k, Delta) converging to k/Delta in relative terms as Delta grows with k fixed.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.36.0` (`leanprover/lean4:v4.36.0`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Size.** 19 Lean modules (20,422 lines total), including the 105-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (105 lines, SHA-256 `73a32a864ddcbbae…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `HypergraphSpanning1DensityUniversality.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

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

**Scope:** Formally proves HypergraphSpanning1DensityUniversality.main_target (Corollary 1.2 of the Research Note for fixed k >= 3, Delta >= 2, lam >= 1, and eps > 0): if p(n) >= n^(-1/lam + eps) for all sufficiently large n, then asymptotically almost surely G^(k)(n, p(n)) contains a spanning copy of every n-vertex k-uniform hypergraph H with maxDegree H <= Delta and oneDensity H <= lam. Also formally proves the full delta-free polylogarithmic cover-probability inequality (Theorem 1.6, HypergraphSpanning1DensityUniversality.polylog_cover_probability_ineq in MainCover.lean) and the complete uncoloured pre-embedding (Proposition 3.1) and Lu-Szekely LLL cover-bound (Proposition 4.2) engines. Verified independently using only standard Lean axioms (propext, Quot.sound, Classical.choice).

**Mechanization boundary:** Completely mechanized in Lean using only standard axioms (propext, Quot.sound, Classical.choice): Corollary 1.2 for k >= 3, Delta >= 2, lam >= 1, eps > 0 (Solution.lean, Universality.lean), Theorem 1.6 (HypergraphBase.lean, HardCore.lean, SmallEdge.lean, ParkPham.lean, Thinning.lean, CliffSwitching.lean, OuterTree.lean, BackwardInd.lean, MainCover.lean), and the uncoloured pre-embedding and cover-bound engines (PreEmbedDefs.lean, GadgetGeometry.lean, LayerExtension.lean, PreEmbedAssembly.lean, InjectionLLL.lean, CoverBound.lean). Prose-only in RESEARCH_NOTE.tex: the simultaneous rainbow coupling across Q >= 32 Delta 11^(2k) max(1, e(H)) (Theorem 1.1), the sub-1 density and Delta = 1 regimes, and the extremal/structured threshold theorems and matching lower bounds (Theorems 1.3, 1.4, and 1.5).

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Palomar Registry | VERIFIED — independently re-checked and registered as [`PALOMAR-2026-12-19-000298`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000298&version=1). |
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=19 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `73a32a864ddcbbae…`, `Defs.lean` `42a4323df7563465…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).

```bash
git clone https://github.com/linh-math-proofs/hypergraph-spanning-1density-universality
cd hypergraph-spanning-1density-universality
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms HypergraphSpanning1DensityUniversality.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`BackwardInd.lean`](BackwardInd.lean), [`CliffSwitching.lean`](CliffSwitching.lean), [`CoverBound.lean`](CoverBound.lean), [`GadgetGeometry.lean`](GadgetGeometry.lean), [`HardCore.lean`](HardCore.lean), [`HypergraphBase.lean`](HypergraphBase.lean), +10 more | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.36.0` kernel;
- Mathlib (`fc4f59e577fe`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_hypergraph_spanning_1density_universality,
  author       = {Linh V. H. Le},
  title        = {Simultaneous Rainbow and Uncoloured Spanning 1-Density Universality in Random k-Uniform Hypergraphs},
  year         = {2026},
  doi          = {10.5281/zenodo.25365181},
  url          = {https://doi.org/10.5281/zenodo.25365181}
}
```
