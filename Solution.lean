module

public import Defs
public import GadgetGeometry
public import LayerExtension
public import PreEmbedAssembly
public import InjectionLLL
public import CoverBound
public import Universality

/-!
# Solution: Spanning `1`-Density Universality in Random `k`-Uniform Hypergraphs

Top-level assembly proving `HypergraphSpanning1DensityUniversality.main_target` (Corollary 1.2'):
for fixed `k ≥ 3`, `Delta ≥ 2`, `lam ≥ 1`, and `eps > 0`, if `p(n) ≥ n^(-1/lam + eps)` for all
sufficiently large `n`, then asymptotically almost surely `G^(k)(n, p(n))` contains a spanning
copy of every `n`-vertex `k`-uniform hypergraph `H` with `Δ(H) ≤ Delta` and `m₁(H) ≤ lam`.

Architecture (100% self-contained, standard axioms only):
- Section 2 (`HypergraphBase`, `HardCore`, `SmallEdge`, `ParkPham`, `Thinning`,
  `CliffSwitching`, `OuterTree`, `BackwardInd`, `MainCover`): Theorem 1.1 (`δ`-free
  polylogarithmic hypergraph cover-probability inequality).
- Section 3 (`PreEmbedDefs`, `GadgetGeometry`, `LayerExtension`, `PreEmbedAssembly`):
  2-section geometry, hard-extension closure, well-separated `t`-gadgets, layer extension,
  and pre-embedding goodness (Lemma A).
- Section 4 (`InjectionLLL`, `CoverBound`): swap-bijection injection LLL, rooted connected
  counting, and deterministic cover-weight lower bound (Lemma B).
- Section 5 (`Universality`): two-round coupling, second-round exposure, and union bound.
-/

@[expose] public section

namespace HypergraphSpanning1DensityUniversality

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
      Filter.atTop (nhds 1) :=
  main_target_of_preEmbed_and_cover
    (fun hk' hΔ' hε0 hε1 hn hp0 hp1 =>
      layerExt_prob_bound hk' hΔ' hε0 hε1 hn hp0 hp1)
    (fun hk' hΔ' hε0 hε1 hn hp0 hp1 G₁ hExt H hH =>
      lemmaA_of_layerExt hk' hΔ' hε0 hε1 hn hp0 hp1 G₁ hExt H hH
        (exists_well_separated_gadgets hk' hΔ' hε0 hε1 hn hp0 hp1 H hH))
    (fun hk' hΔ' hε0 hε1 hn hp0 hp1 H hH G₁ hG₁_sub hGood hnot =>
      lemmaB_cover_weight_lower_bound injection_lll_avoid connected_rooted_count
        (fun hn' hν => falling_factorial_inv_le hn' hν)
        hk' hΔ' hε0 hε1 hn hp0 hp1 H hH G₁ hG₁_sub hGood hnot)
    k Delta hk hDelta lam eps hlam heps p hp

end HypergraphSpanning1DensityUniversality
