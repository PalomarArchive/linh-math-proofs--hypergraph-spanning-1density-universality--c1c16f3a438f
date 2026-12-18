module

public import HardCore
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# SmallEdge: Small-Edge Single-Density and $u$-MVT Inequality

Formalizes Lemma 2.2 (small-edge single-density and $u$-MVT inequality):
- `smallEdge_pointwise_bound`: the exact $\Omega_1 \leftrightarrow \Omega_2$ bijection yielding
  $\tau_q(\mathcal{G}) \le e^{(r_0 - 1) q / \lambda_t} q B_t(\mathcal{G})$.
- `smallEdge_uMVT_bound`: 1D Lagrange Mean Value Theorem in $u = -\ln(1 - \rho)$.
- `smallEdge_spec1`: specialization $K_{\mathrm{sr}} = 3600, \theta = 1/60$ ($A \le 3600/3481$).
- `smallEdge_spec2`: specialization $K_{\mathrm{sr}} = 30, \theta = 1/5$ ($A \le 3/2$).
-/

@[expose] public section

namespace HypergraphSpanning1DensityUniversality

open scoped BigOperators

section SmallEdgeBounds

variable {α : Type*} [DecidableEq α]

/-! ## Private Helpers for the $\Omega_1 \leftrightarrow \Omega_2$ Bijection and Algebra -/

/-- The common intersection $T_{\mathcal{G}}(Z) = \{v \in V : \forall E \in \mathcal{G},\, E \subseteq Z \to v \in E\}$
of all hyperedges of `𝒢` contained in `Z`. -/
private def commonInter (V : Finset α) (𝒢 : Finset (Finset α)) (Z : Finset α) : Finset α :=
  V.filter fun v => ∀ E ∈ 𝒢, E ⊆ Z → v ∈ E

/-- Minimal residual hypergraph $\mathcal{K}(Y) = \operatorname{Min}\{E \setminus Y : E \in \mathcal{G}\}$. -/
private def residualMin (𝒢 : Finset (Finset α)) (Y : Finset α) : Finset (Finset α) :=
  minFamily (𝒢.image (· \ Y))

private lemma residualMin_isCover {V : Finset α} {𝒢 : Finset (Finset α)} {Y : Finset α}
    (hY : Y ∈ indepSets V 𝒢) : IsCover (residualMin 𝒢 Y) 𝒢 := by
  intro E hE
  have hmem : E \ Y ∈ 𝒢.image (· \ Y) := Finset.mem_image_of_mem _ hE
  rcases exists_mem_minFamily_subset hmem with ⟨B, hB, hBE⟩
  rcases Finset.mem_image.1 (minFamily_subset _ hB) with ⟨E', hE', rfl⟩
  have hne : (E' \ Y).Nonempty := Finset.sdiff_nonempty.2 ((mem_indepSets.1 hY).2 E' hE')
  exact ⟨E' \ Y, hB, hne, hBE.trans Finset.sdiff_subset⟩

private lemma commonInter_card_le {V : Finset α} {𝒢 : Finset (Finset α)} {r₀ : ℕ}
    (hbound : ∀ E ∈ 𝒢, E.card ≤ r₀) {Z : Finset α}
    (hZ : Z ∈ V.powerset \ indepSets V 𝒢) :
    (commonInter V 𝒢 Z).card ≤ r₀ := by
  rcases Finset.mem_sdiff.1 hZ with ⟨hZpow, hZni⟩
  have hZV : Z ⊆ V := Finset.mem_powerset.1 hZpow
  rw [mem_indepSets] at hZni
  push Not at hZni
  rcases hZni hZV with ⟨E₀, hE₀, hE₀Z⟩
  have hsub : commonInter V 𝒢 Z ⊆ E₀ := by
    intro v hv
    exact (Finset.mem_filter.1 hv).2 E₀ hE₀ hE₀Z
  exact (Finset.card_le_card hsub).trans (hbound E₀ hE₀)

private lemma card_pos_of_mem_sdiff_indepSets {V : Finset α} {𝒢 : Finset (Finset α)}
    (h𝒢 : IsHypergraphOn V 𝒢) {Z : Finset α} (hZ : Z ∈ V.powerset \ indepSets V 𝒢) :
    1 ≤ Z.card := by
  rcases Finset.mem_sdiff.1 hZ with ⟨hZpow, hZni⟩
  have hZV : Z ⊆ V := Finset.mem_powerset.1 hZpow
  rw [mem_indepSets] at hZni
  push Not at hZni
  rcases hZni hZV with ⟨E₀, hE₀, hE₀Z⟩
  exact Finset.card_pos.2 ((h𝒢 E₀ hE₀).1.mono hE₀Z)

private lemma mem_blockedSet_iff_singleton_mem_residualMin
    {V : Finset α} {𝒢 : Finset (Finset α)} (h𝒢 : IsHypergraphOn V 𝒢)
    {Y : Finset α} (hY : Y ∈ indepSets V 𝒢) {u : α} :
    u ∈ blockedSet V 𝒢 Y ↔ {u} ∈ residualMin 𝒢 Y := by
  have hYV : Y ⊆ V := (mem_indepSets.1 hY).1
  have hYind : ∀ E ∈ 𝒢, ¬ E ⊆ Y := (mem_indepSets.1 hY).2
  constructor
  · intro hu
    rcases Finset.mem_filter.1 hu with ⟨huVY, hni⟩
    rcases Finset.mem_sdiff.1 huVY with ⟨huV, huY⟩
    rw [mem_indepSets] at hni
    push Not at hni
    rcases hni (Finset.insert_subset huV hYV) with ⟨E, hE, hEins⟩
    have hEne : (E \ Y).Nonempty := Finset.sdiff_nonempty.2 (hYind E hE)
    have hEsub : E \ Y ⊆ {u} := by
      intro x hx
      rcases Finset.mem_sdiff.1 hx with ⟨hxE, hxY⟩
      rcases Finset.mem_insert.1 (hEins hxE) with rfl | hxY'
      · exact Finset.mem_singleton_self x
      · exact absurd hxY' hxY
    have hEeq : E \ Y = {u} := by
      rcases hEne with ⟨x, hx⟩
      have hxu : x = u := Finset.mem_singleton.1 (hEsub hx)
      subst hxu
      exact Finset.Subset.antisymm hEsub (Finset.singleton_subset_iff.2 hx)
    refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨E, hE, hEeq⟩, ?_⟩
    intro B' hB' hB'sub
    rcases Finset.mem_image.1 hB' with ⟨E', hE', rfl⟩
    rcases Finset.sdiff_nonempty.2 (hYind E' hE') with ⟨x, hx⟩
    have hxu : x = u := Finset.mem_singleton.1 (hB'sub hx)
    subst hxu
    exact Finset.Subset.antisymm hB'sub (Finset.singleton_subset_iff.2 hx)
  · intro hu
    rcases Finset.mem_image.1 (minFamily_subset _ hu) with ⟨E, hE, hEeq⟩
    have huE : u ∈ E \ Y := by rw [hEeq]; exact Finset.mem_singleton_self u
    rcases Finset.mem_sdiff.1 huE with ⟨huE', huY⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨(h𝒢 E hE).2 huE', huY⟩, ?_⟩
    intro hins
    apply (mem_indepSets.1 hins).2 E hE
    intro x hx
    by_cases hxY : x ∈ Y
    · exact Finset.mem_insert_of_mem hxY
    · have : x ∈ E \ Y := Finset.mem_sdiff.2 ⟨hx, hxY⟩
      rw [hEeq, Finset.mem_singleton] at this
      rw [this]
      exact Finset.mem_insert_self u Y

private lemma sum_powerset_pow_card (S : Finset α) (x : ℝ) :
    ∑ B ∈ S.powerset, x ^ B.card = (1 + x) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have himg : ∑ B ∈ s.powerset, x ^ (insert a B).card = x * ∑ B ∈ s.powerset, x ^ B.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        have haB : a ∉ B := fun h => ha (Finset.mem_powerset.1 hB h)
        rw [Finset.card_insert_of_notMem haB, pow_succ']
      rw [himg, ih, Finset.card_insert_of_notMem ha, pow_succ]
      ring
    · intro B₁ hB₁ B₂ hB₂ heq
      have ha1 : a ∉ B₁ := fun h => ha (Finset.mem_powerset.1 hB₁ h)
      have ha2 : a ∉ B₂ := fun h => ha (Finset.mem_powerset.1 hB₂ h)
      have := congrArg (fun t => t.erase a) heq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro B hB₁ hB₂
      rcases Finset.mem_image.1 hB₂ with ⟨C, _, rfl⟩
      exact ha (Finset.mem_powerset.1 hB₁ (Finset.mem_insert_self a C))

private lemma sum_powerset_erase_empty_pow_card (S : Finset α) (x : ℝ) :
    ∑ B ∈ S.powerset.erase ∅, x ^ B.card = (1 + x) ^ S.card - 1 := by
  rw [Finset.sum_erase_eq_sub (Finset.empty_mem_powerset S), sum_powerset_pow_card]
  simp

private lemma one_add_pow_sub_one_le {x : ℝ} {τ r₀ : ℕ}
    (hx : 0 < x) (hr₀ : 1 ≤ r₀) (hτ : τ ≤ r₀) :
    (1 + x) ^ τ - 1 ≤ (τ : ℝ) * x * Real.exp (((r₀ : ℝ) - 1) * x) := by
  cases τ with
  | zero => simp
  | succ k =>
    have hgeom : (1 + x) ^ (k + 1) - 1 = x * ∑ i ∈ Finset.range (k + 1), (1 + x) ^ i := by
      have h := geom_sum_mul (1 + x) (k + 1)
      linarith
    have h1x : 1 ≤ 1 + x := by linarith
    have hsum : ∑ i ∈ Finset.range (k + 1), (1 + x) ^ i ≤
        ((k + 1 : ℕ) : ℝ) * (1 + x) ^ (r₀ - 1) := by
      calc ∑ i ∈ Finset.range (k + 1), (1 + x) ^ i
          ≤ ∑ _i ∈ Finset.range (k + 1), (1 + x) ^ (r₀ - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i ≤ r₀ - 1 := by
              have := Finset.mem_range.1 hi
              omega
            exact pow_le_pow_right₀ h1x hi'
        _ = ((k + 1 : ℕ) : ℝ) * (1 + x) ^ (r₀ - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hexp : (1 + x) ^ (r₀ - 1) ≤ Real.exp (((r₀ : ℝ) - 1) * x) := by
      have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      calc (1 + x) ^ (r₀ - 1)
          ≤ (Real.exp x) ^ (r₀ - 1) := pow_le_pow_left₀ (by linarith) h1 _
        _ = Real.exp (((r₀ - 1 : ℕ) : ℝ) * x) := (Real.exp_nat_mul x (r₀ - 1)).symm
        _ = Real.exp (((r₀ : ℝ) - 1) * x) := by rw [Nat.cast_sub hr₀, Nat.cast_one]
    calc (1 + x) ^ (k + 1) - 1
        = x * ∑ i ∈ Finset.range (k + 1), (1 + x) ^ i := hgeom
      _ ≤ x * (((k + 1 : ℕ) : ℝ) * (1 + x) ^ (r₀ - 1)) :=
          mul_le_mul_of_nonneg_left hsum hx.le
      _ ≤ x * (((k + 1 : ℕ) : ℝ) * Real.exp (((r₀ : ℝ) - 1) * x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)) hx.le
      _ = ((k + 1 : ℕ) : ℝ) * x * Real.exp (((r₀ : ℝ) - 1) * x) := by ring

private lemma hcPartition_mul_expectedBlocked_eq
    {V : Finset α} {𝒢 : Finset (Finset α)} {t : ℝ}
    (h𝒢 : IsHypergraphOn V 𝒢) (ht0 : 0 < t) (ht1 : t < 1) :
    hcPartition V 𝒢 t * expectedBlocked V 𝒢 t =
      ∑ Z ∈ V.powerset \ indepSets V 𝒢,
        ((commonInter V 𝒢 Z).card : ℝ) * (activity t) ^ (Z.card - 1) := by
  have hZne : hcPartition V 𝒢 t ≠ 0 := (hcPartition_pos h𝒢 ht0 ht1).ne'
  have hlhs : hcPartition V 𝒢 t * expectedBlocked V 𝒢 t =
      ∑ p ∈ (indepSets V 𝒢).sigma (fun Y => blockedSet V 𝒢 Y), (activity t) ^ p.1.card := by
    rw [expectedBlocked, Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun Y hY => ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, hcProb, ite_eq_left hY]
    field_simp [hZne]
  have hrhs : ∑ Z ∈ V.powerset \ indepSets V 𝒢,
        ((commonInter V 𝒢 Z).card : ℝ) * (activity t) ^ (Z.card - 1) =
      ∑ p ∈ (V.powerset \ indepSets V 𝒢).sigma (fun Z => commonInter V 𝒢 Z),
        (activity t) ^ (p.1.card - 1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun Z _ => ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨Y, u⟩ hp
    rcases Finset.mem_sigma.1 hp with ⟨hY, hu⟩
    have hu_sing : {u} ∈ residualMin 𝒢 Y :=
      (mem_blockedSet_iff_singleton_mem_residualMin h𝒢 hY).1 hu
    rcases Finset.mem_filter.1 hu with ⟨huVY, hni⟩
    rcases Finset.mem_sdiff.1 huVY with ⟨huV, huY⟩
    refine Finset.mem_sigma.2 ⟨?_, ?_⟩
    · exact Finset.mem_sdiff.2
        ⟨Finset.mem_powerset.2 (Finset.insert_subset huV (mem_indepSets.1 hY).1), hni⟩
    · refine Finset.mem_filter.2 ⟨huV, fun E hE hEsub => ?_⟩
      have hEYsub : E \ Y ⊆ {u} := by
        intro x hx
        rcases Finset.mem_sdiff.1 hx with ⟨hxE, hxY⟩
        rcases Finset.mem_insert.1 (hEsub hxE) with rfl | hxY'
        · exact Finset.mem_singleton_self x
        · exact absurd hxY' hxY
      have hEYeq : E \ Y = {u} :=
        (Finset.mem_filter.1 hu_sing).2 (E \ Y) (Finset.mem_image_of_mem _ hE) hEYsub
      have : u ∈ E \ Y := by rw [hEYeq]; exact Finset.mem_singleton_self u
      exact (Finset.mem_sdiff.1 this).1
  · rintro ⟨Y₁, u₁⟩ hp₁ ⟨Y₂, u₂⟩ hp₂ heq
    have hu1 : u₁ ∉ Y₁ := (Finset.mem_sdiff.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hp₁).2).1).2
    have hu2 : u₂ ∉ Y₂ := (Finset.mem_sdiff.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hp₂).2).1).2
    have h1 : insert u₁ Y₁ = insert u₂ Y₂ := congrArg Sigma.fst heq
    have h2 : u₁ = u₂ := congrArg Sigma.snd heq
    subst h2
    have hY : Y₁ = Y₂ := by
      have := congrArg (fun s => s.erase u₁) h1
      simpa [Finset.erase_insert hu1, Finset.erase_insert hu2] using this
    subst hY
    rfl
  · rintro ⟨Z, u⟩ hq
    rcases Finset.mem_sigma.1 hq with ⟨hZ, hu⟩
    rcases Finset.mem_sdiff.1 hZ with ⟨hZpow, hZni⟩
    have hZV : Z ⊆ V := Finset.mem_powerset.1 hZpow
    rcases Finset.mem_filter.1 hu with ⟨huV, huInter⟩
    have hZex : ∃ E₀ ∈ 𝒢, E₀ ⊆ Z := by
      rw [mem_indepSets] at hZni
      push Not at hZni
      exact hZni hZV
    rcases hZex with ⟨E₀, hE₀, hE₀Z⟩
    have huZ : u ∈ Z := hE₀Z (huInter E₀ hE₀ hE₀Z)
    have hYmem : Z.erase u ∈ indepSets V 𝒢 := by
      rw [mem_indepSets]
      refine ⟨(Finset.erase_subset u Z).trans hZV, fun E hE hEsub => ?_⟩
      have hEZ : E ⊆ Z := hEsub.trans (Finset.erase_subset u Z)
      exact (Finset.notMem_erase u Z) (hEsub (huInter E hE hEZ))
    have hublk : u ∈ blockedSet V 𝒢 (Z.erase u) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨huV, Finset.notMem_erase u Z⟩, ?_⟩
      rwa [Finset.insert_erase huZ]
    refine ⟨⟨Z.erase u, u⟩, Finset.mem_sigma.2 ⟨hYmem, hublk⟩, ?_⟩
    ext
    · simp [Finset.insert_erase huZ]
    · rfl
  · rintro ⟨Y, u⟩ hp
    have huY : u ∉ Y := (Finset.mem_sdiff.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).1).2
    simp [Finset.card_insert_of_notMem huY]

private lemma hcPartition_mul_avg_coverWeight_eq
    {V : Finset α} {𝒢 : Finset (Finset α)} {q t : ℝ}
    (h𝒢 : IsHypergraphOn V 𝒢) (ht0 : 0 < t) (ht1 : t < 1) :
    hcPartition V 𝒢 t *
        (∑ Y ∈ indepSets V 𝒢, hcProb V 𝒢 t Y * coverWeight q (residualMin 𝒢 Y)) =
      ∑ Z ∈ V.powerset \ indepSets V 𝒢,
        (activity t) ^ Z.card * ((1 + q / activity t) ^ (commonInter V 𝒢 Z).card - 1) := by
  have hZne : hcPartition V 𝒢 t ≠ 0 := (hcPartition_pos h𝒢 ht0 ht1).ne'
  have hact_ne : activity t ≠ 0 := (activity_pos ht0 ht1).ne'
  have hlhs : hcPartition V 𝒢 t *
        (∑ Y ∈ indepSets V 𝒢, hcProb V 𝒢 t Y * coverWeight q (residualMin 𝒢 Y)) =
      ∑ p ∈ (indepSets V 𝒢).sigma (fun Y => residualMin 𝒢 Y),
        (activity t) ^ p.1.card * q ^ p.2.card := by
    rw [Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun Y hY => ?_
    dsimp only
    rw [coverWeight, hcProb, ite_eq_left hY, ← mul_assoc, mul_div_cancel₀ _ hZne, Finset.mul_sum]
  have hrhs : ∑ Z ∈ V.powerset \ indepSets V 𝒢,
        (activity t) ^ Z.card * ((1 + q / activity t) ^ (commonInter V 𝒢 Z).card - 1) =
      ∑ p ∈ (V.powerset \ indepSets V 𝒢).sigma (fun Z => (commonInter V 𝒢 Z).powerset.erase ∅),
        (activity t) ^ p.1.card * (q / activity t) ^ p.2.card := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun Z _ => ?_
    dsimp only
    rw [← Finset.mul_sum, sum_powerset_erase_empty_pow_card]
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun p _ => ⟨p.1 ∪ p.2, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨Y, B⟩ hp
    rcases Finset.mem_sigma.1 hp with ⟨hY, hB⟩
    dsimp only at hY hB
    rcases Finset.mem_image.1 (minFamily_subset _ hB) with ⟨E₀, hE₀, hE₀eq⟩
    have hBne : B ≠ ∅ := by
      rw [← hE₀eq]
      exact (Finset.sdiff_nonempty.2 ((mem_indepSets.1 hY).2 E₀ hE₀)).ne_empty
    have hBV : B ⊆ V := by
      rw [← hE₀eq]
      exact Finset.sdiff_subset.trans (h𝒢 E₀ hE₀).2
    have hZsub : Y ∪ B ⊆ V := Finset.union_subset (mem_indepSets.1 hY).1 hBV
    have hZni : Y ∪ B ∉ indepSets V 𝒢 := by
      intro hmem
      apply (mem_indepSets.1 hmem).2 E₀ hE₀
      intro x hx
      by_cases hxY : x ∈ Y
      · exact Finset.mem_union_left B hxY
      · exact Finset.mem_union_right Y (hE₀eq ▸ Finset.mem_sdiff.2 ⟨hx, hxY⟩)
    have hBinter : B ⊆ commonInter V 𝒢 (Y ∪ B) := by
      intro v hv
      refine Finset.mem_filter.2 ⟨hBV hv, fun E hE hEsub => ?_⟩
      have hEYsub : E \ Y ⊆ B := by
        intro x hx
        rcases Finset.mem_sdiff.1 hx with ⟨hxE, hxY⟩
        exact (Finset.mem_union.1 (hEsub hxE)).resolve_left hxY
      have hEYeq : E \ Y = B :=
        (Finset.mem_filter.1 hB).2 (E \ Y) (Finset.mem_image_of_mem _ hE) hEYsub
      rw [← hEYeq] at hv
      exact (Finset.mem_sdiff.1 hv).1
    exact Finset.mem_sigma.2
      ⟨Finset.mem_sdiff.2 ⟨Finset.mem_powerset.2 hZsub, hZni⟩,
        Finset.mem_erase.2 ⟨hBne, Finset.mem_powerset.2 hBinter⟩⟩
  · rintro ⟨Y₁, B₁⟩ hp₁ ⟨Y₂, B₂⟩ hp₂ heq
    have hB₁ : B₁ ∈ residualMin 𝒢 Y₁ := (Finset.mem_sigma.1 hp₁).2
    have hB₂ : B₂ ∈ residualMin 𝒢 Y₂ := (Finset.mem_sigma.1 hp₂).2
    rcases Finset.mem_image.1 (minFamily_subset _ hB₁) with ⟨E₁, _, hE₁⟩
    rcases Finset.mem_image.1 (minFamily_subset _ hB₂) with ⟨E₂, _, hE₂⟩
    have hdisj1 : Disjoint Y₁ B₁ := by rw [← hE₁]; exact disjoint_sdiff_self_right
    have hdisj2 : Disjoint Y₂ B₂ := by rw [← hE₂]; exact disjoint_sdiff_self_right
    have h1 : Y₁ ∪ B₁ = Y₂ ∪ B₂ := congrArg Sigma.fst heq
    have h2 : B₁ = B₂ := congrArg Sigma.snd heq
    subst h2
    have hY : Y₁ = Y₂ := by
      have := congrArg (fun s => s \ B₁) h1
      simpa [Finset.union_sdiff_cancel_right hdisj1.symm,
        Finset.union_sdiff_cancel_right hdisj2.symm,
        hdisj1.sdiff_eq_left, hdisj2.sdiff_eq_left] using this
    subst hY
    rfl
  · rintro ⟨Z, B⟩ hq
    rcases Finset.mem_sigma.1 hq with ⟨hZ, hB⟩
    rcases Finset.mem_sdiff.1 hZ with ⟨hZpow, hZni⟩
    have hZV : Z ⊆ V := Finset.mem_powerset.1 hZpow
    rcases Finset.mem_erase.1 hB with ⟨hBne, hBpow⟩
    have hBinter : B ⊆ commonInter V 𝒢 Z := Finset.mem_powerset.1 hBpow
    have hZex : ∃ E₀ ∈ 𝒢, E₀ ⊆ Z := by
      rw [mem_indepSets] at hZni
      push Not at hZni
      exact hZni hZV
    rcases hZex with ⟨E₀, hE₀, hE₀Z⟩
    have hBsubE : ∀ E ∈ 𝒢, E ⊆ Z → B ⊆ E := fun E hE hEZ v hv =>
      (Finset.mem_filter.1 (hBinter hv)).2 E hE hEZ
    have hBZ : B ⊆ Z := (hBsubE E₀ hE₀ hE₀Z).trans hE₀Z
    have hYmem : Z \ B ∈ indepSets V 𝒢 := by
      rw [mem_indepSets]
      refine ⟨Finset.sdiff_subset.trans hZV, fun E hE hEsub => ?_⟩
      have hBE : B ⊆ E := hBsubE E hE (hEsub.trans Finset.sdiff_subset)
      rcases Finset.nonempty_iff_ne_empty.2 hBne with ⟨v, hv⟩
      exact (Finset.mem_sdiff.1 (hEsub (hBE hv))).2 hv
    have hBmin : B ∈ residualMin 𝒢 (Z \ B) := by
      have hE₀eq : E₀ \ (Z \ B) = B := by
        ext v
        simp only [Finset.mem_sdiff, not_and, not_not]
        constructor
        · rintro ⟨hvE₀, h⟩
          exact h (hE₀Z hvE₀)
        · intro hvB
          exact ⟨hBsubE E₀ hE₀ hE₀Z hvB, fun _ => hvB⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨E₀, hE₀, hE₀eq⟩, ?_⟩
      intro B' hB' hB'sub
      rcases Finset.mem_image.1 hB' with ⟨E₁, hE₁, rfl⟩
      have hE₁Z : E₁ ⊆ Z := by
        intro x hx
        by_cases hxB : x ∈ Z \ B
        · exact Finset.sdiff_subset hxB
        · exact hBZ (hB'sub (Finset.mem_sdiff.2 ⟨hx, hxB⟩))
      have hBE₁ : B ⊆ E₁ := hBsubE E₁ hE₁ hE₁Z
      refine Finset.Subset.antisymm hB'sub ?_
      intro x hxB
      exact Finset.mem_sdiff.2 ⟨hBE₁ hxB, fun hx => (Finset.mem_sdiff.1 hx).2 hxB⟩
    refine ⟨⟨Z \ B, B⟩, Finset.mem_sigma.2 ⟨hYmem, hBmin⟩, ?_⟩
    ext
    · simp [Finset.sdiff_union_of_subset hBZ]
    · rfl
  · rintro ⟨Y, B⟩ hp
    have hB : B ∈ residualMin 𝒢 Y := (Finset.mem_sigma.1 hp).2
    rcases Finset.mem_image.1 (minFamily_subset _ hB) with ⟨E₀, _, hE₀⟩
    have hdisj : Disjoint Y B := by rw [← hE₀]; exact disjoint_sdiff_self_right
    dsimp only
    rw [Finset.card_union_of_disjoint hdisj, pow_add, div_pow]
    field_simp [hact_ne]

/-- Pointwise single-density bound inside Lemma 2.2:
$\tau_q(\mathcal{G}) \le e^{(r_0 - 1) q / \lambda_t} q B_t(\mathcal{G})$. -/
theorem smallEdge_pointwise_bound
    {V : Finset α} {𝒢 : Finset (Finset α)} {r₀ : ℕ} {q t : ℝ}
    (h𝒢 : IsHypergraphOn V 𝒢) (hr₀ : 1 ≤ r₀) (hbound : ∀ E ∈ 𝒢, E.card ≤ r₀)
    (hq : 0 < q) (ht0 : 0 < t) (ht1 : t < 1) :
    minCoverWeight V 𝒢 q ≤
      Real.exp (((r₀ : ℝ) - 1) * q / activity t) * q * expectedBlocked V 𝒢 t := by
  have hZpos : 0 < hcPartition V 𝒢 t := hcPartition_pos h𝒢 ht0 ht1
  have hact_pos : 0 < activity t := activity_pos ht0 ht1
  have havg : minCoverWeight V 𝒢 q ≤
      ∑ Y ∈ indepSets V 𝒢, hcProb V 𝒢 t Y * coverWeight q (residualMin 𝒢 Y) :=
    minCoverWeight_le_of_avg (indepSets V 𝒢) (hcProb V 𝒢 t)
      (fun Y _ => hcProb_nonneg h𝒢 ht0 ht1 Y) (sum_hcProb h𝒢 ht0 ht1)
      h𝒢 hq.le (residualMin 𝒢) (fun Y hY _ => residualMin_isCover hY)
  have hmul : hcPartition V 𝒢 t *
        (∑ Y ∈ indepSets V 𝒢, hcProb V 𝒢 t Y * coverWeight q (residualMin 𝒢 Y)) ≤
      Real.exp (((r₀ : ℝ) - 1) * q / activity t) * q *
        (hcPartition V 𝒢 t * expectedBlocked V 𝒢 t) := by
    rw [hcPartition_mul_avg_coverWeight_eq h𝒢 ht0 ht1,
      hcPartition_mul_expectedBlocked_eq h𝒢 ht0 ht1, Finset.mul_sum]
    refine Finset.sum_le_sum fun Z hZ => ?_
    have hτ : (commonInter V 𝒢 Z).card ≤ r₀ := commonInter_card_le hbound hZ
    have hZcard : 1 ≤ Z.card := card_pos_of_mem_sdiff_indepSets h𝒢 hZ
    have halg := one_add_pow_sub_one_le (div_pos hq hact_pos) hr₀ hτ
    have hpow : (activity t) ^ Z.card = (activity t) ^ (Z.card - 1) * activity t := by
      conv_lhs => rw [← Nat.sub_add_cancel hZcard, pow_succ]
    calc (activity t) ^ Z.card * ((1 + q / activity t) ^ (commonInter V 𝒢 Z).card - 1)
        ≤ (activity t) ^ Z.card *
            (((commonInter V 𝒢 Z).card : ℝ) * (q / activity t) *
              Real.exp (((r₀ : ℝ) - 1) * (q / activity t))) :=
          mul_le_mul_of_nonneg_left halg (pow_nonneg hact_pos.le _)
      _ = Real.exp (((r₀ : ℝ) - 1) * q / activity t) * q *
            (((commonInter V 𝒢 Z).card : ℝ) * (activity t) ^ (Z.card - 1)) := by
          rw [hpow, mul_div_assoc]
          field_simp [hact_pos.ne']
  have hdiv : ∑ Y ∈ indepSets V 𝒢, hcProb V 𝒢 t Y * coverWeight q (residualMin 𝒢 Y) ≤
      Real.exp (((r₀ : ℝ) - 1) * q / activity t) * q * expectedBlocked V 𝒢 t := by
    refine le_of_mul_le_mul_left ?_ hZpos
    linarith
  exact havg.trans hdiv

/-- Lemma 2.2 (general $u$-MVT inequality):
for $\rho \ge K_{\mathrm{sr}} r_0 q$,
$\tau_q(\mathcal{G}) \le \frac{e^{1/(\theta K_{\mathrm{sr}})}}{1 - \theta} q \frac{M_\rho(\mathcal{G})}{-\ln(1 - \rho)}$. -/
theorem smallEdge_uMVT_bound
    {V : Finset α} {𝒢 : Finset (Finset α)} {r₀ : ℕ} {q K_sr θ ρ : ℝ}
    (h𝒢 : IsHypergraphOn V 𝒢) (hr₀ : 1 ≤ r₀) (hbound : ∀ E ∈ 𝒢, E.card ≤ r₀)
    (hq : 0 < q) (hK : 0 < K_sr) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hgap : K_sr * (r₀ : ℝ) * q ≤ ρ) :
    minCoverWeight V 𝒢 q ≤
      (Real.exp (1 / (θ * K_sr)) / (1 - θ)) * q *
        (negLogIndep V 𝒢 ρ / (- Real.log (1 - ρ))) := by
  set u₂ : ℝ := - Real.log (1 - ρ)
  set u₁ : ℝ := θ * u₂
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  have hu₂_pos : 0 < u₂ := by
    have : Real.log (1 - ρ) < 0 := Real.log_neg h1ρ (by linarith)
    linarith
  have hu₁_pos : 0 < u₁ := mul_pos hθ0 hu₂_pos
  have hu₁₂ : u₁ < u₂ := by
    have : (1 - θ) * u₂ > 0 := mul_pos (sub_pos.2 hθ1) hu₂_pos
    linarith
  let h : ℝ → ℝ := fun u => negLogIndep V 𝒢 (1 - Real.exp (-u))
  have hderiv : ∀ u ∈ Set.Ioo u₁ u₂,
      HasDerivAt h (expectedBlocked V 𝒢 (1 - Real.exp (-u))) u := fun u hu =>
    hasDerivAt_negLogIndep_u h𝒢 (hu₁_pos.trans hu.1)
  have hcont : ContinuousOn h (Set.Icc u₁ u₂) := fun u hu =>
    (hasDerivAt_negLogIndep_u h𝒢 (lt_of_lt_of_le hu₁_pos hu.1)).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope h (fun u => expectedBlocked V 𝒢 (1 - Real.exp (-u)))
      hu₁₂ hcont hderiv with ⟨u_star, hu_star, hslope⟩
  set t_star : ℝ := 1 - Real.exp (-u_star)
  have hu_star_pos : 0 < u_star := hu₁_pos.trans hu_star.1
  have ht0 : 0 < t_star := by
    have : Real.exp (-u_star) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hu_star_pos)
    linarith
  have ht1 : t_star < 1 := by
    have : 0 < Real.exp (-u_star) := Real.exp_pos _
    linarith
  have hu₂_val : h u₂ = negLogIndep V 𝒢 ρ := by
    simp only [h, u₂, neg_neg, Real.exp_log h1ρ, sub_sub_cancel]
  have hu₁_nonneg : 0 ≤ h u₁ := by
    have hexp1 : Real.exp (-u₁) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hu₁_pos)
    have hexp0 : 0 < Real.exp (-u₁) := Real.exp_pos _
    exact negLogIndep_nonneg h𝒢 (by linarith) (by linarith)
  have hdiff : u₂ - u₁ = (1 - θ) * u₂ := by ring
  have hB_le : expectedBlocked V 𝒢 t_star ≤ negLogIndep V 𝒢 ρ / ((1 - θ) * u₂) := by
    have hden_pos : 0 < (1 - θ) * u₂ := mul_pos (sub_pos.2 hθ1) hu₂_pos
    calc expectedBlocked V 𝒢 t_star
        = (h u₂ - h u₁) / (u₂ - u₁) := hslope
      _ = (negLogIndep V 𝒢 ρ - h u₁) / ((1 - θ) * u₂) := by rw [hu₂_val, hdiff]
      _ ≤ negLogIndep V 𝒢 ρ / ((1 - θ) * u₂) :=
          div_le_div_of_nonneg_right (by linarith) hden_pos.le
  -- Concavity of log: θ * log(1 - ρ) ≤ log(1 - θ * ρ)
  have hconc : θ * Real.log (1 - ρ) ≤ Real.log (1 - θ * ρ) := by
    have hlog := strictConcaveOn_log_Ioi.concaveOn.2 h1ρ zero_lt_one hθ0.le (sub_nonneg.2 hθ1.le)
      (by ring : θ + (1 - θ) = 1)
    simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hlog
    convert hlog using 2
    ring
  have h1θρ : 0 < 1 - θ * ρ := by nlinarith
  have ht_gt : θ * ρ < t_star := by
    have hneg : -u_star < Real.log (1 - θ * ρ) := by
      have : -u_star < -u₁ := neg_lt_neg hu_star.1
      have hu1_eq : -u₁ = θ * Real.log (1 - ρ) := by simp only [u₁, u₂]; ring
      linarith
    have hexp_lt : Real.exp (-u_star) < 1 - θ * ρ := by
      calc Real.exp (-u_star) < Real.exp (Real.log (1 - θ * ρ)) := Real.exp_lt_exp.2 hneg
        _ = 1 - θ * ρ := Real.exp_log h1θρ
    linarith
  have hact_gt : θ * K_sr * (r₀ : ℝ) * q < activity t_star := by
    have ht_le_act : t_star < activity t_star := by
      rw [activity, lt_div_iff₀ (sub_pos.2 ht1)]
      nlinarith
    have hθgap : θ * K_sr * (r₀ : ℝ) * q ≤ θ * ρ := by
      have : θ * (K_sr * (r₀ : ℝ) * q) ≤ θ * ρ := mul_le_mul_of_nonneg_left hgap hθ0.le
      linarith
    linarith
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hr₀)
  have hexp_arg : ((r₀ : ℝ) - 1) * q / activity t_star ≤ 1 / (θ * K_sr) := by
    have hact_pos : 0 < activity t_star := activity_pos ht0 ht1
    have hθK_pos : 0 < θ * K_sr := mul_pos hθ0 hK
    rw [div_le_div_iff₀ hact_pos hθK_pos]
    nlinarith
  have hexp_le : Real.exp (((r₀ : ℝ) - 1) * q / activity t_star) ≤ Real.exp (1 / (θ * K_sr)) :=
    Real.exp_le_exp.2 hexp_arg
  have hpt := smallEdge_pointwise_bound h𝒢 hr₀ hbound hq ht0 ht1
  have hB_nonneg : 0 ≤ expectedBlocked V 𝒢 t_star := expectedBlocked_nonneg h𝒢 ht0 ht1
  calc minCoverWeight V 𝒢 q
      ≤ Real.exp (((r₀ : ℝ) - 1) * q / activity t_star) * q * expectedBlocked V 𝒢 t_star := hpt
    _ ≤ Real.exp (1 / (θ * K_sr)) * q * expectedBlocked V 𝒢 t_star := by
        gcongr
    _ ≤ Real.exp (1 / (θ * K_sr)) * q * (negLogIndep V 𝒢 ρ / ((1 - θ) * u₂)) := by
        gcongr
    _ = (Real.exp (1 / (θ * K_sr)) / (1 - θ)) * q *
          (negLogIndep V 𝒢 ρ / (- Real.log (1 - ρ))) := by
        have h1θ : 1 - θ ≠ 0 := (sub_pos.2 hθ1).ne'
        have hu2ne : u₂ ≠ 0 := hu₂_pos.ne'
        change Real.exp (1 / (θ * K_sr)) * q * (negLogIndep V 𝒢 ρ / ((1 - θ) * u₂)) =
          (Real.exp (1 / (θ * K_sr)) / (1 - θ)) * q * (negLogIndep V 𝒢 ρ / u₂)
        field_simp [h1θ, hu2ne]

/-- Lemma 2.2(1) ($K_{\mathrm{sr}} = 3600, \theta = 1/60$):
$\tau_q(\mathcal{G}) \le \frac{3600}{3481} q \frac{M_\rho(\mathcal{G})}{-\ln(1 - \rho)}$. -/
theorem smallEdge_spec1
    {V : Finset α} {𝒢 : Finset (Finset α)} {r₀ : ℕ} {q ρ : ℝ}
    (h𝒢 : IsHypergraphOn V 𝒢) (hr₀ : 1 ≤ r₀) (hbound : ∀ E ∈ 𝒢, E.card ≤ r₀)
    (hq : 0 < q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hgap : 3600 * (r₀ : ℝ) * q ≤ ρ) :
    minCoverWeight V 𝒢 q ≤
      (3600 / 3481 : ℝ) * q * (negLogIndep V 𝒢 ρ / (- Real.log (1 - ρ))) := by
  have hmain := smallEdge_uMVT_bound h𝒢 hr₀ hbound hq (by norm_num : (0 : ℝ) < 3600)
    (by norm_num : (0 : ℝ) < 1 / 60) (by norm_num : (1 / 60 : ℝ) < 1) hρ0 hρ1 hgap
  have hexp_le : Real.exp (1 / ((1 / 60 : ℝ) * 3600)) ≤ 60 / 59 := by
    have h1 : (59 / 60 : ℝ) ≤ Real.exp (- (1 / 60 : ℝ)) := by
      linarith [Real.add_one_le_exp (- (1 / 60 : ℝ))]
    rw [Real.exp_neg] at h1
    have h2 : (1 / ((1 / 60 : ℝ) * 3600)) = (1 / 60 : ℝ) := by norm_num
    rw [h2]
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
    linarith
  have hcoeff : Real.exp (1 / ((1 / 60 : ℝ) * 3600)) / (1 - 1 / 60) ≤ 3600 / 3481 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 60)]
    linarith
  have hM_nonneg : 0 ≤ negLogIndep V 𝒢 ρ := negLogIndep_nonneg h𝒢 hρ0 hρ1
  have hlog_pos : 0 < - Real.log (1 - ρ) := by
    have : Real.log (1 - ρ) < 0 := Real.log_neg (sub_pos.2 hρ1) (by linarith)
    linarith
  have hfac_nonneg : 0 ≤ q * (negLogIndep V 𝒢 ρ / (- Real.log (1 - ρ))) :=
    mul_nonneg hq.le (div_nonneg hM_nonneg hlog_pos.le)
  calc minCoverWeight V 𝒢 q
      ≤ (Real.exp (1 / ((1 / 60 : ℝ) * 3600)) / (1 - 1 / 60)) * q *
          (negLogIndep V 𝒢 ρ / (- Real.log (1 - ρ))) := hmain
    _ = (Real.exp (1 / ((1 / 60 : ℝ) * 3600)) / (1 - 1 / 60)) *
          (q * (negLogIndep V 𝒢 ρ / (- Real.log (1 - ρ)))) := by ring
    _ ≤ (3600 / 3481 : ℝ) * (q * (negLogIndep V 𝒢 ρ / (- Real.log (1 - ρ)))) :=
        mul_le_mul_of_nonneg_right hcoeff hfac_nonneg
    _ = (3600 / 3481 : ℝ) * q * (negLogIndep V 𝒢 ρ / (- Real.log (1 - ρ))) := by ring

/-- Lemma 2.2(2) ($K_{\mathrm{sr}} = 30, \theta = 1/5$):
for $\rho \ge 30 r_0 q$, $M_\rho(\mathcal{G}) \ge \frac{2(-\ln(1-\rho))}{3 q} \tau_q(\mathcal{G})$. -/
theorem smallEdge_spec2
    {V : Finset α} {𝒢 : Finset (Finset α)} {r₀ : ℕ} {q ρ : ℝ}
    (h𝒢 : IsHypergraphOn V 𝒢) (hr₀ : 1 ≤ r₀) (hbound : ∀ E ∈ 𝒢, E.card ≤ r₀)
    (hq : 0 < q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hgap : 30 * (r₀ : ℝ) * q ≤ ρ) :
    (2 * (- Real.log (1 - ρ)) / (3 * q)) * minCoverWeight V 𝒢 q ≤ negLogIndep V 𝒢 ρ := by
  have hmain := smallEdge_uMVT_bound h𝒢 hr₀ hbound hq (by norm_num : (0 : ℝ) < 30)
    (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (1 / 5 : ℝ) < 1) hρ0 hρ1 hgap
  have hexp_le : Real.exp (1 / ((1 / 5 : ℝ) * 30)) ≤ 6 / 5 := by
    have h1 : (5 / 6 : ℝ) ≤ Real.exp (- (1 / 6 : ℝ)) := by
      linarith [Real.add_one_le_exp (- (1 / 6 : ℝ))]
    rw [Real.exp_neg] at h1
    have h2 : (1 / ((1 / 5 : ℝ) * 30)) = (1 / 6 : ℝ) := by norm_num
    rw [h2]
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
    linarith
  have hcoeff : Real.exp (1 / ((1 / 5 : ℝ) * 30)) / (1 - 1 / 5) ≤ 3 / 2 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 5)]
    linarith
  have hM_nonneg : 0 ≤ negLogIndep V 𝒢 ρ := negLogIndep_nonneg h𝒢 hρ0 hρ1
  have hlog_pos : 0 < - Real.log (1 - ρ) := by
    have : Real.log (1 - ρ) < 0 := Real.log_neg (sub_pos.2 hρ1) (by linarith)
    linarith
  have hfac_nonneg : 0 ≤ q * (negLogIndep V 𝒢 ρ / (- Real.log (1 - ρ))) :=
    mul_nonneg hq.le (div_nonneg hM_nonneg hlog_pos.le)
  have htau : minCoverWeight V 𝒢 q ≤
      (3 / 2 : ℝ) * q * (negLogIndep V 𝒢 ρ / (- Real.log (1 - ρ))) := by
    calc minCoverWeight V 𝒢 q
        ≤ (Real.exp (1 / ((1 / 5 : ℝ) * 30)) / (1 - 1 / 5)) *
            (q * (negLogIndep V 𝒢 ρ / (- Real.log (1 - ρ)))) := by linarith
      _ ≤ (3 / 2 : ℝ) * (q * (negLogIndep V 𝒢 ρ / (- Real.log (1 - ρ)))) :=
          mul_le_mul_of_nonneg_right hcoeff hfac_nonneg
      _ = (3 / 2 : ℝ) * q * (negLogIndep V 𝒢 ρ / (- Real.log (1 - ρ))) := by ring
  have hmult_pos : 0 < 2 * (- Real.log (1 - ρ)) / (3 * q) :=
    div_pos (mul_pos (by norm_num) hlog_pos) (mul_pos (by norm_num) hq)
  calc (2 * (- Real.log (1 - ρ)) / (3 * q)) * minCoverWeight V 𝒢 q
      ≤ (2 * (- Real.log (1 - ρ)) / (3 * q)) *
          ((3 / 2 : ℝ) * q * (negLogIndep V 𝒢 ρ / (- Real.log (1 - ρ)))) :=
        mul_le_mul_of_nonneg_left htau hmult_pos.le
    _ = negLogIndep V 𝒢 ρ := by
        have hlog_ne : Real.log (1 - ρ) ≠ 0 := by linarith
        field_simp [hq.ne', hlog_ne]

/-- Exponential form of Lemma 2.2 at `q = ρ / (30 * r₀)`:
for every `r₀`-bounded hypergraph `𝒢` on `V` (`r₀ ≥ 1`) and `ρ ∈ (0, 1)`,
`indepProb V 𝒢 ρ ≤ Real.exp (- minCoverWeight V 𝒢 (ρ / (30 * r₀)))`. -/
theorem smallEdge_exp_bound
    {V : Finset α} {𝒢 : Finset (Finset α)} {r₀ : ℕ} {ρ : ℝ}
    (h𝒢 : IsHypergraphOn V 𝒢) (hr₀ : 1 ≤ r₀) (hbound : ∀ E ∈ 𝒢, E.card ≤ r₀)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    indepProb V 𝒢 ρ ≤ Real.exp (- minCoverWeight V 𝒢 (ρ / (30 * (r₀ : ℝ)))) := by
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast (by omega : 0 < r₀)
  have hq : 0 < ρ / (30 * (r₀ : ℝ)) := div_pos hρ0 (by positivity)
  have hgap : 30 * (r₀ : ℝ) * (ρ / (30 * (r₀ : ℝ))) ≤ ρ := by
    rw [mul_div_cancel₀ _ (by positivity)]
  have hspec := smallEdge_spec2 h𝒢 hr₀ hbound hq hρ0 hρ1 hgap
  have hρ_le : ρ ≤ - Real.log (1 - ρ) := by
    linarith [Real.log_le_sub_one_of_pos (sub_pos.2 hρ1)]
  have hmcw_nonneg : 0 ≤ minCoverWeight V 𝒢 (ρ / (30 * (r₀ : ℝ))) :=
    minCoverWeight_nonneg hq.le
  have hcoeff : (1 : ℝ) ≤ 2 * (- Real.log (1 - ρ)) / (3 * (ρ / (30 * (r₀ : ℝ)))) := by
    have hr1 : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
    have hden_pos : 0 < 3 * (ρ / (30 * (r₀ : ℝ))) := by positivity
    rw [le_div_iff₀ hden_pos]
    have hmul : 3 * (ρ / (30 * (r₀ : ℝ))) = ρ / (10 * (r₀ : ℝ)) := by ring
    rw [hmul, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  have hle : minCoverWeight V 𝒢 (ρ / (30 * (r₀ : ℝ))) ≤ negLogIndep V 𝒢 ρ := by
    calc minCoverWeight V 𝒢 (ρ / (30 * (r₀ : ℝ)))
        = 1 * minCoverWeight V 𝒢 (ρ / (30 * (r₀ : ℝ))) := (one_mul _).symm
      _ ≤ (2 * (- Real.log (1 - ρ)) / (3 * (ρ / (30 * (r₀ : ℝ))))) *
            minCoverWeight V 𝒢 (ρ / (30 * (r₀ : ℝ))) :=
          mul_le_mul_of_nonneg_right hcoeff hmcw_nonneg
      _ ≤ negLogIndep V 𝒢 ρ := hspec
  have hlog_le : Real.log (indepProb V 𝒢 ρ) ≤ - minCoverWeight V 𝒢 (ρ / (30 * (r₀ : ℝ))) := by
    unfold negLogIndep at hle; linarith
  have hexp := Real.exp_le_exp.2 hlog_le
  rwa [Real.exp_log (indepProb_pos h𝒢 hρ0 hρ1)] at hexp

end SmallEdgeBounds

end HypergraphSpanning1DensityUniversality
