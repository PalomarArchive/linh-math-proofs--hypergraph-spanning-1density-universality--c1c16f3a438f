module

public import CliffSwitching

/-!
# OuterTree: Simplified 2-Rule Outer-Tree Drift ($K_0 = 1$) and 4-Line Survival Contraction

Formalizes Section 3, Theorem 3.3:
- `OuterTreeResult`: packages the finite leaf list `leaves : List (OuterLeaf α)` together with
  probability normalization, partition invariants, leaf $\beta$-spreadness, marginal-sum
  contraction, exact unit-gain potential drift ($K_0 = 1$), and hyperedge descent.
- `exists_outer_tree`: constructs `OuterTreeResult` by strong induction on
  $|V| + |\mathcal{I}_V(\mathcal{H})|$.
- `outerTree_survival_contraction` (Theorem 3.3(2)): 4-line survival contraction for any
  $c$-bad independent set $J$.
- `outerTree_perEdge_survival_decay` (Theorem 3.3(3)): exponential per-edge survival decay
  for every $F \in \mathcal{F}_{\mathrm{surv}}^*(A)$.
-/

@[expose] public section

namespace HypergraphSpanning1DensityUniversality

open scoped BigOperators

section OuterTreeSection

variable {α : Type*} [DecidableEq α]

/-- Bundled leaf distribution and invariants for the 2-rule outer decision tree (Theorem 3.3). -/
structure OuterTreeResult (V₀ : Finset α) (ℋ₀ : Finset (Finset α)) (ρ' β : ℝ) where
  leaves : List (OuterLeaf α)
  prob_pos : ∀ ℓ ∈ leaves, 0 < ℓ.prob
  sum_prob : (leaves.map OuterLeaf.prob).sum = 1
  leaf_inv : ∀ ℓ ∈ leaves,
    IsAntichainOn ℓ.V ℓ.ℋ ∧
    ℓ.V ⊆ V₀ ∧ ℓ.C ⊆ V₀ ∧ ℓ.D ⊆ V₀ ∧
    Disjoint ℓ.V ℓ.C ∧ Disjoint ℓ.V ℓ.D ∧ Disjoint ℓ.C ℓ.D ∧
    ℓ.V ∪ ℓ.C ∪ ℓ.D = V₀
  leaf_spread : ∀ ℓ ∈ leaves, ∀ I' ∈ indepSets ℓ.V ℓ.ℋ,
    (β * ρ') ^ I'.card ≤ hcMarg ℓ.V ℓ.ℋ ρ' I'
  marg_partition_le : ∀ J : Finset α, J ⊆ V₀ →
    ((leaves.filter (fun ℓ => decide (Disjoint J ℓ.D))).map
      (fun ℓ => ℓ.prob * hcMarg ℓ.V ℓ.ℋ ρ' (J \ ℓ.C))).sum ≤
    hcMarg V₀ ℋ₀ ρ' J
  drift : ∀ d : ℝ, 0 < d → ∀ α_w : ℝ, 1 ≤ α_w → α_w ≤ 1 + d →
    let lamD := (1 + d) / (Real.log (1 / β) - 1)
    (leaves.map (fun ℓ => ℓ.prob * (ℓ.D.card : ℝ))).sum ≤
      (α_w * expectedBlocked V₀ ℋ₀ ρ' + lamD * hcSlack V₀ ℋ₀ ρ') -
      (leaves.map (fun ℓ => ℓ.prob *
        (α_w * expectedBlocked ℓ.V ℓ.ℋ ρ' + lamD * hcSlack ℓ.V ℓ.ℋ ρ'))).sum
  edge_descends : ∀ ℓ ∈ leaves, ∀ E ∈ ℋ₀, Disjoint E ℓ.D →
    ∃ F' ∈ ℓ.ℋ, F' ⊆ E \ ℓ.C

/-! ## Private Analytic & List Helpers -/

private lemma neg_log_one_sub_pos {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    0 < -Real.log (1 - ρ) := by
  have hlt : Real.log (1 - ρ) < 0 := Real.log_neg (sub_pos.2 h1) (by linarith)
  linarith

private lemma neg_log_one_sub_le_div {ρ : ℝ} (h1 : ρ < 1) :
    -Real.log (1 - ρ) ≤ ρ / (1 - ρ) := by
  have hpos : 0 < 1 - ρ := sub_pos.2 h1
  have hinv : 0 < (1 - ρ)⁻¹ := inv_pos.2 hpos
  have h := Real.log_le_sub_one_of_pos hinv
  rw [Real.log_inv] at h
  have hEq : (1 - ρ)⁻¹ - 1 = ρ / (1 - ρ) := by
    field_simp [hpos.ne']
    ring
  linarith

private lemma list_map_mul_left_sum {β : Type*} (L : List β) (c : ℝ) (f : β → ℝ) :
    (L.map (fun x => c * f x)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private lemma list_map_add_sum {β : Type*} (L : List β) (f g : β → ℝ) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_map_sum_le_sum {β : Type*} (L : List β) (f g : β → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private lemma list_filter_sum_le_of_imp {β : Type*} (L : List β)
    (p q : β → Bool) (f : β → ℝ)
    (hnonneg : ∀ x ∈ L, 0 ≤ f x)
    (himp : ∀ x ∈ L, p x = true → q x = true) :
    ((L.filter p).map f).sum ≤ ((L.filter q).map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => hnonneg y (List.mem_cons_of_mem x hy))
      (fun y hy => himp y (List.mem_cons_of_mem x hy))
    cases hp : p x <;> cases hq : q x
    · simpa [List.filter_cons, hp, hq] using ih'
    · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons]
      linarith [hnonneg x List.mem_cons_self]
    · exfalso
      have := himp x List.mem_cons_self hp
      rw [hq] at this
      exact Bool.false_ne_true this
    · simp only [List.filter_cons, hp, hq, ↓reduceIte, List.map_cons, List.sum_cons]
      linarith

omit [DecidableEq α] in
private lemma list_filter_sum_le_finset_sum {ι : Type*}
    (L : List (OuterLeaf α)) (ℬ : Finset ι)
    (P : OuterLeaf α → Prop) [DecidablePred P]
    (Q : ι → OuterLeaf α → Prop) [∀ j, DecidablePred (Q j)]
    (hpos : ∀ ℓ ∈ L, 0 ≤ ℓ.prob)
    (hcov : ∀ ℓ ∈ L, P ℓ → ∃ j ∈ ℬ, Q j ℓ) :
    ((L.filter (fun ℓ => decide (P ℓ))).map OuterLeaf.prob).sum ≤
      ∑ j ∈ ℬ, ((L.filter (fun ℓ => decide (Q j ℓ))).map OuterLeaf.prob).sum := by
  induction L with
  | nil => simp
  | cons ℓ L' ih =>
    have hℓ0 : 0 ≤ ℓ.prob := hpos ℓ List.mem_cons_self
    have ih' := ih (fun x hx => hpos x (List.mem_cons_of_mem ℓ hx))
      (fun x hx => hcov x (List.mem_cons_of_mem ℓ hx))
    have hsplit :
        ∑ j ∈ ℬ, (((ℓ :: L').filter (fun x => decide (Q j x))).map OuterLeaf.prob).sum =
        (∑ j ∈ ℬ, if Q j ℓ then ℓ.prob else 0) +
          ∑ j ∈ ℬ, ((L'.filter (fun x => decide (Q j x))).map OuterLeaf.prob).sum := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hq : Q j ℓ <;> simp [hq]
    rw [hsplit]
    by_cases hp : P ℓ
    · rcases hcov ℓ List.mem_cons_self hp with ⟨j₀, hj₀, hq₀⟩
      have hsingle : ℓ.prob ≤ ∑ j ∈ ℬ, if Q j ℓ then ℓ.prob else 0 := by
        calc ℓ.prob = if Q j₀ ℓ then ℓ.prob else 0 := by simp [hq₀]
          _ ≤ ∑ j ∈ ℬ, if Q j ℓ then ℓ.prob else 0 :=
            Finset.single_le_sum (f := fun j => if Q j ℓ then ℓ.prob else 0)
              (fun j _ => by split_ifs <;> linarith) hj₀
      simp only [List.filter_cons, decide_eq_true hp, ↓reduceIte, List.map_cons, List.sum_cons]
      linarith
    · have h0 : 0 ≤ ∑ j ∈ ℬ, if Q j ℓ then ℓ.prob else 0 :=
        Finset.sum_nonneg fun j _ => by split_ifs <;> linarith
      simp only [List.filter_cons, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
      linarith

private lemma binomLe_mono {n₁ n₂ j₁ j₂ : ℕ} (hn : n₁ ≤ n₂) (hj : j₁ ≤ j₂) :
    binomLe n₁ j₁ ≤ binomLe n₂ j₂ := by
  unfold binomLe
  calc ∑ b ∈ Finset.range (j₁ + 1), n₁.choose b
      ≤ ∑ b ∈ Finset.range (j₁ + 1), n₂.choose b :=
        Finset.sum_le_sum fun b _ => Nat.choose_le_choose b hn
    _ ≤ ∑ b ∈ Finset.range (j₂ + 1), n₂.choose b :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hj))

private lemma finset_sdiff_subset_iff {A B C : Finset α} :
    A \ B ⊆ C ↔ A ⊆ B ∪ C := by
  simp only [Finset.subset_iff, Finset.mem_sdiff, Finset.mem_union]
  constructor
  · intro h x hx
    by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · exact Or.inr (h ⟨hx, hxB⟩)
  · intro h x ⟨hxA, hxB⟩
    rcases h hxA with hB | hC
    · exact (hxB hB).elim
    · exact hC

private lemma finset_sdiff_sdiff (A B C : Finset α) :
    (A \ B) \ C = A \ (B ∪ C) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

/-! ## Rule 1 (Singleton Stripping) Helpers -/

private lemma rule1_isAntichainOn {V₀ : Finset α} {ℋ₀ : Finset (Finset α)}
    (hℋ₀ : IsAntichainOn V₀ ℋ₀) :
    let S := V₀.filter (fun v => ({v} : Finset α) ∈ ℋ₀)
    IsAntichainOn (V₀ \ S) (ℋ₀.filter (fun E => Disjoint E S)) := by
  intro S
  refine ⟨fun E hE => ?_, fun E₁ hE₁ E₂ hE₂ hsub => ?_⟩
  · rcases Finset.mem_filter.1 hE with ⟨hE₀, hdisj⟩
    exact ⟨(hℋ₀.1 E hE₀).1, Finset.subset_sdiff.2 ⟨(hℋ₀.1 E hE₀).2, hdisj⟩⟩
  · exact hℋ₀.2 E₁ (Finset.mem_filter.1 hE₁).1 E₂ (Finset.mem_filter.1 hE₂).1 hsub

private lemma rule1_indepSets_eq {V₀ : Finset α} {ℋ₀ : Finset (Finset α)}
    (_hℋ₀ : IsAntichainOn V₀ ℋ₀) :
    let S := V₀.filter (fun v => ({v} : Finset α) ∈ ℋ₀)
    indepSets (V₀ \ S) (ℋ₀.filter (fun E => Disjoint E S)) = indepSets V₀ ℋ₀ := by
  intro S
  ext Y
  simp only [mem_indepSets, Finset.subset_sdiff, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hYV, hdisj⟩, h⟩
    refine ⟨hYV, fun E hE hEY => ?_⟩
    by_cases hES : Disjoint E S
    · exact h E ⟨hE, hES⟩ hEY
    · rw [Finset.not_disjoint_iff] at hES
      rcases hES with ⟨v, hvE, hvS⟩
      exact Finset.disjoint_left.1 hdisj (hEY hvE) hvS
  · rintro ⟨hYV, h⟩
    refine ⟨⟨hYV, ?_⟩, fun E hE => h E hE.1⟩
    rw [Finset.disjoint_right]
    intro v hvS hvY
    have hvSing : ({v} : Finset α) ∈ ℋ₀ := (Finset.mem_filter.1 hvS).2
    exact h {v} hvSing (Finset.singleton_subset_iff.2 hvY)

private lemma rule1_expectedBlocked_eq {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {ρ' : ℝ}
    (hℋ₀ : IsAntichainOn V₀ ℋ₀) (hρ0 : 0 < ρ') (hρ1 : ρ' < 1) :
    let S := V₀.filter (fun v => ({v} : Finset α) ∈ ℋ₀)
    let V₁ := V₀ \ S
    let ℋ₁ := ℋ₀.filter (fun E => Disjoint E S)
    expectedBlocked V₁ ℋ₁ ρ' = expectedBlocked V₀ ℋ₀ ρ' - (S.card : ℝ) := by
  intro S V₁ ℋ₁
  have hℋ₁ : IsAntichainOn V₁ ℋ₁ := rule1_isAntichainOn hℋ₀
  have hind : indepSets V₁ ℋ₁ = indepSets V₀ ℋ₀ := rule1_indepSets_eq hℋ₀
  have hpart : hcPartition V₁ ℋ₁ ρ' = hcPartition V₀ ℋ₀ ρ' := by
    simp only [hcPartition, hind]
  have hprob : ∀ Y, hcProb V₁ ℋ₁ ρ' Y = hcProb V₀ ℋ₀ ρ' Y := by
    intro Y; simp only [hcProb, hind, hpart]
  have hSsub : S ⊆ V₀ := Finset.filter_subset _ _
  have hcard : (V₁.card : ℝ) = (V₀.card : ℝ) - (S.card : ℝ) := by
    have hsum : V₁.card + S.card = V₀.card := Finset.card_sdiff_add_card_eq_card hSsub
    have hcast : (V₁.card : ℝ) + (S.card : ℝ) = (V₀.card : ℝ) := by exact_mod_cast hsum
    linarith
  rw [expectedBlocked_eq_card_sub_expected_card_div hℋ₁.1 hρ0 hρ1,
    expectedBlocked_eq_card_sub_expected_card_div hℋ₀.1 hρ0 hρ1, hcard]
  simp only [hind, hprob]
  ring

private lemma rule1_hcSlack_eq {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {ρ' : ℝ}
    (hℋ₀ : IsAntichainOn V₀ ℋ₀) (hρ0 : 0 < ρ') (hρ1 : ρ' < 1) :
    let S := V₀.filter (fun v => ({v} : Finset α) ∈ ℋ₀)
    let V₁ := V₀ \ S
    let ℋ₁ := ℋ₀.filter (fun E => Disjoint E S)
    hcSlack V₁ ℋ₁ ρ' = hcSlack V₀ ℋ₀ ρ' := by
  intro S V₁ ℋ₁
  have hℋ₁ : IsAntichainOn V₁ ℋ₁ := rule1_isAntichainOn hℋ₀
  have hind : indepSets V₁ ℋ₁ = indepSets V₀ ℋ₀ := rule1_indepSets_eq hℋ₀
  have hpart : hcPartition V₁ ℋ₁ ρ' = hcPartition V₀ ℋ₀ ρ' := by
    simp only [hcPartition, hind]
  have hSsub : S ⊆ V₀ := Finset.filter_subset _ _
  have hcard : (V₁.card : ℝ) = (V₀.card : ℝ) - (S.card : ℝ) := by
    have hsum : V₁.card + S.card = V₀.card := Finset.card_sdiff_add_card_eq_card hSsub
    have hcast : (V₁.card : ℝ) + (S.card : ℝ) = (V₀.card : ℝ) := by exact_mod_cast hsum
    linarith
  have hM : negLogIndep V₁ ℋ₁ ρ' = negLogIndep V₀ ℋ₀ ρ' + (S.card : ℝ) * Real.log (1 - ρ') := by
    rw [negLogIndep_eq_sub hℋ₁.1 hρ0 hρ1, negLogIndep_eq_sub hℋ₀.1 hρ0 hρ1, hcard, hpart]
    ring
  have hB : expectedBlocked V₁ ℋ₁ ρ' = expectedBlocked V₀ ℋ₀ ρ' - (S.card : ℝ) :=
    rule1_expectedBlocked_eq hℋ₀ hρ0 hρ1
  have hlog : Real.log (1 - ρ') ≠ 0 := by linarith [neg_log_one_sub_pos hρ0 hρ1]
  unfold hcSlack
  rw [hB, hM]
  field_simp [hlog]
  ring

private def rule1_step {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {ρ' β : ℝ}
    (hℋ₀ : IsAntichainOn V₀ ℋ₀) (hρ0 : 0 < ρ') (hρ1 : ρ' < 1)
    (T₁ : OuterTreeResult (V₀ \ V₀.filter (fun v => ({v} : Finset α) ∈ ℋ₀))
      (ℋ₀.filter (fun E => Disjoint E (V₀.filter (fun v => ({v} : Finset α) ∈ ℋ₀)))) ρ' β) :
    OuterTreeResult V₀ ℋ₀ ρ' β := by
  let S := V₀.filter (fun v => ({v} : Finset α) ∈ ℋ₀)
  let V₁ := V₀ \ S
  let ℋ₁ := ℋ₀.filter (fun E => Disjoint E S)
  let lift : OuterLeaf α → OuterLeaf α := fun ℓ =>
    { prob := ℓ.prob, V := ℓ.V, ℋ := ℓ.ℋ, C := ℓ.C, D := S ∪ ℓ.D }
  have hSsub : S ⊆ V₀ := Finset.filter_subset _ _
  have hind : indepSets V₁ ℋ₁ = indepSets V₀ ℋ₀ := rule1_indepSets_eq hℋ₀
  have hmarg_eq : ∀ J, hcMarg V₁ ℋ₁ ρ' J = hcMarg V₀ ℋ₀ ρ' J := by
    intro J
    simp only [hcMarg, hcProb, hcPartition, hind]
  refine
    { leaves := T₁.leaves.map lift
      prob_pos := ?_
      sum_prob := ?_
      leaf_inv := ?_
      leaf_spread := ?_
      marg_partition_le := ?_
      drift := ?_
      edge_descends := ?_ }
  · intro ℓ' hℓ'
    rcases List.mem_map.1 hℓ' with ⟨ℓ, hℓ, rfl⟩
    exact T₁.prob_pos ℓ hℓ
  · rw [List.map_map]
    exact T₁.sum_prob
  · intro ℓ' hℓ'
    rcases List.mem_map.1 hℓ' with ⟨ℓ, hℓ, rfl⟩
    rcases T₁.leaf_inv ℓ hℓ with ⟨hac, hVV₁, hCV₁, hDV₁, hVC, hVD, hCD, hunion⟩
    have hVdisjS : Disjoint ℓ.V S := Finset.disjoint_of_subset_left hVV₁ Finset.sdiff_disjoint
    have hCdisjS : Disjoint ℓ.C S := Finset.disjoint_of_subset_left hCV₁ Finset.sdiff_disjoint
    refine ⟨hac, hVV₁.trans Finset.sdiff_subset, hCV₁.trans Finset.sdiff_subset,
      Finset.union_subset hSsub (hDV₁.trans Finset.sdiff_subset), hVC,
      Finset.disjoint_union_right.2 ⟨hVdisjS, hVD⟩,
      Finset.disjoint_union_right.2 ⟨hCdisjS, hCD⟩, ?_⟩
    calc ℓ.V ∪ ℓ.C ∪ (S ∪ ℓ.D) = S ∪ (ℓ.V ∪ ℓ.C ∪ ℓ.D) := by
            ext x; simp only [Finset.mem_union]; tauto
      _ = S ∪ (V₀ \ S) := by rw [hunion]
      _ = V₀ := Finset.union_sdiff_of_subset hSsub
  · intro ℓ' hℓ' I' hI'
    rcases List.mem_map.1 hℓ' with ⟨ℓ, hℓ, rfl⟩
    exact T₁.leaf_spread ℓ hℓ I' hI'
  · intro J hJV₀
    by_cases hJS : Disjoint J S
    · have hJV₁ : J ⊆ V₁ := Finset.subset_sdiff.2 ⟨hJV₀, hJS⟩
      have hfilt : (T₁.leaves.map lift).filter (fun ℓ' => decide (Disjoint J ℓ'.D)) =
          (T₁.leaves.filter (fun ℓ => decide (Disjoint J ℓ.D))).map lift := by
        rw [List.filter_map]
        congr 1
        refine List.filter_congr fun ℓ _ => ?_
        simp [lift, hJS]
      rw [hfilt, List.map_map, ← hmarg_eq J]
      exact T₁.marg_partition_le J hJV₁
    · have hfilt : (T₁.leaves.map lift).filter (fun ℓ' => decide (Disjoint J ℓ'.D)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro ℓ' hℓ'
        rcases List.mem_map.1 hℓ' with ⟨ℓ, _, rfl⟩
        simp only [lift, decide_eq_true_eq, Finset.disjoint_union_right]
        exact fun h => hJS h.1
      rw [hfilt]
      simpa using hcMarg_nonneg hℋ₀.1 hρ0 hρ1 J
  · intro d hd α_w hα1 hα2
    dsimp only
    set lamD := (1 + d) / (Real.log (1 / β) - 1)
    have hB : expectedBlocked V₁ ℋ₁ ρ' = expectedBlocked V₀ ℋ₀ ρ' - (S.card : ℝ) :=
      rule1_expectedBlocked_eq hℋ₀ hρ0 hρ1
    have hD : hcSlack V₁ ℋ₁ ρ' = hcSlack V₀ ℋ₀ ρ' :=
      rule1_hcSlack_eq hℋ₀ hρ0 hρ1
    have hcard_sum :
        ((T₁.leaves.map lift).map (fun ℓ' => ℓ'.prob * (ℓ'.D.card : ℝ))).sum =
        (S.card : ℝ) + (T₁.leaves.map (fun ℓ => ℓ.prob * (ℓ.D.card : ℝ))).sum := by
      rw [List.map_map]
      have hcongr : T₁.leaves.map ((fun ℓ' => ℓ'.prob * (ℓ'.D.card : ℝ)) ∘ lift) =
          T₁.leaves.map (fun ℓ => ℓ.prob * (S.card : ℝ) + ℓ.prob * (ℓ.D.card : ℝ)) := by
        refine List.map_congr_left fun ℓ hℓ => ?_
        have hDV₁ : ℓ.D ⊆ V₁ := (T₁.leaf_inv ℓ hℓ).2.2.2.1
        have hdisjSD : Disjoint S ℓ.D :=
          (Finset.disjoint_of_subset_left hDV₁ Finset.sdiff_disjoint).symm
        simp only [Function.comp_apply, lift, Finset.card_union_of_disjoint hdisjSD, Nat.cast_add]
        ring
      rw [hcongr, list_map_add_sum]
      have hSsum : (T₁.leaves.map (fun ℓ => ℓ.prob * (S.card : ℝ))).sum = (S.card : ℝ) := by
        have h1 : T₁.leaves.map (fun ℓ => ℓ.prob * (S.card : ℝ)) =
            T₁.leaves.map (fun ℓ => (S.card : ℝ) * ℓ.prob) := by
          refine List.map_congr_left fun ℓ _ => mul_comm _ _
        rw [h1, list_map_mul_left_sum, T₁.sum_prob, mul_one]
      rw [hSsum]
    rw [hcard_sum, List.map_map]
    have hcomp :
        (T₁.leaves.map ((fun ℓ => ℓ.prob *
          (α_w * expectedBlocked ℓ.V ℓ.ℋ ρ' + lamD * hcSlack ℓ.V ℓ.ℋ ρ')) ∘ lift)).sum =
        (T₁.leaves.map (fun ℓ => ℓ.prob *
          (α_w * expectedBlocked ℓ.V ℓ.ℋ ρ' + lamD * hcSlack ℓ.V ℓ.ℋ ρ'))).sum := rfl
    rw [hcomp]
    have hT₁ := T₁.drift d hd α_w hα1 hα2
    dsimp only at hT₁
    rw [hB, hD] at hT₁
    have hScard_nonneg : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hle : (S.card : ℝ) ≤ α_w * (S.card : ℝ) := by nlinarith
    linarith
  · intro ℓ' hℓ' E hE hdisj
    rcases List.mem_map.1 hℓ' with ⟨ℓ, hℓ, rfl⟩
    rcases Finset.disjoint_union_right.1 hdisj with ⟨hdisjS, hdisjD⟩
    exact T₁.edge_descends ℓ hℓ E (Finset.mem_filter.2 ⟨hE, hdisjS⟩) hdisjD

/-! ## Rule 2 ($\beta$-Bad Branching) Helpers -/

private lemma rule2_branch1_isAntichainOn {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {I : Finset α}
    (hℋ₀ : IsAntichainOn V₀ ℋ₀) (hI : I ∈ indepSets V₀ ℋ₀) :
    IsAntichainOn (V₀ \ I) (minFamily (ℋ₀.image (· \ I))) := by
  apply minFamily_isAntichainOn
  intro F hF
  rcases Finset.mem_image.1 hF with ⟨E, hE, rfl⟩
  refine ⟨Finset.sdiff_nonempty.2 ((mem_indepSets.1 hI).2 E hE), ?_⟩
  exact Finset.sdiff_subset_sdiff (hℋ₀.1 E hE).2 (Finset.Subset.refl I)

private lemma rule2_branch1_indepSets_iff {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {I R'' : Finset α}
    (hI : I ∈ indepSets V₀ ℋ₀) (hdisj : Disjoint I R'') :
    R'' ∈ indepSets (V₀ \ I) (minFamily (ℋ₀.image (· \ I))) ↔
      I ∪ R'' ∈ indepSets V₀ ℋ₀ := by
  rw [indepSets_minFamily]
  simp only [mem_indepSets, Finset.mem_image, Finset.subset_sdiff]
  have hIV₀ : I ⊆ V₀ := (mem_indepSets.1 hI).1
  constructor
  · rintro ⟨⟨hRV₀, _⟩, h⟩
    refine ⟨Finset.union_subset hIV₀ hRV₀, fun E hE hEIR => ?_⟩
    exact h (E \ I) ⟨E, hE, rfl⟩ (finset_sdiff_subset_iff.2 hEIR)
  · rintro ⟨hIRV₀, h⟩
    refine ⟨⟨Finset.subset_union_right.trans hIRV₀, hdisj.symm⟩, ?_⟩
    rintro _ ⟨E, hE, rfl⟩ hER
    exact h E hE (finset_sdiff_subset_iff.1 hER)

private lemma rule2_branch1_sum_eq {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {I : Finset α}
    (hI : I ∈ indepSets V₀ ℋ₀) (f : Finset α → ℝ) :
    ∑ R'' ∈ indepSets (V₀ \ I) (minFamily (ℋ₀.image (· \ I))), f (I ∪ R'') =
    ∑ R ∈ (indepSets V₀ ℋ₀).filter (I ⊆ ·), f R := by
  refine Finset.sum_nbij (fun R'' => I ∪ R'') ?_ ?_ ?_ (fun _ _ => rfl)
  · intro R'' hR''
    have hdisj : Disjoint I R'' :=
      (Finset.disjoint_of_subset_left (mem_indepSets.1 hR'').1 Finset.sdiff_disjoint).symm
    exact Finset.mem_filter.2
      ⟨(rule2_branch1_indepSets_iff hI hdisj).1 hR'', Finset.subset_union_left⟩
  · intro R₁ hR₁ R₂ hR₂ heq
    have hd1 : Disjoint I R₁ :=
      (Finset.disjoint_of_subset_left (mem_indepSets.1 hR₁).1 Finset.sdiff_disjoint).symm
    have hd2 : Disjoint I R₂ :=
      (Finset.disjoint_of_subset_left (mem_indepSets.1 hR₂).1 Finset.sdiff_disjoint).symm
    have h := congrArg (· \ I) heq
    simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using h
  · intro R hR
    rcases Finset.mem_filter.1 hR with ⟨hRind, hIR⟩
    have hdisj : Disjoint I (R \ I) := Finset.disjoint_sdiff
    have hunion : I ∪ (R \ I) = R := Finset.union_sdiff_of_subset hIR
    refine ⟨R \ I, Finset.mem_coe.2 ?_, hunion⟩
    rw [rule2_branch1_indepSets_iff hI hdisj, hunion]
    exact hRind

private lemma rule2_branch1_card_le {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {I : Finset α}
    (hI : I ∈ indepSets V₀ ℋ₀) :
    (indepSets (V₀ \ I) (minFamily (ℋ₀.image (· \ I)))).card ≤ (indepSets V₀ ℋ₀).card := by
  have h1 : ((indepSets (V₀ \ I) (minFamily (ℋ₀.image (· \ I)))).card : ℝ) =
      (((indepSets V₀ ℋ₀).filter (I ⊆ ·)).card : ℝ) := by
    have := rule2_branch1_sum_eq hI (fun _ => (1 : ℝ))
    simpa using this
  have h2 : (indepSets (V₀ \ I) (minFamily (ℋ₀.image (· \ I)))).card =
      ((indepSets V₀ ℋ₀).filter (I ⊆ ·)).card := by exact_mod_cast h1
  rw [h2]
  exact Finset.card_filter_le _ _

private lemma rule2_branch2_isAntichainOn {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {I : Finset α}
    (hℋ₀ : IsAntichainOn V₀ ℋ₀) (hI : I ∈ indepSets V₀ ℋ₀) (hIne : I.Nonempty) :
    IsAntichainOn V₀ (minFamily (insert I ℋ₀)) := by
  apply minFamily_isAntichainOn
  intro E hE
  rcases Finset.mem_insert.1 hE with rfl | hE₀
  · exact ⟨hIne, (mem_indepSets.1 hI).1⟩
  · exact hℋ₀.1 E hE₀

private lemma rule2_branch2_indepSets_eq {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {I : Finset α} :
    indepSets V₀ (minFamily (insert I ℋ₀)) = (indepSets V₀ ℋ₀).filter (fun R => ¬ I ⊆ R) := by
  rw [indepSets_minFamily]
  ext R
  simp only [mem_indepSets, Finset.mem_insert, Finset.mem_filter]
  constructor
  · rintro ⟨hRV, h⟩
    exact ⟨⟨hRV, fun E hE => h E (Or.inr hE)⟩, h I (Or.inl rfl)⟩
  · rintro ⟨⟨hRV, h⟩, hnI⟩
    refine ⟨hRV, fun E hE => ?_⟩
    rcases hE with rfl | hE₀
    · exact hnI
    · exact h E hE₀

private lemma rule2_branch1_hcPartition {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {I : Finset α}
    {ρ' : ℝ} (hℋ₀ : IsAntichainOn V₀ ℋ₀) (hI : I ∈ indepSets V₀ ℋ₀)
    (hρ0 : 0 < ρ') (hρ1 : ρ' < 1) :
    let V₁ := V₀ \ I
    let ℋ₁ := minFamily (ℋ₀.image (· \ I))
    (activity ρ') ^ I.card * hcPartition V₁ ℋ₁ ρ' =
      hcMarg V₀ ℋ₀ ρ' I * hcPartition V₀ ℋ₀ ρ' := by
  intro V₁ ℋ₁
  have hZ0 : hcPartition V₀ ℋ₀ ρ' ≠ 0 := (hcPartition_pos hℋ₀.1 hρ0 hρ1).ne'
  calc (activity ρ') ^ I.card * hcPartition V₁ ℋ₁ ρ'
      = ∑ R'' ∈ indepSets V₁ ℋ₁, (activity ρ') ^ I.card * (activity ρ') ^ R''.card := by
        unfold hcPartition; rw [Finset.mul_sum]
    _ = ∑ R'' ∈ indepSets V₁ ℋ₁, (activity ρ') ^ (I ∪ R'').card := by
        refine Finset.sum_congr rfl fun R'' hR'' => ?_
        have hdisj : Disjoint I R'' :=
          (Finset.disjoint_of_subset_left (mem_indepSets.1 hR'').1 Finset.sdiff_disjoint).symm
        rw [Finset.card_union_of_disjoint hdisj, pow_add]
    _ = ∑ R ∈ (indepSets V₀ ℋ₀).filter (I ⊆ ·), (activity ρ') ^ R.card :=
        rule2_branch1_sum_eq hI (fun R => (activity ρ') ^ R.card)
    _ = hcMarg V₀ ℋ₀ ρ' I * hcPartition V₀ ℋ₀ ρ' := by
        unfold hcMarg
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun R hR => ?_
        have hRind : R ∈ indepSets V₀ ℋ₀ := (Finset.mem_filter.1 hR).1
        simp only [hcProb, hRind, ↓reduceIte, div_mul_cancel₀ _ hZ0]

private lemma rule2_branch1_hcProb {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {I R'' : Finset α}
    {ρ' : ℝ} (hℋ₀ : IsAntichainOn V₀ ℋ₀) (hI : I ∈ indepSets V₀ ℋ₀)
    (hρ0 : 0 < ρ') (hρ1 : ρ' < 1)
    (hR'' : R'' ∈ indepSets (V₀ \ I) (minFamily (ℋ₀.image (· \ I)))) :
    hcMarg V₀ ℋ₀ ρ' I * hcProb (V₀ \ I) (minFamily (ℋ₀.image (· \ I))) ρ' R'' =
      hcProb V₀ ℋ₀ ρ' (I ∪ R'') := by
  set V₁ := V₀ \ I
  set ℋ₁ := minFamily (ℋ₀.image (· \ I))
  have hℋ₁ := rule2_branch1_isAntichainOn hℋ₀ hI
  have hdisj : Disjoint I R'' :=
    (Finset.disjoint_of_subset_left (mem_indepSets.1 hR'').1 Finset.sdiff_disjoint).symm
  have hIR : I ∪ R'' ∈ indepSets V₀ ℋ₀ := (rule2_branch1_indepSets_iff hI hdisj).1 hR''
  have hZ0 : hcPartition V₀ ℋ₀ ρ' ≠ 0 := (hcPartition_pos hℋ₀.1 hρ0 hρ1).ne'
  have hZ1 : hcPartition V₁ ℋ₁ ρ' ≠ 0 := (hcPartition_pos hℋ₁.1 hρ0 hρ1).ne'
  have hpart := rule2_branch1_hcPartition hℋ₀ hI hρ0 hρ1
  simp only [hcProb, hR'', hIR, ↓reduceIte, Finset.card_union_of_disjoint hdisj, pow_add]
  rw [mul_div_assoc', div_eq_div_iff hZ1 hZ0]
  calc hcMarg V₀ ℋ₀ ρ' I * (activity ρ') ^ R''.card * hcPartition V₀ ℋ₀ ρ'
      = (hcMarg V₀ ℋ₀ ρ' I * hcPartition V₀ ℋ₀ ρ') * (activity ρ') ^ R''.card := by ring
    _ = ((activity ρ') ^ I.card * hcPartition V₁ ℋ₁ ρ') * (activity ρ') ^ R''.card := by rw [hpart]
    _ = (activity ρ') ^ I.card * (activity ρ') ^ R''.card * hcPartition V₁ ℋ₁ ρ' := by ring

private lemma rule2_branch2_hcPartition {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {I : Finset α}
    {ρ' : ℝ} (hℋ₀ : IsAntichainOn V₀ ℋ₀) (hρ0 : 0 < ρ') (hρ1 : ρ' < 1) :
    hcPartition V₀ (minFamily (insert I ℋ₀)) ρ' =
      (1 - hcMarg V₀ ℋ₀ ρ' I) * hcPartition V₀ ℋ₀ ρ' := by
  have hZ0 : hcPartition V₀ ℋ₀ ρ' ≠ 0 := (hcPartition_pos hℋ₀.1 hρ0 hρ1).ne'
  have hsum :
      (∑ R ∈ (indepSets V₀ ℋ₀).filter (I ⊆ ·), (activity ρ') ^ R.card) +
      (∑ R ∈ (indepSets V₀ ℋ₀).filter (fun R => ¬ I ⊆ R), (activity ρ') ^ R.card) =
      hcPartition V₀ ℋ₀ ρ' := by
    unfold hcPartition
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have h1 : ∑ R ∈ (indepSets V₀ ℋ₀).filter (I ⊆ ·), (activity ρ') ^ R.card =
      hcMarg V₀ ℋ₀ ρ' I * hcPartition V₀ ℋ₀ ρ' := by
    unfold hcMarg
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun R hR => ?_
    simp only [hcProb, (Finset.mem_filter.1 hR).1, ↓reduceIte, div_mul_cancel₀ _ hZ0]
  have h2 : hcPartition V₀ (minFamily (insert I ℋ₀)) ρ' =
      ∑ R ∈ (indepSets V₀ ℋ₀).filter (fun R => ¬ I ⊆ R), (activity ρ') ^ R.card := by
    simp only [hcPartition, rule2_branch2_indepSets_eq]
  linarith

private lemma rule2_branch2_hcProb {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {I R : Finset α}
    {ρ' : ℝ} (hℋ₀ : IsAntichainOn V₀ ℋ₀) (hI : I ∈ indepSets V₀ ℋ₀) (hIne : I.Nonempty)
    (hρ0 : 0 < ρ') (hρ1 : ρ' < 1)
    (hR : R ∈ indepSets V₀ (minFamily (insert I ℋ₀))) :
    (1 - hcMarg V₀ ℋ₀ ρ' I) * hcProb V₀ (minFamily (insert I ℋ₀)) ρ' R =
      hcProb V₀ ℋ₀ ρ' R := by
  set ℋ₂ := minFamily (insert I ℋ₀)
  have hℋ₂ := rule2_branch2_isAntichainOn hℋ₀ hI hIne
  have hR' : R ∈ (indepSets V₀ ℋ₀).filter (fun R => ¬ I ⊆ R) := by
    rwa [← rule2_branch2_indepSets_eq]
  have hR0 : R ∈ indepSets V₀ ℋ₀ := (Finset.mem_filter.1 hR').1
  have hZ0 : hcPartition V₀ ℋ₀ ρ' ≠ 0 := (hcPartition_pos hℋ₀.1 hρ0 hρ1).ne'
  have hZ2 : hcPartition V₀ ℋ₂ ρ' ≠ 0 := (hcPartition_pos hℋ₂.1 hρ0 hρ1).ne'
  have hpart := rule2_branch2_hcPartition (I := I) hℋ₀ hρ0 hρ1
  simp only [hcProb, hR, hR0, ↓reduceIte]
  rw [mul_div_assoc', div_eq_div_iff hZ2 hZ0]
  calc (1 - hcMarg V₀ ℋ₀ ρ' I) * (activity ρ') ^ R.card * hcPartition V₀ ℋ₀ ρ'
      = ((1 - hcMarg V₀ ℋ₀ ρ' I) * hcPartition V₀ ℋ₀ ρ') * (activity ρ') ^ R.card := by ring
    _ = hcPartition V₀ ℋ₂ ρ' * (activity ρ') ^ R.card := by rw [← hpart]
    _ = (activity ρ') ^ R.card * hcPartition V₀ ℋ₂ ρ' := by ring

private lemma rule2_marg_partition {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {I J : Finset α}
    {ρ' : ℝ} (hℋ₀ : IsAntichainOn V₀ ℋ₀) (hI : I ∈ indepSets V₀ ℋ₀) (hIne : I.Nonempty)
    (hρ0 : 0 < ρ') (hρ1 : ρ' < 1) :
    let V₁ := V₀ \ I
    let ℋ₁ := minFamily (ℋ₀.image (· \ I))
    let ℋ₂ := minFamily (insert I ℋ₀)
    let pI := hcMarg V₀ ℋ₀ ρ' I
    pI * hcMarg V₁ ℋ₁ ρ' (J \ I) + (1 - pI) * hcMarg V₀ ℋ₂ ρ' J = hcMarg V₀ ℋ₀ ρ' J := by
  intro V₁ ℋ₁ ℋ₂ pI
  have h1 : pI * hcMarg V₁ ℋ₁ ρ' (J \ I) =
      ∑ R ∈ ((indepSets V₀ ℋ₀).filter (J ⊆ ·)).filter (I ⊆ ·), hcProb V₀ ℋ₀ ρ' R := by
    unfold hcMarg
    rw [Finset.mul_sum]
    have hcongr :
        ∑ R'' ∈ (indepSets V₁ ℋ₁).filter (J \ I ⊆ ·), pI * hcProb V₁ ℋ₁ ρ' R'' =
        ∑ R'' ∈ (indepSets V₁ ℋ₁).filter (J \ I ⊆ ·), hcProb V₀ ℋ₀ ρ' (I ∪ R'') := by
      refine Finset.sum_congr rfl fun R'' hR'' => ?_
      exact rule2_branch1_hcProb hℋ₀ hI hρ0 hρ1 (Finset.mem_filter.1 hR'').1
    rw [hcongr]
    refine Finset.sum_nbij (fun R'' => I ∪ R'') ?_ ?_ ?_ (fun _ _ => rfl)
    · intro R'' hR''
      rcases Finset.mem_filter.1 hR'' with ⟨hR''ind, hJIR''⟩
      have hdisj : Disjoint I R'' :=
        (Finset.disjoint_of_subset_left (mem_indepSets.1 hR''ind).1 Finset.sdiff_disjoint).symm
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨(rule2_branch1_indepSets_iff hI hdisj).1 hR''ind,
        finset_sdiff_subset_iff.1 hJIR''⟩, Finset.subset_union_left⟩
    · intro R₁ hR₁ R₂ hR₂ heq
      have hd1 : Disjoint I R₁ :=
        (Finset.disjoint_of_subset_left
          (mem_indepSets.1 (Finset.mem_filter.1 hR₁).1).1 Finset.sdiff_disjoint).symm
      have hd2 : Disjoint I R₂ :=
        (Finset.disjoint_of_subset_left
          (mem_indepSets.1 (Finset.mem_filter.1 hR₂).1).1 Finset.sdiff_disjoint).symm
      have h := congrArg (· \ I) heq
      simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using h
    · intro R hR
      rcases Finset.mem_filter.1 hR with ⟨hRJ, hIR⟩
      rcases Finset.mem_filter.1 hRJ with ⟨hRind, hJR⟩
      have hdisj : Disjoint I (R \ I) := Finset.disjoint_sdiff
      have hunion : I ∪ (R \ I) = R := Finset.union_sdiff_of_subset hIR
      refine ⟨R \ I, Finset.mem_filter.2 ⟨?_, ?_⟩, hunion⟩
      · rw [rule2_branch1_indepSets_iff hI hdisj, hunion]; exact hRind
      · exact Finset.sdiff_subset_sdiff hJR (Finset.Subset.refl I)
  have h2 : (1 - pI) * hcMarg V₀ ℋ₂ ρ' J =
      ∑ R ∈ ((indepSets V₀ ℋ₀).filter (J ⊆ ·)).filter (fun R => ¬ I ⊆ R), hcProb V₀ ℋ₀ ρ' R := by
    unfold hcMarg
    rw [Finset.mul_sum]
    have hcongr :
        ∑ R ∈ (indepSets V₀ ℋ₂).filter (J ⊆ ·), (1 - pI) * hcProb V₀ ℋ₂ ρ' R =
        ∑ R ∈ (indepSets V₀ ℋ₂).filter (J ⊆ ·), hcProb V₀ ℋ₀ ρ' R := by
      refine Finset.sum_congr rfl fun R hR => ?_
      exact rule2_branch2_hcProb hℋ₀ hI hIne hρ0 hρ1 (Finset.mem_filter.1 hR).1
    rw [hcongr]
    congr 1
    rw [rule2_branch2_indepSets_eq]
    ext R
    simp only [Finset.mem_filter]
    tauto
  rw [h1, h2]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

private lemma rule2_expectedBlocked_drift {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {I : Finset α}
    {ρ' : ℝ} (hℋ₀ : IsAntichainOn V₀ ℋ₀) (hI : I ∈ indepSets V₀ ℋ₀) (hIne : I.Nonempty)
    (hρ0 : 0 < ρ') (hρ1 : ρ' < 1) :
    let V₁ := V₀ \ I
    let ℋ₁ := minFamily (ℋ₀.image (· \ I))
    let ℋ₂ := minFamily (insert I ℋ₀)
    let pI := hcMarg V₀ ℋ₀ ρ' I
    pI * expectedBlocked V₁ ℋ₁ ρ' + (1 - pI) * expectedBlocked V₀ ℋ₂ ρ' -
      expectedBlocked V₀ ℋ₀ ρ' =
    pI * (I.card : ℝ) * (1 - ρ') / ρ' := by
  intro V₁ ℋ₁ ℋ₂ pI
  have hℋ₁ := rule2_branch1_isAntichainOn hℋ₀ hI
  have hℋ₂ := rule2_branch2_isAntichainOn hℋ₀ hI hIne
  have hIV₀ : I ⊆ V₀ := (mem_indepSets.1 hI).1
  have hcard1 : (V₁.card : ℝ) = (V₀.card : ℝ) - (I.card : ℝ) := by
    have hsum : V₁.card + I.card = V₀.card := Finset.card_sdiff_add_card_eq_card hIV₀
    have hcast : (V₁.card : ℝ) + (I.card : ℝ) = (V₀.card : ℝ) := by exact_mod_cast hsum
    linarith
  have hE1 :
      pI * (∑ R'' ∈ indepSets V₁ ℋ₁, hcProb V₁ ℋ₁ ρ' R'' * (R''.card : ℝ)) =
      (∑ R ∈ (indepSets V₀ ℋ₀).filter (I ⊆ ·), hcProb V₀ ℋ₀ ρ' R * (R.card : ℝ)) -
        pI * (I.card : ℝ) := by
    rw [Finset.mul_sum]
    have hstep :
        ∑ R'' ∈ indepSets V₁ ℋ₁, pI * (hcProb V₁ ℋ₁ ρ' R'' * (R''.card : ℝ)) =
        ∑ R'' ∈ indepSets V₁ ℋ₁,
          hcProb V₀ ℋ₀ ρ' (I ∪ R'') * (((I ∪ R'').card : ℝ) - (I.card : ℝ)) := by
      refine Finset.sum_congr rfl fun R'' hR'' => ?_
      have hdisj : Disjoint I R'' :=
        (Finset.disjoint_of_subset_left (mem_indepSets.1 hR'').1 Finset.sdiff_disjoint).symm
      rw [← mul_assoc, rule2_branch1_hcProb hℋ₀ hI hρ0 hρ1 hR'',
        Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      ring
    rw [hstep, rule2_branch1_sum_eq hI (fun R => hcProb V₀ ℋ₀ ρ' R * ((R.card : ℝ) - (I.card : ℝ)))]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  have hE2 :
      (1 - pI) * (∑ R ∈ indepSets V₀ ℋ₂, hcProb V₀ ℋ₂ ρ' R * (R.card : ℝ)) =
      ∑ R ∈ (indepSets V₀ ℋ₀).filter (fun R => ¬ I ⊆ R), hcProb V₀ ℋ₀ ρ' R * (R.card : ℝ) := by
    rw [Finset.mul_sum]
    have hstep :
        ∑ R ∈ indepSets V₀ ℋ₂, (1 - pI) * (hcProb V₀ ℋ₂ ρ' R * (R.card : ℝ)) =
        ∑ R ∈ indepSets V₀ ℋ₂, hcProb V₀ ℋ₀ ρ' R * (R.card : ℝ) := by
      refine Finset.sum_congr rfl fun R hR => ?_
      rw [← mul_assoc, rule2_branch2_hcProb hℋ₀ hI hIne hρ0 hρ1 hR]
    rw [hstep, rule2_branch2_indepSets_eq]
  have hEtot :
      pI * (∑ R'' ∈ indepSets V₁ ℋ₁, hcProb V₁ ℋ₁ ρ' R'' * (R''.card : ℝ)) +
      (1 - pI) * (∑ R ∈ indepSets V₀ ℋ₂, hcProb V₀ ℋ₂ ρ' R * (R.card : ℝ)) =
      (∑ R ∈ indepSets V₀ ℋ₀, hcProb V₀ ℋ₀ ρ' R * (R.card : ℝ)) - pI * (I.card : ℝ) := by
    rw [hE1, hE2]
    have hpart := Finset.sum_filter_add_sum_filter_not (indepSets V₀ ℋ₀) (I ⊆ ·)
      (fun R => hcProb V₀ ℋ₀ ρ' R * (R.card : ℝ))
    linarith
  rw [expectedBlocked_eq_card_sub_expected_card_div hℋ₁.1 hρ0 hρ1,
    expectedBlocked_eq_card_sub_expected_card_div hℋ₂.1 hρ0 hρ1,
    expectedBlocked_eq_card_sub_expected_card_div hℋ₀.1 hρ0 hρ1, hcard1]
  have hρne : ρ' ≠ 0 := hρ0.ne'
  field_simp [hρne]
  linarith

private lemma rule2_negLogIndep_drift {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {I : Finset α}
    {ρ' β : ℝ} (hℋ₀ : IsAntichainOn V₀ ℋ₀) (hI : I ∈ indepSets V₀ ℋ₀) (hIne : I.Nonempty)
    (hρ0 : 0 < ρ') (hρ1 : ρ' < 1) (hβ0 : 0 < β) (hβ1 : β < Real.exp (-1))
    (hbad : hcMarg V₀ ℋ₀ ρ' I < (β * ρ') ^ I.card) :
    let V₁ := V₀ \ I
    let ℋ₁ := minFamily (ℋ₀.image (· \ I))
    let ℋ₂ := minFamily (insert I ℋ₀)
    let pI := hcMarg V₀ ℋ₀ ρ' I
    pI * (I.card : ℝ) * Real.log (1 / β) <
      pI * negLogIndep V₁ ℋ₁ ρ' + (1 - pI) * negLogIndep V₀ ℋ₂ ρ' -
        negLogIndep V₀ ℋ₀ ρ' := by
  intro V₁ ℋ₁ ℋ₂ pI
  have hpI_pos : 0 < pI := by
    calc (0 : ℝ) < hcProb V₀ ℋ₀ ρ' I := hcProb_pos_of_mem hℋ₀.1 hρ0 hρ1 hI
      _ ≤ pI := Finset.single_le_sum (fun Y _ => hcProb_nonneg hℋ₀.1 hρ0 hρ1 Y)
          (Finset.mem_filter.2 ⟨hI, Finset.Subset.refl I⟩)
  have hβ_lt1 : β < 1 := hβ1.trans (Real.exp_lt_one_iff.2 (by norm_num))
  have hβρ_lt1 : β * ρ' < 1 := by nlinarith
  have hpI_lt1 : pI < 1 :=
    hbad.trans (pow_lt_one₀ (mul_pos hβ0 hρ0).le hβρ_lt1 hIne.card_pos.ne')
  have h1mpI_pos : 0 < 1 - pI := sub_pos.2 hpI_lt1
  have hIV₀ : I ⊆ V₀ := (mem_indepSets.1 hI).1
  have h1mρ_pos : 0 < 1 - ρ' := sub_pos.2 hρ1
  have hIP0_pos : 0 < indepProb V₀ ℋ₀ ρ' := indepProb_pos hℋ₀.1 hρ0 hρ1
  have hIP1 : indepProb V₁ ℋ₁ ρ' = (pI / ρ' ^ I.card) * indepProb V₀ ℋ₀ ρ' := by
    rw [indepProb_eq_mul_hcPartition V₁ ℋ₁ hρ1, indepProb_eq_mul_hcPartition V₀ ℋ₀ hρ1]
    have hpart := rule2_branch1_hcPartition hℋ₀ hI hρ0 hρ1
    have hact_pos : 0 < (activity ρ') ^ I.card := pow_pos (activity_pos hρ0 hρ1) _
    have hZ1 : hcPartition V₁ ℋ₁ ρ' = pI * hcPartition V₀ ℋ₀ ρ' / (activity ρ') ^ I.card := by
      rw [eq_div_iff hact_pos.ne']
      linarith
    rw [hZ1]
    have hpow : (1 - ρ') ^ V₁.card * (1 - ρ') ^ I.card = (1 - ρ') ^ V₀.card := by
      rw [← pow_add, Finset.card_sdiff_add_card_eq_card hIV₀]
    unfold activity
    rw [div_pow]
    have hρne : ρ' ^ I.card ≠ 0 := (pow_pos hρ0 _).ne'
    have h1mne : (1 - ρ') ^ I.card ≠ 0 := (pow_pos h1mρ_pos _).ne'
    field_simp [hρne, h1mne]
    calc (1 - ρ') ^ V₁.card * hcPartition V₀ ℋ₀ ρ' * (1 - ρ') ^ I.card
        = hcPartition V₀ ℋ₀ ρ' * ((1 - ρ') ^ V₁.card * (1 - ρ') ^ I.card) := by ring
      _ = hcPartition V₀ ℋ₀ ρ' * (1 - ρ') ^ V₀.card := by rw [hpow]
  have hIP2 : indepProb V₀ ℋ₂ ρ' = (1 - pI) * indepProb V₀ ℋ₀ ρ' := by
    rw [indepProb_eq_mul_hcPartition V₀ ℋ₂ hρ1, indepProb_eq_mul_hcPartition V₀ ℋ₀ hρ1,
      rule2_branch2_hcPartition (I := I) hℋ₀ hρ0 hρ1]
    ring
  have hM1 : negLogIndep V₁ ℋ₁ ρ' = negLogIndep V₀ ℋ₀ ρ' + Real.log (ρ' ^ I.card / pI) := by
    unfold negLogIndep
    rw [hIP1, Real.log_mul (div_pos hpI_pos (pow_pos hρ0 _)).ne' hIP0_pos.ne',
      Real.log_div hpI_pos.ne' (pow_pos hρ0 _).ne',
      Real.log_div (pow_pos hρ0 _).ne' hpI_pos.ne']
    ring
  have hM2 : negLogIndep V₀ ℋ₂ ρ' = negLogIndep V₀ ℋ₀ ρ' - Real.log (1 - pI) := by
    unfold negLogIndep
    rw [hIP2, Real.log_mul h1mpI_pos.ne' hIP0_pos.ne']
    ring
  have hΔM :
      pI * negLogIndep V₁ ℋ₁ ρ' + (1 - pI) * negLogIndep V₀ ℋ₂ ρ' - negLogIndep V₀ ℋ₀ ρ' =
      pI * Real.log (ρ' ^ I.card / pI) - (1 - pI) * Real.log (1 - pI) := by
    rw [hM1, hM2]; ring
  rw [hΔM]
  have hlog2 : -(1 - pI) * Real.log (1 - pI) > 0 := by
    have hlt : Real.log (1 - pI) < 0 := Real.log_neg h1mpI_pos (by linarith)
    nlinarith
  have hratio : (1 / β) ^ I.card < ρ' ^ I.card / pI := by
    rw [one_div, inv_pow, lt_div_iff₀ hpI_pos]
    have hmul : (β ^ I.card)⁻¹ * pI < (β ^ I.card)⁻¹ * (β * ρ') ^ I.card :=
      mul_lt_mul_of_pos_left hbad (inv_pos.2 (pow_pos hβ0 _))
    rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_pos hβ0 _).ne', one_mul] at hmul
    exact hmul
  have hlog1 : (I.card : ℝ) * Real.log (1 / β) < Real.log (ρ' ^ I.card / pI) := by
    have h := Real.log_lt_log (pow_pos (div_pos one_pos hβ0) _) hratio
    rwa [Real.log_pow] at h
  have h1 : pI * (I.card : ℝ) * Real.log (1 / β) < pI * Real.log (ρ' ^ I.card / pI) := by
    have := mul_lt_mul_of_pos_left hlog1 hpI_pos
    linarith
  linarith

private lemma rule2_potential_drift {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {I : Finset α}
    {ρ' β d α_w : ℝ} (hℋ₀ : IsAntichainOn V₀ ℋ₀) (hI : I ∈ indepSets V₀ ℋ₀) (hIne : I.Nonempty)
    (hρ0 : 0 < ρ') (hρ1 : ρ' < 1) (hβ0 : 0 < β) (hβ1 : β < Real.exp (-1))
    (hbad : hcMarg V₀ ℋ₀ ρ' I < (β * ρ') ^ I.card)
    (hd : 0 < d) (hα2 : α_w ≤ 1 + d) :
    let V₁ := V₀ \ I
    let ℋ₁ := minFamily (ℋ₀.image (· \ I))
    let ℋ₂ := minFamily (insert I ℋ₀)
    let pI := hcMarg V₀ ℋ₀ ρ' I
    let lamD := (1 + d) / (Real.log (1 / β) - 1)
    pI * (α_w * expectedBlocked V₁ ℋ₁ ρ' + lamD * hcSlack V₁ ℋ₁ ρ') +
    (1 - pI) * (α_w * expectedBlocked V₀ ℋ₂ ρ' + lamD * hcSlack V₀ ℋ₂ ρ') ≤
      α_w * expectedBlocked V₀ ℋ₀ ρ' + lamD * hcSlack V₀ ℋ₀ ρ' := by
  intro V₁ ℋ₁ ℋ₂ pI lamD
  set ΔB := pI * expectedBlocked V₁ ℋ₁ ρ' + (1 - pI) * expectedBlocked V₀ ℋ₂ ρ' -
    expectedBlocked V₀ ℋ₀ ρ'
  set ΔM := pI * negLogIndep V₁ ℋ₁ ρ' + (1 - pI) * negLogIndep V₀ ℋ₂ ρ' -
    negLogIndep V₀ ℋ₀ ρ'
  set Lρ := -Real.log (1 - ρ')
  have hLρ_pos : 0 < Lρ := neg_log_one_sub_pos hρ0 hρ1
  have hLρ_le : Lρ ≤ ρ' / (1 - ρ') := neg_log_one_sub_le_div hρ1
  have hpI_pos : 0 < pI := by
    calc (0 : ℝ) < hcProb V₀ ℋ₀ ρ' I := hcProb_pos_of_mem hℋ₀.1 hρ0 hρ1 hI
      _ ≤ pI := Finset.single_le_sum (fun Y _ => hcProb_nonneg hℋ₀.1 hρ0 hρ1 Y)
          (Finset.mem_filter.2 ⟨hI, Finset.Subset.refl I⟩)
  have hΔB_eq : ΔB = pI * (I.card : ℝ) * (1 - ρ') / ρ' :=
    rule2_expectedBlocked_drift hℋ₀ hI hIne hρ0 hρ1
  have hΔB_pos : 0 < ΔB := by
    rw [hΔB_eq]
    have hIc : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.2 hIne.card_pos
    exact div_pos (mul_pos (mul_pos hpI_pos hIc) (sub_pos.2 hρ1)) hρ0
  have hΔM_gt : pI * (I.card : ℝ) * Real.log (1 / β) < ΔM :=
    rule2_negLogIndep_drift hℋ₀ hI hIne hρ0 hρ1 hβ0 hβ1 hbad
  have hlogβ_gt1 : 1 < Real.log (1 / β) := by
    have hlt : Real.log β < -1 := by
      have := Real.log_lt_log hβ0 hβ1
      rwa [Real.log_exp] at this
    rw [one_div, Real.log_inv]
    linarith
  have hlogβ_sub_pos : 0 < Real.log (1 / β) - 1 := sub_pos.2 hlogβ_gt1
  have hlamD_pos : 0 < lamD := div_pos (by linarith) hlogβ_sub_pos
  have hΔM_div : Real.log (1 / β) * ΔB ≤ ΔM / Lρ := by
    rw [le_div_iff₀ hLρ_pos]
    have h1 : Real.log (1 / β) * ΔB * Lρ ≤ Real.log (1 / β) * ΔB * (ρ' / (1 - ρ')) :=
      mul_le_mul_of_nonneg_left hLρ_le (mul_pos (by linarith) hΔB_pos).le
    have h2 : Real.log (1 / β) * ΔB * (ρ' / (1 - ρ')) =
        pI * (I.card : ℝ) * Real.log (1 / β) := by
      rw [hΔB_eq]
      have hρne : ρ' ≠ 0 := hρ0.ne'
      have h1mne : 1 - ρ' ≠ 0 := (sub_pos.2 hρ1).ne'
      field_simp [hρne, h1mne]
    linarith
  have hΔD :
      pI * hcSlack V₁ ℋ₁ ρ' + (1 - pI) * hcSlack V₀ ℋ₂ ρ' - hcSlack V₀ ℋ₀ ρ' =
      ΔB - ΔM / Lρ := by
    unfold hcSlack
    simp only [ΔB, ΔM, Lρ]
    ring
  have hΔD_le :
      pI * hcSlack V₁ ℋ₁ ρ' + (1 - pI) * hcSlack V₀ ℋ₂ ρ' - hcSlack V₀ ℋ₀ ρ' ≤
      -(Real.log (1 / β) - 1) * ΔB := by
    rw [hΔD]; linarith
  have hlamD_mul : lamD * (Real.log (1 / β) - 1) = 1 + d :=
    div_mul_cancel₀ (1 + d) hlogβ_sub_pos.ne'
  have hΔΨ :
      (pI * (α_w * expectedBlocked V₁ ℋ₁ ρ' + lamD * hcSlack V₁ ℋ₁ ρ') +
        (1 - pI) * (α_w * expectedBlocked V₀ ℋ₂ ρ' + lamD * hcSlack V₀ ℋ₂ ρ')) -
      (α_w * expectedBlocked V₀ ℋ₀ ρ' + lamD * hcSlack V₀ ℋ₀ ρ') =
      α_w * ΔB + lamD * (pI * hcSlack V₁ ℋ₁ ρ' + (1 - pI) * hcSlack V₀ ℋ₂ ρ' - hcSlack V₀ ℋ₀ ρ') := by
    simp only [ΔB]
    ring
  have hbound :
      α_w * ΔB + lamD * (pI * hcSlack V₁ ℋ₁ ρ' + (1 - pI) * hcSlack V₀ ℋ₂ ρ' - hcSlack V₀ ℋ₀ ρ') ≤
      (α_w - (1 + d)) * ΔB := by
    calc α_w * ΔB +
          lamD * (pI * hcSlack V₁ ℋ₁ ρ' + (1 - pI) * hcSlack V₀ ℋ₂ ρ' - hcSlack V₀ ℋ₀ ρ')
        ≤ α_w * ΔB + lamD * (-(Real.log (1 / β) - 1) * ΔB) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hΔD_le hlamD_pos.le)
      _ = (α_w - lamD * (Real.log (1 / β) - 1)) * ΔB := by ring
      _ = (α_w - (1 + d)) * ΔB := by rw [hlamD_mul]
  have hnonpos : (α_w - (1 + d)) * ΔB ≤ 0 := by nlinarith
  linarith

private noncomputable def rule2_step {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {I : Finset α} {ρ' β : ℝ}
    (hℋ₀ : IsAntichainOn V₀ ℋ₀) (hI : I ∈ indepSets V₀ ℋ₀) (hIne : I.Nonempty)
    (hρ0 : 0 < ρ') (hρ1 : ρ' < 1) (hβ0 : 0 < β) (hβ1 : β < Real.exp (-1))
    (hbad : hcMarg V₀ ℋ₀ ρ' I < (β * ρ') ^ I.card)
    (T₁ : OuterTreeResult (V₀ \ I) (minFamily (ℋ₀.image (· \ I))) ρ' β)
    (T₂ : OuterTreeResult V₀ (minFamily (insert I ℋ₀)) ρ' β) :
    OuterTreeResult V₀ ℋ₀ ρ' β := by
  let V₁ := V₀ \ I
  let ℋ₁ := minFamily (ℋ₀.image (· \ I))
  let ℋ₂ := minFamily (insert I ℋ₀)
  let pI := hcMarg V₀ ℋ₀ ρ' I
  have hpI_pos : 0 < pI := by
    calc (0 : ℝ) < hcProb V₀ ℋ₀ ρ' I := hcProb_pos_of_mem hℋ₀.1 hρ0 hρ1 hI
      _ ≤ pI := Finset.single_le_sum (fun Y _ => hcProb_nonneg hℋ₀.1 hρ0 hρ1 Y)
          (Finset.mem_filter.2 ⟨hI, Finset.Subset.refl I⟩)
  have hβ_lt1 : β < 1 := hβ1.trans (Real.exp_lt_one_iff.2 (by norm_num))
  have hβρ_lt1 : β * ρ' < 1 := by nlinarith
  have hpI_lt1 : pI < 1 :=
    hbad.trans (pow_lt_one₀ (mul_pos hβ0 hρ0).le hβρ_lt1 hIne.card_pos.ne')
  have h1mpI_pos : 0 < 1 - pI := sub_pos.2 hpI_lt1
  have hIV₀ : I ⊆ V₀ := (mem_indepSets.1 hI).1
  let lift₁ : OuterLeaf α → OuterLeaf α := fun ℓ =>
    { prob := pI * ℓ.prob, V := ℓ.V, ℋ := ℓ.ℋ, C := I ∪ ℓ.C, D := ℓ.D }
  let lift₂ : OuterLeaf α → OuterLeaf α := fun ℓ =>
    { prob := (1 - pI) * ℓ.prob, V := ℓ.V, ℋ := ℓ.ℋ, C := ℓ.C, D := ℓ.D }
  refine
    { leaves := T₁.leaves.map lift₁ ++ T₂.leaves.map lift₂
      prob_pos := ?_
      sum_prob := ?_
      leaf_inv := ?_
      leaf_spread := ?_
      marg_partition_le := ?_
      drift := ?_
      edge_descends := ?_ }
  · intro ℓ' hℓ'
    rcases List.mem_append.1 hℓ' with h1 | h2
    · rcases List.mem_map.1 h1 with ⟨ℓ, hℓ, rfl⟩
      exact mul_pos hpI_pos (T₁.prob_pos ℓ hℓ)
    · rcases List.mem_map.1 h2 with ⟨ℓ, hℓ, rfl⟩
      exact mul_pos h1mpI_pos (T₂.prob_pos ℓ hℓ)
  · rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    have h1 : (T₁.leaves.map (OuterLeaf.prob ∘ lift₁)).sum = pI := by
      change (T₁.leaves.map (fun ℓ => pI * ℓ.prob)).sum = pI
      rw [list_map_mul_left_sum, T₁.sum_prob, mul_one]
    have h2 : (T₂.leaves.map (OuterLeaf.prob ∘ lift₂)).sum = 1 - pI := by
      change (T₂.leaves.map (fun ℓ => (1 - pI) * ℓ.prob)).sum = 1 - pI
      rw [list_map_mul_left_sum, T₂.sum_prob, mul_one]
    linarith
  · intro ℓ' hℓ'
    rcases List.mem_append.1 hℓ' with h1 | h2
    · rcases List.mem_map.1 h1 with ⟨ℓ, hℓ, rfl⟩
      rcases T₁.leaf_inv ℓ hℓ with ⟨hac, hVV₁, hCV₁, hDV₁, hVC, hVD, hCD, hunion⟩
      have hVdisjI : Disjoint ℓ.V I := Finset.disjoint_of_subset_left hVV₁ Finset.sdiff_disjoint
      have hDdisjI : Disjoint ℓ.D I := Finset.disjoint_of_subset_left hDV₁ Finset.sdiff_disjoint
      refine ⟨hac, hVV₁.trans Finset.sdiff_subset,
        Finset.union_subset hIV₀ (hCV₁.trans Finset.sdiff_subset),
        hDV₁.trans Finset.sdiff_subset,
        Finset.disjoint_union_right.2 ⟨hVdisjI, hVC⟩, hVD,
        Finset.disjoint_union_left.2 ⟨hDdisjI.symm, hCD⟩, ?_⟩
      calc ℓ.V ∪ (I ∪ ℓ.C) ∪ ℓ.D = I ∪ (ℓ.V ∪ ℓ.C ∪ ℓ.D) := by
              ext x; simp only [Finset.mem_union]; tauto
        _ = I ∪ (V₀ \ I) := by rw [hunion]
        _ = V₀ := Finset.union_sdiff_of_subset hIV₀
    · rcases List.mem_map.1 h2 with ⟨ℓ, hℓ, rfl⟩
      exact T₂.leaf_inv ℓ hℓ
  · intro ℓ' hℓ' I' hI'
    rcases List.mem_append.1 hℓ' with h1 | h2
    · rcases List.mem_map.1 h1 with ⟨ℓ, hℓ, rfl⟩
      exact T₁.leaf_spread ℓ hℓ I' hI'
    · rcases List.mem_map.1 h2 with ⟨ℓ, hℓ, rfl⟩
      exact T₂.leaf_spread ℓ hℓ I' hI'
  · intro J hJV₀
    rw [List.filter_append, List.map_append, List.sum_append]
    have hfilt1 :
        (((T₁.leaves.map lift₁).filter (fun ℓ' => decide (Disjoint J ℓ'.D))).map
          (fun ℓ' => ℓ'.prob * hcMarg ℓ'.V ℓ'.ℋ ρ' (J \ ℓ'.C))).sum =
        pI * ((T₁.leaves.filter (fun ℓ => decide (Disjoint (J \ I) ℓ.D))).map
          (fun ℓ => ℓ.prob * hcMarg ℓ.V ℓ.ℋ ρ' ((J \ I) \ ℓ.C))).sum := by
      have hf : (T₁.leaves.map lift₁).filter (fun ℓ' => decide (Disjoint J ℓ'.D)) =
          (T₁.leaves.filter (fun ℓ => decide (Disjoint (J \ I) ℓ.D))).map lift₁ := by
        rw [List.filter_map]
        congr 1
        refine List.filter_congr fun ℓ hℓ => ?_
        have hDdisjI : Disjoint ℓ.D I :=
          Finset.disjoint_of_subset_left (T₁.leaf_inv ℓ hℓ).2.2.2.1 Finset.sdiff_disjoint
        have heq : Disjoint J ℓ.D ↔ Disjoint (J \ I) ℓ.D := by
          simp only [Finset.disjoint_left, Finset.mem_sdiff]
          constructor
          · intro h x hx; exact h hx.1
          · intro h x hxJ hxD
            exact h ⟨hxJ, fun hxI => Finset.disjoint_left.1 hDdisjI hxD hxI⟩ hxD
        simp [lift₁, heq]
      rw [hf, List.map_map, ← list_map_mul_left_sum]
      congr 1
      refine List.map_congr_left fun ℓ _ => ?_
      simp only [Function.comp_apply, lift₁, ← finset_sdiff_sdiff]
      ring
    have hfilt2 :
        (((T₂.leaves.map lift₂).filter (fun ℓ' => decide (Disjoint J ℓ'.D))).map
          (fun ℓ' => ℓ'.prob * hcMarg ℓ'.V ℓ'.ℋ ρ' (J \ ℓ'.C))).sum =
        (1 - pI) * ((T₂.leaves.filter (fun ℓ => decide (Disjoint J ℓ.D))).map
          (fun ℓ => ℓ.prob * hcMarg ℓ.V ℓ.ℋ ρ' (J \ ℓ.C))).sum := by
      rw [List.filter_map, List.map_map, ← list_map_mul_left_sum]
      congr 1
      refine List.map_congr_left fun ℓ _ => ?_
      simp only [Function.comp_apply, lift₂]
      ring
    rw [hfilt1, hfilt2]
    have h1 := mul_le_mul_of_nonneg_left
      (T₁.marg_partition_le (J \ I) (Finset.sdiff_subset_sdiff hJV₀ (Finset.Subset.refl I)))
      hpI_pos.le
    have h2 := mul_le_mul_of_nonneg_left (T₂.marg_partition_le J hJV₀) h1mpI_pos.le
    have hpart := rule2_marg_partition (J := J) hℋ₀ hI hIne hρ0 hρ1
    linarith
  · intro d hd α_w hα1 hα2
    dsimp only
    set lamD := (1 + d) / (Real.log (1 / β) - 1)
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
    have hD1 :
        ((T₁.leaves.map lift₁).map (fun ℓ' => ℓ'.prob * (ℓ'.D.card : ℝ))).sum =
        pI * (T₁.leaves.map (fun ℓ => ℓ.prob * (ℓ.D.card : ℝ))).sum := by
      rw [List.map_map, ← list_map_mul_left_sum]
      congr 1
      refine List.map_congr_left fun ℓ _ => ?_
      simp only [Function.comp_apply, lift₁]; ring
    have hD2 :
        ((T₂.leaves.map lift₂).map (fun ℓ' => ℓ'.prob * (ℓ'.D.card : ℝ))).sum =
        (1 - pI) * (T₂.leaves.map (fun ℓ => ℓ.prob * (ℓ.D.card : ℝ))).sum := by
      rw [List.map_map, ← list_map_mul_left_sum]
      congr 1
      refine List.map_congr_left fun ℓ _ => ?_
      simp only [Function.comp_apply, lift₂]; ring
    have hP1 :
        ((T₁.leaves.map lift₁).map (fun ℓ' =>
          ℓ'.prob * (α_w * expectedBlocked ℓ'.V ℓ'.ℋ ρ' + lamD * hcSlack ℓ'.V ℓ'.ℋ ρ'))).sum =
        pI * (T₁.leaves.map (fun ℓ =>
          ℓ.prob * (α_w * expectedBlocked ℓ.V ℓ.ℋ ρ' + lamD * hcSlack ℓ.V ℓ.ℋ ρ'))).sum := by
      rw [List.map_map, ← list_map_mul_left_sum]
      congr 1
      refine List.map_congr_left fun ℓ _ => ?_
      simp only [Function.comp_apply, lift₁]; ring
    have hP2 :
        ((T₂.leaves.map lift₂).map (fun ℓ' =>
          ℓ'.prob * (α_w * expectedBlocked ℓ'.V ℓ'.ℋ ρ' + lamD * hcSlack ℓ'.V ℓ'.ℋ ρ'))).sum =
        (1 - pI) * (T₂.leaves.map (fun ℓ =>
          ℓ.prob * (α_w * expectedBlocked ℓ.V ℓ.ℋ ρ' + lamD * hcSlack ℓ.V ℓ.ℋ ρ'))).sum := by
      rw [List.map_map, ← list_map_mul_left_sum]
      congr 1
      refine List.map_congr_left fun ℓ _ => ?_
      simp only [Function.comp_apply, lift₂]; ring
    rw [hD1, hD2, hP1, hP2]
    have hT₁ := mul_le_mul_of_nonneg_left (T₁.drift d hd α_w hα1 hα2) hpI_pos.le
    have hT₂ := mul_le_mul_of_nonneg_left (T₂.drift d hd α_w hα1 hα2) h1mpI_pos.le
    have hstep := rule2_potential_drift hℋ₀ hI hIne hρ0 hρ1 hβ0 hβ1 hbad hd hα2
    linarith
  · intro ℓ' hℓ' E hE hdisj
    rcases List.mem_append.1 hℓ' with h1 | h2
    · rcases List.mem_map.1 h1 with ⟨ℓ, hℓ, rfl⟩
      rcases exists_mem_minFamily_subset (Finset.mem_image_of_mem (· \ I) hE) with ⟨E₁, hE₁, hE₁sub⟩
      have hdisj₁ : Disjoint E₁ ℓ.D :=
        Finset.disjoint_of_subset_left (hE₁sub.trans Finset.sdiff_subset) hdisj
      rcases T₁.edge_descends ℓ hℓ E₁ hE₁ hdisj₁ with ⟨F', hF', hF'sub⟩
      refine ⟨F', hF', ?_⟩
      calc F' ⊆ E₁ \ ℓ.C := hF'sub
        _ ⊆ (E \ I) \ ℓ.C := Finset.sdiff_subset_sdiff hE₁sub (Finset.Subset.refl _)
        _ = E \ (I ∪ ℓ.C) := finset_sdiff_sdiff E I ℓ.C
    · rcases List.mem_map.1 h2 with ⟨ℓ, hℓ, rfl⟩
      rcases exists_mem_minFamily_subset (Finset.mem_insert_of_mem hE) with ⟨E₂, hE₂, hE₂sub⟩
      have hdisj₂ : Disjoint E₂ ℓ.D := Finset.disjoint_of_subset_left hE₂sub hdisj
      rcases T₂.edge_descends ℓ hℓ E₂ hE₂ hdisj₂ with ⟨F', hF', hF'sub⟩
      exact ⟨F', hF', hF'sub.trans (Finset.sdiff_subset_sdiff hE₂sub (Finset.Subset.refl _))⟩

/-! ## Main Public Theorems (Theorem 3.3) -/

/-- Theorem 3.3(1) (Existence of the 2-rule outer decision tree with unit-gain drift $K_0 = 1$). -/
theorem exists_outer_tree
    (V₀ : Finset α) (ℋ₀ : Finset (Finset α)) (hℋ₀ : IsAntichainOn V₀ ℋ₀)
    (ρ' β : ℝ) (hρ0 : 0 < ρ') (hρ1 : ρ' < 1)
    (hβ0 : 0 < β) (hβ1 : β < Real.exp (-1)) :
    Nonempty (OuterTreeResult V₀ ℋ₀ ρ' β) := by
  classical
  suffices h : ∀ n : ℕ, ∀ (V : Finset α) (ℋ : Finset (Finset α)),
      IsAntichainOn V ℋ → V.card + (indepSets V ℋ).card = n →
      Nonempty (OuterTreeResult V ℋ ρ' β) from
    h (V₀.card + (indepSets V₀ ℋ₀).card) V₀ ℋ₀ hℋ₀ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V ℋ hℋ hn
    let S := V.filter (fun v => ({v} : Finset α) ∈ ℋ)
    by_cases hS : S.Nonempty
    · -- Case 1: Rule 1 (Singleton stripping)
      let V₁ := V \ S
      let ℋ₁ := ℋ.filter (fun E => Disjoint E S)
      have hℋ₁ : IsAntichainOn V₁ ℋ₁ := rule1_isAntichainOn hℋ
      have hind₁ : indepSets V₁ ℋ₁ = indepSets V ℋ := rule1_indepSets_eq hℋ
      have hSsub : S ⊆ V := Finset.filter_subset _ _
      have hlt : V₁.card + (indepSets V₁ ℋ₁).card < n := by
        have hsum : V₁.card + S.card = V.card := Finset.card_sdiff_add_card_eq_card hSsub
        have hpos : 0 < S.card := hS.card_pos
        rw [← hn, hind₁]
        omega
      rcases ih _ hlt V₁ ℋ₁ hℋ₁ rfl with ⟨T₁⟩
      exact ⟨rule1_step hℋ hρ0 hρ1 T₁⟩
    · by_cases hbad : ∃ I ∈ indepSets V ℋ, I.Nonempty ∧ hcMarg V ℋ ρ' I < (β * ρ') ^ I.card
      · -- Case 2: Rule 2 ($\beta$-bad set branching)
        rcases hbad with ⟨I, hI, hIne, hIbad⟩
        let V₁ := V \ I
        let ℋ₁ := minFamily (ℋ.image (· \ I))
        let ℋ₂ := minFamily (insert I ℋ)
        have hℋ₁ : IsAntichainOn V₁ ℋ₁ := rule2_branch1_isAntichainOn hℋ hI
        have hℋ₂ : IsAntichainOn V ℋ₂ := rule2_branch2_isAntichainOn hℋ hI hIne
        have hIV : I ⊆ V := (mem_indepSets.1 hI).1
        have hlt1 : V₁.card + (indepSets V₁ ℋ₁).card < n := by
          have hsum : V₁.card + I.card = V.card := Finset.card_sdiff_add_card_eq_card hIV
          have hcardI_pos : 0 < I.card := hIne.card_pos
          have hind_le : (indepSets V₁ ℋ₁).card ≤ (indepSets V ℋ).card :=
            rule2_branch1_card_le hI
          rw [← hn]
          omega
        have hlt2 : V.card + (indepSets V ℋ₂).card < n := by
          rw [← hn, rule2_branch2_indepSets_eq]
          have hss : (indepSets V ℋ).filter (fun R => ¬ I ⊆ R) ⊂ indepSets V ℋ := by
            rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
            exact ⟨I, hI, by simp⟩
          have hcard_lt : ((indepSets V ℋ).filter (fun R => ¬ I ⊆ R)).card <
              (indepSets V ℋ).card := Finset.card_lt_card hss
          omega
        rcases ih _ hlt1 V₁ ℋ₁ hℋ₁ rfl with ⟨T₁⟩
        rcases ih _ hlt2 V ℋ₂ hℋ₂ rfl with ⟨T₂⟩
        exact ⟨rule2_step hℋ hI hIne hρ0 hρ1 hβ0 hβ1 hIbad T₁ T₂⟩
      · -- Case 3: Leaf
        push Not at hbad
        refine ⟨{
          leaves := [{ prob := 1, V := V, ℋ := ℋ, C := ∅, D := ∅ }]
          prob_pos := by intro ℓ hℓ; simp at hℓ; subst hℓ; norm_num
          sum_prob := by simp
          leaf_inv := by
            intro ℓ hℓ; simp at hℓ; subst hℓ
            exact ⟨hℋ, Finset.Subset.refl _, Finset.empty_subset _, Finset.empty_subset _,
              Finset.disjoint_empty_right _, Finset.disjoint_empty_right _,
              Finset.disjoint_empty_right _, by simp⟩
          leaf_spread := by
            intro ℓ hℓ I' hI'; simp at hℓ; subst hℓ
            by_cases hne : I'.Nonempty
            · exact hbad I' hI' hne
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              subst hne
              simp [hcMarg_empty hℋ.1 hρ0 hρ1]
          marg_partition_le := by
            intro J _; simp
          drift := by
            intro d _ α_w _ _; simp
          edge_descends := by
            intro ℓ hℓ E hE _; simp at hℓ; subst hℓ
            exact ⟨E, hE, by simp⟩
        }⟩

/-- Theorem 3.3(2) (4-Line Survival Contraction for any $c$-bad independent set $J$). -/
theorem outerTree_survival_contraction
    {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {ρ' β c : ℝ}
    (T : OuterTreeResult V₀ ℋ₀ ρ' β)
    (hρ0 : 0 < ρ') (hρ1 : ρ' < 1)
    (hc0 : 0 < c) (hcβ : c < β) (hβ1 : β < Real.exp (-1))
    {J : Finset α} (hJ : J ∈ indepSets V₀ ℋ₀) (hJne : J.Nonempty)
    (hbad : hcMarg V₀ ℋ₀ ρ' J < (c * ρ') ^ J.card) :
    ((T.leaves.filter (fun ℓ =>
      decide (Disjoint J ℓ.D ∧ J \ ℓ.C ∈ indepSets ℓ.V ℓ.ℋ))).map OuterLeaf.prob).sum <
    (c / β) ^ J.card := by
  have _ := hJne
  have hβ0 : 0 < β := hc0.trans hcβ
  have hβ_lt1 : β < 1 := hβ1.trans (Real.exp_lt_one_iff.2 (by norm_num))
  have hβρ_pos : 0 < β * ρ' := mul_pos hβ0 hρ0
  have hβρ_le1 : β * ρ' ≤ 1 := by nlinarith
  set L_alive := T.leaves.filter (fun ℓ =>
    decide (Disjoint J ℓ.D ∧ J \ ℓ.C ∈ indepSets ℓ.V ℓ.ℋ))
  have hstep1 :
      (β * ρ') ^ J.card * (L_alive.map OuterLeaf.prob).sum ≤
      (L_alive.map (fun ℓ => ℓ.prob * hcMarg ℓ.V ℓ.ℋ ρ' (J \ ℓ.C))).sum := by
    rw [← list_map_mul_left_sum]
    refine list_map_sum_le_sum L_alive _ _ fun ℓ hℓ => ?_
    rcases List.mem_filter.1 hℓ with ⟨hℓT, hdec⟩
    have hcond : Disjoint J ℓ.D ∧ J \ ℓ.C ∈ indepSets ℓ.V ℓ.ℋ := of_decide_eq_true hdec
    have hpow : (β * ρ') ^ J.card ≤ (β * ρ') ^ (J \ ℓ.C).card :=
      pow_le_pow_of_le_one hβρ_pos.le hβρ_le1 (Finset.card_le_card Finset.sdiff_subset)
    have hspr : (β * ρ') ^ (J \ ℓ.C).card ≤ hcMarg ℓ.V ℓ.ℋ ρ' (J \ ℓ.C) :=
      T.leaf_spread ℓ hℓT (J \ ℓ.C) hcond.2
    have hprob0 : 0 ≤ ℓ.prob := (T.prob_pos ℓ hℓT).le
    calc (β * ρ') ^ J.card * ℓ.prob = ℓ.prob * (β * ρ') ^ J.card := mul_comm _ _
      _ ≤ ℓ.prob * hcMarg ℓ.V ℓ.ℋ ρ' (J \ ℓ.C) :=
        mul_le_mul_of_nonneg_left (hpow.trans hspr) hprob0
  have hstep2 :
      (L_alive.map (fun ℓ => ℓ.prob * hcMarg ℓ.V ℓ.ℋ ρ' (J \ ℓ.C))).sum ≤
      ((T.leaves.filter (fun ℓ => decide (Disjoint J ℓ.D))).map
        (fun ℓ => ℓ.prob * hcMarg ℓ.V ℓ.ℋ ρ' (J \ ℓ.C))).sum := by
    refine list_filter_sum_le_of_imp T.leaves _ _ _ ?_ ?_
    · intro ℓ hℓ
      exact mul_nonneg (T.prob_pos ℓ hℓ).le
        (hcMarg_nonneg (T.leaf_inv ℓ hℓ).1.1 hρ0 hρ1 (J \ ℓ.C))
    · intro ℓ _ hdec
      exact decide_eq_true (of_decide_eq_true hdec).1
  have hstep3 :
      ((T.leaves.filter (fun ℓ => decide (Disjoint J ℓ.D))).map
        (fun ℓ => ℓ.prob * hcMarg ℓ.V ℓ.ℋ ρ' (J \ ℓ.C))).sum ≤
      hcMarg V₀ ℋ₀ ρ' J :=
    T.marg_partition_le J (mem_indepSets.1 hJ).1
  have hmul_lt : (β * ρ') ^ J.card * (L_alive.map OuterLeaf.prob).sum < (c * ρ') ^ J.card :=
    lt_of_le_of_lt (hstep1.trans (hstep2.trans hstep3)) hbad
  have hpow_pos : 0 < (β * ρ') ^ J.card := pow_pos hβρ_pos _
  have hratio : (c * ρ') ^ J.card / (β * ρ') ^ J.card = (c / β) ^ J.card := by
    rw [← div_pow, mul_div_mul_right c β hρ0.ne']
  rw [← hratio, lt_div_iff₀' hpow_pos]
  exact hmul_lt

/-- Theorem 3.3(3) (Exponential Per-Edge Survival Decay for $F \in \mathcal{F}_{\mathrm{surv}}^*(A)$). -/
theorem outerTree_perEdge_survival_decay
    {V : Finset α} {ℋ 𝒢_rem : Finset (Finset α)} {k_cur k_next : ℕ}
    {ρ γ c β : ℝ} {A F : Finset α}
    (hℋ : IsAntichainOn V ℋ) (hA : A ∈ indepSets V ℋ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc0 : 0 < c) (hcβ : c < β) (hβ1 : β < Real.exp (-1))
    (hk1 : 1 ≤ k_next) (hklt : k_next < k_cur)
    (hF : F ∈ fSurvStar V ℋ 𝒢_rem k_next ρ γ c A) (hFcard : F.card ≤ k_cur)
    (T : OuterTreeResult (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) β) :
    ((T.leaves.filter (fun ℓ =>
      decide (Disjoint F ℓ.D ∧ ∀ F' ∈ ℓ.ℋ, F' ⊆ F \ ℓ.C → k_next < F'.card))).map
        OuterLeaf.prob).sum <
    (binomLe k_cur (k_cur - k_next) : ℝ) * (c / β) ^ k_next := by
  classical
  have hFtop : F ∈ fTop V ℋ 𝒢_rem k_next A :=
    (Finset.mem_sdiff.1 (Finset.mem_filter.1 hF).1).1
  have hk_lt_F : k_next < F.card := (Finset.mem_filter.1 hFtop).2
  have hFkA : F ∈ kAStar V ℋ 𝒢_rem A := (Finset.mem_filter.1 hFtop).1
  have hFℋA : F ∈ thinRemHyp ℋ A := (Finset.mem_filter.1 hFkA).1
  have hρ'0 : 0 < thinNextDensity ρ γ := thinNextDensity_pos hρ0 hρ1 hγ0 hγ1
  have hρ'1 : thinNextDensity ρ γ < 1 := thinNextDensity_lt_one hρ0 hρ1 hγ0 hγ1
  have hβ0 : 0 < β := hc0.trans hcβ
  let ℬ : Finset (Finset α) := F.powerset.filter (fun J => J ⊂ F ∧ k_next ≤ J.card)
  have hℬne : ℬ.Nonempty := by
    have hFne : F.Nonempty := Finset.card_pos.1 (by omega)
    rcases hFne with ⟨u, hu⟩
    refine ⟨F.erase u, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.erase_subset u F),
      Finset.erase_ssubset hu, ?_⟩⟩
    rw [Finset.card_erase_of_mem hu]
    omega
  have hcov :
      ∀ ℓ ∈ T.leaves,
        (Disjoint F ℓ.D ∧ ∀ F' ∈ ℓ.ℋ, F' ⊆ F \ ℓ.C → k_next < F'.card) →
        ∃ J ∈ ℬ, Disjoint J ℓ.D ∧ J \ ℓ.C ∈ indepSets ℓ.V ℓ.ℋ := by
    intro ℓ hℓ ⟨hdisjFD, hmin⟩
    rcases T.edge_descends ℓ hℓ F hFℋA hdisjFD with ⟨F', hF'ℋ, hF'sub⟩
    have hF'card : k_next < F'.card := hmin F' hF'ℋ hF'sub
    have hF'ne : F'.Nonempty := Finset.card_pos.1 (by omega)
    rcases hF'ne with ⟨u, huF'⟩
    let J := (F'.erase u) ∪ (F ∩ ℓ.C)
    have hJF : J ⊆ F :=
      Finset.union_subset ((Finset.erase_subset u F').trans (hF'sub.trans Finset.sdiff_subset))
        Finset.inter_subset_left
    have huF : u ∈ F := (Finset.mem_sdiff.1 (hF'sub huF')).1
    have huC : u ∉ ℓ.C := (Finset.mem_sdiff.1 (hF'sub huF')).2
    have huJ : u ∉ J := by
      simp only [J, Finset.mem_union, Finset.mem_erase, Finset.mem_inter, not_or, not_and]
      exact ⟨fun h _ => h rfl, fun _ hC => huC hC⟩
    have hJss : J ⊂ F := Finset.ssubset_iff_of_subset hJF |>.2 ⟨u, huF, huJ⟩
    have hJcard : k_next ≤ J.card := by
      have h1 : (F'.erase u).card ≤ J.card := Finset.card_le_card Finset.subset_union_left
      rw [Finset.card_erase_of_mem huF'] at h1
      omega
    have hJ_sdiff_C : J \ ℓ.C = F'.erase u := by
      have hF'disjC : Disjoint F' ℓ.C :=
        Finset.disjoint_of_subset_left hF'sub Finset.sdiff_disjoint
      ext x
      simp only [J, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hx1, hx2⟩ | ⟨_, hxC⟩, hxnC⟩
        · exact ⟨hx1, hx2⟩
        · exact (hxnC hxC).elim
      · rintro ⟨hxu, hxF'⟩
        exact ⟨Or.inl ⟨hxu, hxF'⟩, fun hxC => Finset.disjoint_left.1 hF'disjC hxF' hxC⟩
    have hJind : J \ ℓ.C ∈ indepSets ℓ.V ℓ.ℋ := by
      rw [hJ_sdiff_C, mem_indepSets]
      have hℓac : IsAntichainOn ℓ.V ℓ.ℋ := (T.leaf_inv ℓ hℓ).1
      refine ⟨(Finset.erase_subset u F').trans (hℓac.1 F' hF'ℋ).2, fun E hE hEsub => ?_⟩
      have hEF' : E = F' := hℓac.2 E hE F' hF'ℋ (hEsub.trans (Finset.erase_subset u F'))
      rw [hEF'] at hEsub
      exact (Finset.notMem_erase u F') (hEsub huF')
    exact ⟨J, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hJF, hJss, hJcard⟩,
      Finset.disjoint_of_subset_left hJF hdisjFD, hJind⟩
  have hunion :
      ((T.leaves.filter (fun ℓ =>
        decide (Disjoint F ℓ.D ∧ ∀ F' ∈ ℓ.ℋ, F' ⊆ F \ ℓ.C → k_next < F'.card))).map
          OuterLeaf.prob).sum ≤
      ∑ J ∈ ℬ, ((T.leaves.filter (fun ℓ =>
        decide (Disjoint J ℓ.D ∧ J \ ℓ.C ∈ indepSets ℓ.V ℓ.ℋ))).map OuterLeaf.prob).sum :=
    list_filter_sum_le_finset_sum T.leaves ℬ _ _ (fun ℓ hℓ => (T.prob_pos ℓ hℓ).le) hcov
  have hsum_lt :
      ∑ J ∈ ℬ, ((T.leaves.filter (fun ℓ =>
        decide (Disjoint J ℓ.D ∧ J \ ℓ.C ∈ indepSets ℓ.V ℓ.ℋ))).map OuterLeaf.prob).sum <
      ∑ _J ∈ ℬ, (c / β) ^ k_next := by
    refine Finset.sum_lt_sum_of_nonempty hℬne fun J hJℬ => ?_
    rcases (Finset.mem_filter.1 hJℬ).2 with ⟨hJss, hJcard⟩
    rcases uniform_c_badness hℋ hA hF hJss hJcard with ⟨hJind, hJbad⟩
    have hJne : J.Nonempty := Finset.card_pos.1 (by omega)
    have hcontr := outerTree_survival_contraction T hρ'0 hρ'1 hc0 hcβ hβ1 hJind hJne hJbad
    have hcβ_pos : 0 ≤ c / β := (div_pos hc0 hβ0).le
    have hcβ_le1 : c / β ≤ 1 := (div_le_one hβ0).2 hcβ.le
    exact lt_of_lt_of_le hcontr (pow_le_pow_of_le_one hcβ_pos hcβ_le1 hJcard)
  have hℬcard : ℬ.card ≤ binomLe k_cur (k_cur - k_next) := by
    have hinj : ℬ.card ≤ (F.powerset.filter (fun S => S.card ≤ F.card - k_next)).card := by
      refine Finset.card_le_card_of_injOn (fun J => F \ J) ?_ ?_
      · intro J hJℬ
        rcases Finset.mem_filter.1 hJℬ with ⟨hJpow, _, hJcard⟩
        have hJF : J ⊆ F := Finset.mem_powerset.1 hJpow
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.sdiff_subset, ?_⟩
        dsimp only
        have hsum : (F \ J).card + J.card = F.card := Finset.card_sdiff_add_card_eq_card hJF
        omega
      · intro J₁ hJ₁ J₂ hJ₂ heq
        have h1 : J₁ ⊆ F := Finset.mem_powerset.1 (Finset.mem_filter.1 hJ₁).1
        have h2 : J₂ ⊆ F := Finset.mem_powerset.1 (Finset.mem_filter.1 hJ₂).1
        have h := congrArg (F \ ·) heq
        simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using h
    rw [card_powerset_filter_le] at hinj
    exact hinj.trans (binomLe_mono hFcard (Nat.sub_le_sub_right hFcard k_next))
  have hsum_const : ∑ _J ∈ ℬ, (c / β) ^ k_next = (ℬ.card : ℝ) * (c / β) ^ k_next := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_le_real : (ℬ.card : ℝ) ≤ (binomLe k_cur (k_cur - k_next) : ℝ) := by
    exact_mod_cast hℬcard
  have hpow_nonneg : 0 ≤ (c / β) ^ k_next := pow_nonneg (div_pos hc0 hβ0).le k_next
  calc ((T.leaves.filter (fun ℓ =>
          decide (Disjoint F ℓ.D ∧ ∀ F' ∈ ℓ.ℋ, F' ⊆ F \ ℓ.C → k_next < F'.card))).map
          OuterLeaf.prob).sum
      ≤ ∑ J ∈ ℬ, ((T.leaves.filter (fun ℓ =>
          decide (Disjoint J ℓ.D ∧ J \ ℓ.C ∈ indepSets ℓ.V ℓ.ℋ))).map OuterLeaf.prob).sum :=
        hunion
    _ < ∑ _J ∈ ℬ, (c / β) ^ k_next := hsum_lt
    _ = (ℬ.card : ℝ) * (c / β) ^ k_next := hsum_const
    _ ≤ (binomLe k_cur (k_cur - k_next) : ℝ) * (c / β) ^ k_next :=
        mul_le_mul_of_nonneg_right hcard_le_real hpow_nonneg

end OuterTreeSection

end HypergraphSpanning1DensityUniversality
