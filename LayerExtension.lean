module

public import Defs
public import PreEmbedDefs
public import SmallEdge

/-!
# LayerExtension: Pair-Avoiding Admissible Layer Extension (Section 3.3, Lemma 3.7)

Formalizes the uncoloured single-lemma pair-avoiding admissible layer extension bound (Lemma 3.7):
- Section 1: Elementary counting helpers (injective extensions, pair-avoidance lower bound,
  prefix binomial sum, geometric sum, and union-sum helper).
- Section 2: Preimage 2-section root/unroot split and per-cover-edge incidence bounds
  (`r = 0`, `r = 1`, `2 ≤ r < v(F)`).
- Section 3: Double counting on the `r₀`-bounded extension hypergraph yielding
  `minCoverWeight V₀ ℒ q₂ ≥ ω^4 * m` at `q₂ = p₁ / (30 * r₀)`, and single-configuration
  failure bound `≤ exp(-ω^4 * m)` via `SmallEdge.smallEdge_exp_bound`.
- Section 4: Union bound over slices `j`, admissible pairs `(L, V_J)`, sizes `m ∈ [1, n]`,
  tuples `ψs`, and forbidden sets `(S, Y)` yielding `layerExtFailProb ≤ exp(-(1/4) ω^4)`.
-/

@[expose] public section

namespace HypergraphSpanning1DensityUniversality

open scoped BigOperators Classical

/-! ## Section 1: Elementary Counting & Combinatorial Helpers -/

section CountingHelpers

private lemma sum_le_sum_biUnion {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A : Finset α} {I : Finset β} {B : β → Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hsub : A ⊆ I.biUnion B) :
    ∑ x ∈ A, f x ≤ ∑ i ∈ I, ∑ x ∈ B i, f x := by
  have h1 : ∑ x ∈ A, f x ≤ ∑ x ∈ I.biUnion B, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hf x)
  have h2 : ∑ x ∈ I.biUnion B, f x ≤ ∑ i ∈ I, ∑ x ∈ B i, f x := by
    clear hsub h1 A
    induction I using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      calc ∑ x ∈ B a ∪ s.biUnion B, f x
          = (∑ x ∈ B a, f x) + ∑ x ∈ (s.biUnion B) \ B a, f x := by
            rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
        _ ≤ (∑ x ∈ B a, f x) + ∑ x ∈ s.biUnion B, f x :=
            add_le_add le_rfl
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hf x))
        _ ≤ (∑ x ∈ B a, f x) + ∑ i ∈ s, ∑ x ∈ B i, f x := add_le_add le_rfl ih
  exact h1.trans h2

/-- Number of functions `f : Fin r → Fin n` agreeing with `g` outside `A` and mapping `A`
injectively into `W` equals the falling factorial `(W.card)_{A.card}`. -/
private lemma card_inj_ext_eq {r n : ℕ} (A : Finset (Fin r)) (g : Fin r → Fin n)
    (W : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin r → Fin n)).filter fun f =>
      (∀ u ∉ A, f u = g u) ∧ (∀ u ∈ A, f u ∈ W) ∧ Set.InjOn f (A : Set (Fin r))).card =
      Nat.descFactorial W.card A.card := by
  induction A using Finset.induction_on generalizing g W with
  | empty =>
    have hfilt : ((Finset.univ : Finset (Fin r → Fin n)).filter fun f =>
        (∀ u ∉ (∅ : Finset (Fin r)), f u = g u) ∧
        (∀ u ∈ (∅ : Finset (Fin r)), f u ∈ W) ∧
        Set.InjOn f ((∅ : Finset (Fin r)) : Set (Fin r))) = {g} := by
      ext f
      simp [funext_iff]
    rw [hfilt, Finset.card_singleton, Finset.card_empty, Nat.descFactorial_zero]
  | @insert a A' ha ih =>
    let S := (Finset.univ : Finset (Fin r → Fin n)).filter fun f =>
      (∀ u ∉ insert a A', f u = g u) ∧ (∀ u ∈ insert a A', f u ∈ W) ∧
      Set.InjOn f ((insert a A' : Finset (Fin r)) : Set (Fin r))
    let F : Fin n → Finset (Fin r → Fin n) := fun x =>
      (Finset.univ : Finset (Fin r → Fin n)).filter fun f =>
        (∀ u ∉ A', f u = Function.update g a x u) ∧
        (∀ u ∈ A', f u ∈ W.erase x) ∧ Set.InjOn f (A' : Set (Fin r))
    have hpart : S = W.biUnion F := by
      ext f
      simp only [S, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨hout, hin, hinj⟩
        refine ⟨f a, hin a (Finset.mem_insert_self a A'), ?_, ?_, ?_⟩
        · intro u huA'
          by_cases hua : u = a
          · subst hua; simp [Function.update]
          · rw [Function.update_of_ne hua]
            exact hout u (by simp [hua, huA'])
        · intro u huA'
          refine Finset.mem_erase.2 ⟨?_, hin u (Finset.mem_insert_of_mem huA')⟩
          intro hfa
          exact ha (hinj (Finset.mem_insert_of_mem huA') (Finset.mem_insert_self a A') hfa ▸ huA')
        · exact hinj.mono (by simp)
      · rintro ⟨x, hxW, hout, hin, hinj⟩
        have hfa : f a = x := by simpa [Function.update] using hout a ha
        refine ⟨?_, ?_, ?_⟩
        · intro u hu
          have hua : u ≠ a := fun h => hu (h ▸ Finset.mem_insert_self a A')
          have huA' : u ∉ A' := fun h => hu (Finset.mem_insert_of_mem h)
          simpa [Function.update_of_ne hua] using hout u huA'
        · intro u hu
          rcases Finset.mem_insert.1 hu with rfl | huA'
          · rwa [hfa]
          · exact Finset.erase_subset x W (hin u huA')
        · intro u hu v hv hfv
          rcases Finset.mem_insert.1 hu with rfl | huA' <;>
            rcases Finset.mem_insert.1 hv with rfl | hvA'
          · rfl
          · exfalso
            have hvne : f v ≠ x := (Finset.mem_erase.1 (hin v hvA')).1
            exact hvne (hfv.symm.trans hfa)
          · exfalso
            have hune : f u ≠ x := (Finset.mem_erase.1 (hin u huA')).1
            exact hune (hfv.trans hfa)
          · exact hinj huA' hvA' hfv
    have hdisj : Set.PairwiseDisjoint (W : Set (Fin n)) F := by
      intro x₁ _ x₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro f hf₁ hf₂
      have h1 : f a = x₁ := by simpa [Function.update] using (Finset.mem_filter.1 hf₁).2.1 a ha
      have h2 : f a = x₂ := by simpa [Function.update] using (Finset.mem_filter.1 hf₂).2.1 a ha
      exact hne (h1.symm.trans h2)
    change S.card = Nat.descFactorial W.card (insert a A').card
    rw [hpart, Finset.card_biUnion hdisj, Finset.card_insert_of_notMem ha]
    have hterm : ∀ x ∈ W, (F x).card = Nat.descFactorial (W.card - 1) A'.card := by
      intro x hxW
      rw [ih (Function.update g a x) (W.erase x), Finset.card_erase_of_mem hxW]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    cases hw : W.card with
    | zero =>
      simp [Nat.descFactorial_succ]
    | succ w =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.succ_descFactorial_succ]

/-- For fixed `u ≠ v` in `A` and a 2-element set `e`, the number of injective extensions
mapping `{f u, f v} = e` is at most `2 * (W.card - 2)_{A.card - 2}`. -/
private lemma card_inj_ext_hit_pair_le {r n : ℕ} {A : Finset (Fin r)} {g : Fin r → Fin n}
    {W : Finset (Fin n)} {u v : Fin r} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    {e : Finset (Fin n)} (he : e.card = 2) :
    ((Finset.univ : Finset (Fin r → Fin n)).filter fun f =>
      (∀ w ∉ A, f w = g w) ∧ (∀ w ∈ A, f w ∈ W) ∧ Set.InjOn f (A : Set (Fin r)) ∧
      ({f u, f v} : Finset (Fin n)) = e).card ≤
      2 * Nat.descFactorial (W.card - 2) (A.card - 2) := by
  rcases Finset.card_eq_two.1 he with ⟨x, y, hxy, rfl⟩
  by_cases hxyW : x ∈ W ∧ y ∈ W
  · rcases hxyW with ⟨hxW, hyW⟩
    let A' := (A.erase u).erase v
    have hA'_card : A'.card = A.card - 2 := by
      have hv' : v ∈ A.erase u := Finset.mem_erase.2 ⟨huv.symm, hv⟩
      rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu]
      omega
    let S_ord : Fin n → Fin n → Finset (Fin r → Fin n) := fun a b =>
      (Finset.univ : Finset (Fin r → Fin n)).filter fun f =>
        (∀ w ∉ A', f w = Function.update (Function.update g u a) v b w) ∧
        (∀ w ∈ A', f w ∈ (W.erase a).erase b) ∧ Set.InjOn f (A' : Set (Fin r))
    have hsub : ((Finset.univ : Finset (Fin r → Fin n)).filter fun f =>
        (∀ w ∉ A, f w = g w) ∧ (∀ w ∈ A, f w ∈ W) ∧ Set.InjOn f (A : Set (Fin r)) ∧
        ({f u, f v} : Finset (Fin n)) = {x, y}) ⊆ S_ord x y ∪ S_ord y x := by
      intro f hf
      rcases Finset.mem_filter.1 hf with ⟨_, hout, hin, hinj, hpair⟩
      have hmem : (f u = x ∧ f v = y) ∨ (f u = y ∧ f v = x) := by
        have hfu : f u ∈ ({x, y} : Finset (Fin n)) := by
          rw [← hpair]; exact Finset.mem_insert_self _ _
        have hfv : f v ∈ ({x, y} : Finset (Fin n)) := by
          rw [← hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hne : f u ≠ f v := fun h => huv (hinj hu hv h)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hfu hfv
        rcases hfu with rfl | rfl <;> rcases hfv with h2 | h2
        · exact absurd h2.symm hne
        · exact Or.inl ⟨rfl, h2⟩
        · exact Or.inr ⟨rfl, h2⟩
        · exact absurd h2.symm hne
      have hmk : ∀ a b, f u = a → f v = b → f ∈ S_ord a b := by
        intro a b hfu hfv
        simp only [S_ord, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, hinj.mono (by intro w hw; exact Finset.erase_subset _ _ (Finset.erase_subset _ _ hw))⟩
        · intro w hw
          by_cases hwv : w = v
          · subst hwv; simp [Function.update, hfv]
          · rw [Function.update_of_ne hwv]
            by_cases hwu : w = u
            · subst hwu; simp [Function.update, hfu]
            · rw [Function.update_of_ne hwu]
              have hwA : w ∉ A := by
                intro hwA
                exact hw (Finset.mem_erase.2 ⟨hwv, Finset.mem_erase.2 ⟨hwu, hwA⟩⟩)
              exact hout w hwA
        · intro w hw
          have hwv : w ≠ v := (Finset.mem_erase.1 hw).1
          have hw' := Finset.mem_erase.1 (Finset.mem_erase.1 hw).2
          have hwu : w ≠ u := hw'.1
          have hwA : w ∈ A := hw'.2
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hin w hwA⟩⟩
          · intro hfb; exact hwv (hinj hwA hv (hfb.trans hfv.symm))
          · intro hfa; exact hwu (hinj hwA hu (hfa.trans hfu.symm))
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Finset.mem_union_left _ (hmk x y h1 h2)
      · exact Finset.mem_union_right _ (hmk y x h1 h2)
    have hcard_ord : ∀ a b, a ≠ b → a ∈ W → b ∈ W →
        (S_ord a b).card = Nat.descFactorial (W.card - 2) (A.card - 2) := by
      intro a b hab haW hbW
      rw [card_inj_ext_eq A' _ ((W.erase a).erase b), hA'_card]
      have hb' : b ∈ W.erase a := Finset.mem_erase.2 ⟨hab.symm, hbW⟩
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem haW]
      rfl
    calc ((Finset.univ : Finset (Fin r → Fin n)).filter fun f =>
          (∀ w ∉ A, f w = g w) ∧ (∀ w ∈ A, f w ∈ W) ∧ Set.InjOn f (A : Set (Fin r)) ∧
          ({f u, f v} : Finset (Fin n)) = {x, y}).card
        ≤ (S_ord x y ∪ S_ord y x).card := Finset.card_le_card hsub
      _ ≤ (S_ord x y).card + (S_ord y x).card := Finset.card_union_le _ _
      _ = 2 * Nat.descFactorial (W.card - 2) (A.card - 2) := by
          rw [hcard_ord x y hxy hxW hyW, hcard_ord y x hxy.symm hyW hxW]
          ring
  · have hempty : ((Finset.univ : Finset (Fin r → Fin n)).filter fun f =>
        (∀ w ∉ A, f w = g w) ∧ (∀ w ∈ A, f w ∈ W) ∧ Set.InjOn f (A : Set (Fin r)) ∧
        ({f u, f v} : Finset (Fin n)) = {x, y}) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      rcases Finset.mem_filter.1 hf with ⟨_, _, hin, _, hpair⟩
      have hx : x ∈ W := by
        have : x ∈ ({f u, f v} : Finset (Fin n)) := by rw [hpair]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hin u hu
        · exact hin v hv
      have hy : y ∈ W := by
        have : y ∈ ({f u, f v} : Finset (Fin n)) := by
          rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hin u hu
        · exact hin v hv
      exact hxyW ⟨hx, hy⟩
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- Prefix binomial sum bound: for `1 ≤ M` and `B' ≤ M`, `binomLe M B' ≤ (M + 1) * M ^ B'`. -/
private lemma binomLe_le_succ_mul_pow {M B' : ℕ} (hM : 1 ≤ M) (hB' : B' ≤ M) :
    binomLe M B' ≤ (M + 1) * M ^ B' := by
  unfold binomLe
  calc ∑ b ∈ Finset.range (B' + 1), M.choose b
      ≤ ∑ _b ∈ Finset.range (B' + 1), M ^ B' := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hb' : b ≤ B' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
        calc M.choose b ≤ M ^ b := Nat.choose_le_pow M b
          _ ≤ M ^ B' := Nat.pow_le_pow_right hM hb'
    _ = (B' + 1) * M ^ B' := by simp
    _ ≤ (M + 1) * M ^ B' := Nat.mul_le_mul_right _ (by omega)

/-- Geometric series bound on `Icc 1 n`: for `0 < x ≤ 1 / 2`, `∑ m ∈ Icc 1 n, x ^ m ≤ 2 * x`. -/
private lemma geom_sum_Icc_le {n : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    ∑ m ∈ Finset.Icc 1 n, x ^ m ≤ 2 * x := by
  have hshift : ∑ m ∈ Finset.Icc 1 n, x ^ m = x * ∑ i ∈ Finset.range n, x ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      conv_lhs => rw [← Nat.sub_add_cancel hm.1, pow_succ']
  rw [hshift]
  have hgeom : (∑ i ∈ Finset.range n, x ^ i) * (1 - x) = 1 - x ^ n := by
    have h := geom_sum_mul x n
    linarith
  have h1x : 0 < 1 - x := by linarith
  have hsum_le : ∑ i ∈ Finset.range n, x ^ i ≤ 2 := by
    have hxpow : 0 ≤ x ^ n := pow_nonneg hx0.le n
    nlinarith
  nlinarith

/-- Lower bound on the number of pair-avoiding injective extensions for a fixed `g` on `V_J`. -/
private lemma card_avoid_pairs_ge
    {k n Δ r : ℕ} {ε' : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n)
    (hrK : r ≤ paramK k Δ ε')
    (j : Fin (paramS ε')) (V_J : Finset (Fin r))
    (g : Fin r → Fin n) (hg : Set.InjOn g (V_J : Set (Fin r)))
    (S : Finset (Fin n)) (Y : Finset (Finset (Fin n)))
    (hY2 : ∀ e ∈ Y, e.card = 2)
    (hS : (S.card : ℝ) ≤ (n : ℝ) / (2 * (paramS ε' : ℝ)))
    (hY : (Y.card : ℝ) ≤ (((paramK k Δ ε') ^ 2 * n : ℕ) : ℝ)) :
    let s := paramS ε'
    let V_new := (Finset.univ : Finset (Fin r)) \ V_J
    (1 / 2 : ℝ) * ((n : ℝ) / (8 * (s : ℝ))) ^ V_new.card ≤
      (((Finset.univ : Finset (Fin r → Fin n)).filter fun ψ' =>
        Function.Injective ψ' ∧
        (∀ u ∈ V_J, ψ' u = g u) ∧
        (∀ u : Fin r, u ∉ V_J → ψ' u ∈ partSlice n s j \ S) ∧
        (∀ u v : Fin r, u ∉ V_J → v ∉ V_J → u ≠ v →
          ({ψ' u, ψ' v} : Finset (Fin n)) ∉ Y)).card : ℝ) := by
  intro s V_new
  set K : ℕ := paramK k Δ ε'
  set W : Finset (Fin n) := (partSlice n s j \ S) \ V_J.image g
  set d : ℕ := V_new.card
  have hs20 : 20 ≤ s := paramS_ge hε0 hε1
  have hs_pos : 0 < s := by omega
  have hs_rpos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hK2 : 2 ≤ K := paramK_ge_two hk hΔ hε0 hε1
  have hK_r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hn24 : 24 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h64 : 64 * (s : ℝ) ^ 2 * (K : ℝ) ^ 4 ≤ (n : ℝ) := by
    have h1 : 64 * (s : ℝ) ^ 2 * (K : ℝ) ^ 4 ≤ (n : ℝ) ^ ε' :=
      paramOmega0_ge_64s2K4.trans (omega_ge_paramOmega0 hε0 hn)
    exact h1.trans (omega_le_n (by omega) (by linarith))
  have hdK : d ≤ K := by
    calc d ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_card Finset.sdiff_subset
      _ = r := by simp
      _ ≤ K := hrK
  have hW_ge : (n : ℝ) / (4 * (s : ℝ)) ≤ (W.card : ℝ) := by
    have hpart : n / s ≤ (partSlice n s j).card := card_partSlice_ge hs_pos j
    have hdiv : (n : ℝ) / (s : ℝ) - 1 ≤ ((n / s : ℕ) : ℝ) := by
      have hlt : n < s * (n / s + 1) := Nat.lt_mul_div_succ n hs_pos
      have hlt' : (n : ℝ) < (s : ℝ) * (((n / s : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hs_rpos]
      linarith only [hlt']
    have hcard_sdiff : (partSlice n s j).card ≤ W.card + S.card + (V_J.image g).card := by
      have h1 : (partSlice n s j).card ≤ (partSlice n s j \ S).card + S.card := by
        have h := Finset.card_sdiff_add_card_inter (partSlice n s j) S
        have hle : (partSlice n s j ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have h2 : (partSlice n s j \ S).card ≤ W.card + (V_J.image g).card := by
        have h : W.card + ((partSlice n s j \ S) ∩ V_J.image g).card = (partSlice n s j \ S).card :=
          Finset.card_sdiff_add_card_inter (partSlice n s j \ S) (V_J.image g)
        have hle : ((partSlice n s j \ S) ∩ V_J.image g).card ≤ (V_J.image g).card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      omega
    have himg : (V_J.image g).card ≤ K := by
      calc (V_J.image g).card ≤ V_J.card := Finset.card_image_le
        _ ≤ r := by simpa using Finset.card_le_univ V_J
        _ ≤ K := hrK
    have hcard_r : ((partSlice n s j).card : ℝ) ≤ (W.card : ℝ) + (S.card : ℝ) + (K : ℝ) := by
      have h1 : ((partSlice n s j).card : ℝ) ≤ (W.card : ℝ) + (S.card : ℝ) + ((V_J.image g).card : ℝ) := by
        exact_mod_cast hcard_sdiff
      have h2 : ((V_J.image g).card : ℝ) ≤ (K : ℝ) := by exact_mod_cast himg
      linarith only [h1, h2]
    have hpart_r : ((n / s : ℕ) : ℝ) ≤ ((partSlice n s j).card : ℝ) := by exact_mod_cast hpart
    have hK1 : (K : ℝ) + 1 ≤ (n : ℝ) / (4 * (s : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (s : ℝ))]
      have hK4 : (K : ℝ) ≤ (K : ℝ) ^ 4 := by
        have : (K : ℝ) ^ 1 ≤ (K : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith only [hK_r]) (by omega)
        simpa using this
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
      have hs2 : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith only [hs1]
      nlinarith only [h64, hK4, hK_r, hs1, hs2]
    have hhalf : (n : ℝ) / (s : ℝ) - (n : ℝ) / (2 * (s : ℝ)) = 2 * ((n : ℝ) / (4 * (s : ℝ))) := by
      field_simp [hs_rpos.ne']; ring
    linarith only [hdiv, hpart_r, hcard_r, hS, hK1, hhalf]
  have hK4_16 : (16 : ℝ) ≤ (K : ℝ) ^ 4 := by
    have : 2 ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left hK2 4
    exact_mod_cast this
  have hW_ge_5000 : (5000 : ℝ) ≤ (W.card : ℝ) := by
    have hs20r : (20 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs20
    have h1 : (5000 : ℝ) ≤ (n : ℝ) / (4 * (s : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (s : ℝ))]
      nlinarith only [h64, hK4_16, hs20r]
    linarith only [h1, hW_ge]
  have hW_ge2 : 2 ≤ W.card := by
    have : (2 : ℝ) ≤ (W.card : ℝ) := by linarith only [hW_ge_5000]
    exact_mod_cast this
  -- Rewrite the good set in terms of `V_new` and `W`
  let Good := (Finset.univ : Finset (Fin r → Fin n)).filter fun ψ' =>
    Function.Injective ψ' ∧
    (∀ u ∈ V_J, ψ' u = g u) ∧
    (∀ u : Fin r, u ∉ V_J → ψ' u ∈ partSlice n s j \ S) ∧
    (∀ u v : Fin r, u ∉ V_J → v ∉ V_J → u ≠ v →
      ({ψ' u, ψ' v} : Finset (Fin n)) ∉ Y)
  let All := (Finset.univ : Finset (Fin r → Fin n)).filter fun ψ' =>
    (∀ u ∉ V_new, ψ' u = g u) ∧
    (∀ u ∈ V_new, ψ' u ∈ W) ∧
    Set.InjOn ψ' (V_new : Set (Fin r))
  let Bad := All.filter fun ψ' =>
    ∃ u ∈ V_new, ∃ v ∈ V_new, u < v ∧ ({ψ' u, ψ' v} : Finset (Fin n)) ∈ Y
  have hGood_eq : Good = All \ Bad := by
    ext ψ'
    simp only [Good, All, Bad, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hinj, hVJ, hnew, hYav⟩
      have hout : ∀ u ∉ V_new, ψ' u = g u := fun u hu =>
        hVJ u (by by_contra h; exact hu (Finset.mem_sdiff.2 ⟨Finset.mem_univ u, h⟩))
      have hinW : ∀ u ∈ V_new, ψ' u ∈ W := by
        intro u hu
        have huJ : u ∉ V_J := (Finset.mem_sdiff.1 hu).2
        refine Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 (hnew u huJ), ?_⟩
        intro him
        rcases Finset.mem_image.1 him with ⟨v, hvJ, hgv⟩
        have : ψ' u = ψ' v := hgv.symm.trans (hVJ v hvJ).symm
        exact huJ (hinj this ▸ hvJ)
      refine ⟨⟨hout, hinW, hinj.injOn⟩, ?_⟩
      rintro ⟨_, u, hu, v, hv, huv, hmemY⟩
      exact hYav u v (Finset.mem_sdiff.1 hu).2 (Finset.mem_sdiff.1 hv).2 (ne_of_lt huv) hmemY
    · rintro ⟨⟨hout, hinW, hinj_new⟩, hnoBad⟩
      have hVJ : ∀ u ∈ V_J, ψ' u = g u := fun u huJ =>
        hout u (fun h => (Finset.mem_sdiff.1 h).2 huJ)
      have hnew : ∀ u : Fin r, u ∉ V_J → ψ' u ∈ partSlice n s j \ S := fun u huJ =>
        (Finset.mem_sdiff.1 (hinW u (Finset.mem_sdiff.2 ⟨Finset.mem_univ u, huJ⟩))).1
      have hinj : Function.Injective ψ' := by
        intro u v huv
        by_cases huJ : u ∈ V_J <;> by_cases hvJ : v ∈ V_J
        · exact hg huJ hvJ (by rw [← hVJ u huJ, ← hVJ v hvJ, huv])
        · exfalso
          have h1 : ψ' v ∉ V_J.image g :=
            (Finset.mem_sdiff.1 (hinW v (Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hvJ⟩))).2
          exact h1 (Finset.mem_image.2 ⟨u, huJ, (hVJ u huJ).symm.trans huv⟩)
        · exfalso
          have h1 : ψ' u ∉ V_J.image g :=
            (Finset.mem_sdiff.1 (hinW u (Finset.mem_sdiff.2 ⟨Finset.mem_univ u, huJ⟩))).2
          exact h1 (Finset.mem_image.2 ⟨v, hvJ, (hVJ v hvJ).symm.trans huv.symm⟩)
        · exact hinj_new (Finset.mem_sdiff.2 ⟨Finset.mem_univ u, huJ⟩)
            (Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hvJ⟩) huv
      refine ⟨hinj, hVJ, fun u huJ => Finset.mem_sdiff.1 (hnew u huJ), ?_⟩
      intro u v huJ hvJ huv hmemY
      apply hnoBad
      refine ⟨⟨hout, hinW, hinj_new⟩, ?_⟩
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact ⟨u, Finset.mem_sdiff.2 ⟨Finset.mem_univ u, huJ⟩,
          v, Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hvJ⟩, hlt, hmemY⟩
      · rw [Finset.pair_comm] at hmemY
        exact ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hvJ⟩,
          u, Finset.mem_sdiff.2 ⟨Finset.mem_univ u, huJ⟩, hgt, hmemY⟩
  have hAll_card : All.card = Nat.descFactorial W.card d := card_inj_ext_eq V_new g W
  have hBad_le : 2 * (Bad.card : ℝ) ≤ (All.card : ℝ) := by
    by_cases hd2 : d < 2
    · have hBad_empty : Bad = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ψ' hψ'
        rcases (Finset.mem_filter.1 hψ').2 with ⟨u, hu, v, hv, huv, _⟩
        have h2 : 2 ≤ V_new.card :=
          Finset.one_lt_card.2 ⟨u, hu, v, hv, ne_of_lt huv⟩
        omega
      rw [hBad_empty, Finset.card_empty]
      simp
    · push Not at hd2
      let P_lt := (V_new ×ˢ V_new).filter fun p => p.1 < p.2
      have hP_card : 2 * P_lt.card = d * (d - 1) := by
        let P_gt := (V_new ×ˢ V_new).filter fun p => p.2 < p.1
        have hswap : P_gt.card = P_lt.card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro p hp
            simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at hp ⊢
            exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
          · intro p₁ _ p₂ _ h
            exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          · intro q hq
            simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at hq ⊢
            exact ⟨(q.2, q.1), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
        have hunion : P_lt ∪ P_gt = V_new.offDiag := by
          ext ⟨u, v⟩
          simp only [P_lt, P_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
            Finset.mem_offDiag]
          constructor
          · rintro (⟨⟨hu, hv⟩, hlt⟩ | ⟨⟨hu, hv⟩, hgt⟩)
            · exact ⟨hu, hv, ne_of_lt hlt⟩
            · exact ⟨hu, hv, ne_of_gt hgt⟩
          · rintro ⟨hu, hv, hne⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨⟨hu, hv⟩, hlt⟩
            · exact Or.inr ⟨⟨hu, hv⟩, hgt⟩
        have hdisj : Disjoint P_lt P_gt := by
          rw [Finset.disjoint_left]
          intro p h1 h2
          have := (Finset.mem_filter.1 h1).2
          have := (Finset.mem_filter.1 h2).2
          exact lt_asymm ‹_› ‹_›
        have hoff : V_new.offDiag.card = d * (d - 1) := by
          rw [Finset.offDiag_card]
          change d * d - d = d * (d - 1)
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        rw [← hoff, ← hunion, Finset.card_union_of_disjoint hdisj, hswap]
        ring
      have hBad_sub : Bad ⊆ (P_lt ×ˢ Y).biUnion fun pe =>
          (Finset.univ : Finset (Fin r → Fin n)).filter fun ψ' =>
            (∀ w ∉ V_new, ψ' w = g w) ∧ (∀ w ∈ V_new, ψ' w ∈ W) ∧
            Set.InjOn ψ' (V_new : Set (Fin r)) ∧
            ({ψ' pe.1.1, ψ' pe.1.2} : Finset (Fin n)) = pe.2 := by
        intro ψ' hψ'
        rcases Finset.mem_filter.1 hψ' with ⟨hAll, u, hu, v, hv, huv, hmemY⟩
        rcases Finset.mem_filter.1 hAll with ⟨_, hout, hin, hinj⟩
        refine Finset.mem_biUnion.2 ⟨((u, v), {ψ' u, ψ' v}), ?_, ?_⟩
        · exact Finset.mem_product.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, huv⟩, hmemY⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hout, hin, hinj, rfl⟩
      have hBad_nat : Bad.card ≤ d * (d - 1) * Y.card * Nat.descFactorial (W.card - 2) (d - 2) := by
        calc Bad.card
            ≤ ∑ pe ∈ P_lt ×ˢ Y,
                ((Finset.univ : Finset (Fin r → Fin n)).filter fun ψ' =>
                  (∀ w ∉ V_new, ψ' w = g w) ∧ (∀ w ∈ V_new, ψ' w ∈ W) ∧
                  Set.InjOn ψ' (V_new : Set (Fin r)) ∧
                  ({ψ' pe.1.1, ψ' pe.1.2} : Finset (Fin n)) = pe.2).card :=
              (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
          _ ≤ ∑ _pe ∈ P_lt ×ˢ Y, (2 * Nat.descFactorial (W.card - 2) (d - 2)) := by
              refine Finset.sum_le_sum fun pe hpe => ?_
              rcases Finset.mem_product.1 hpe with ⟨hp, he⟩
              rcases Finset.mem_filter.1 hp with ⟨hp', hlt⟩
              rcases Finset.mem_product.1 hp' with ⟨hu, hv⟩
              exact card_inj_ext_hit_pair_le hu hv (ne_of_lt hlt) (hY2 pe.2 he)
          _ = (P_lt.card * Y.card) * (2 * Nat.descFactorial (W.card - 2) (d - 2)) := by
              simp [Finset.card_product]
          _ = (2 * P_lt.card) * Y.card * Nat.descFactorial (W.card - 2) (d - 2) := by ring
          _ = d * (d - 1) * Y.card * Nat.descFactorial (W.card - 2) (d - 2) := by rw [hP_card]
      have hdesc : Nat.descFactorial W.card d =
          W.card * (W.card - 1) * Nat.descFactorial (W.card - 2) (d - 2) := by
        have hw : W.card = (W.card - 2) + 2 := (Nat.sub_add_cancel hW_ge2).symm
        have hd : d = (d - 2) + 2 := (Nat.sub_add_cancel hd2).symm
        conv_lhs => rw [hw, hd]
        rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
        have h1 : W.card - 2 + 1 = W.card - 1 := by omega
        have h2 : W.card - 1 + 1 = W.card := by omega
        rw [h1, h2]
        ring
      have hBad_r : (Bad.card : ℝ) ≤
          (d : ℝ) * ((d - 1 : ℕ) : ℝ) * (Y.card : ℝ) *
            (Nat.descFactorial (W.card - 2) (d - 2) : ℝ) := by exact_mod_cast hBad_nat
      have hAll_r : (All.card : ℝ) =
          (W.card : ℝ) * ((W.card - 1 : ℕ) : ℝ) *
            (Nat.descFactorial (W.card - 2) (d - 2) : ℝ) := by
        rw [hAll_card, hdesc]; push_cast; ring
      have hW1_ge : (n : ℝ) / (8 * (s : ℝ)) ≤ ((W.card - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ W.card), Nat.cast_one]
        have h1 : (1 : ℝ) ≤ (n : ℝ) / (8 * (s : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
          have hs2 : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith only [hs1]
          nlinarith only [h64, hK4_16, hs1, hs2]
        have hq : (n : ℝ) / (4 * (s : ℝ)) = 2 * ((n : ℝ) / (8 * (s : ℝ))) := by ring
        linarith only [hW_ge, h1, hq]
      have hWW : (n : ℝ) ^ 2 / (32 * (s : ℝ) ^ 2) ≤ (W.card : ℝ) * ((W.card - 1 : ℕ) : ℝ) := by
        calc (n : ℝ) ^ 2 / (32 * (s : ℝ) ^ 2)
            = ((n : ℝ) / (4 * (s : ℝ))) * ((n : ℝ) / (8 * (s : ℝ))) := by ring
          _ ≤ (W.card : ℝ) * ((W.card - 1 : ℕ) : ℝ) :=
              mul_le_mul hW_ge hW1_ge (by positivity) (by positivity)
      have hcoeff : 2 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) * (Y.card : ℝ) ≤
          (W.card : ℝ) * ((W.card - 1 : ℕ) : ℝ) := by
        have hd_r : (d : ℝ) ≤ (K : ℝ) := by exact_mod_cast hdK
        have hd1_r : ((d - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
          have : d - 1 ≤ K := by omega
          exact_mod_cast this
        have hY_r : (Y.card : ℝ) ≤ (K : ℝ) ^ 2 * (n : ℝ) := by
          simpa [Nat.cast_mul, Nat.cast_pow] using hY
        have hnum : 2 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) * (Y.card : ℝ) ≤ 2 * (K : ℝ) ^ 4 * (n : ℝ) := by
          have h1 : (d : ℝ) * ((d - 1 : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
            calc (d : ℝ) * ((d - 1 : ℕ) : ℝ) ≤ (K : ℝ) * (K : ℝ) :=
                  mul_le_mul hd_r hd1_r (Nat.cast_nonneg _) (by positivity)
              _ = (K : ℝ) ^ 2 := by ring
          calc 2 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) * (Y.card : ℝ)
              = 2 * ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) * (Y.card : ℝ) := by ring
            _ ≤ 2 * ((K : ℝ) ^ 2) * ((K : ℝ) ^ 2 * (n : ℝ)) := by
                have h2 : 2 * ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) ≤ 2 * (K : ℝ) ^ 2 := by linarith only [h1]
                exact mul_le_mul h2 hY_r (Nat.cast_nonneg _) (by positivity)
            _ = 2 * (K : ℝ) ^ 4 * (n : ℝ) := by ring
        have h2 : 2 * (K : ℝ) ^ 4 * (n : ℝ) ≤ (n : ℝ) ^ 2 / (32 * (s : ℝ) ^ 2) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 32 * (s : ℝ) ^ 2)]
          calc 2 * (K : ℝ) ^ 4 * (n : ℝ) * (32 * (s : ℝ) ^ 2)
              = (64 * (s : ℝ) ^ 2 * (K : ℝ) ^ 4) * (n : ℝ) := by ring
            _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right h64 hn_pos.le
            _ = (n : ℝ) ^ 2 := by ring
        linarith only [hnum, h2, hWW]
      rw [hAll_r]
      have hdf_nonneg : (0 : ℝ) ≤ (Nat.descFactorial (W.card - 2) (d - 2) : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_right hcoeff hdf_nonneg
      linarith only [hBad_r, hmul]
  have hGood_ge_half : (1 / 2 : ℝ) * (All.card : ℝ) ≤ (Good.card : ℝ) := by
    have hcard_sub : Good.card + Bad.card = All.card := by
      rw [hGood_eq]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hcard_r : (Good.card : ℝ) + (Bad.card : ℝ) = (All.card : ℝ) := by exact_mod_cast hcard_sub
    linarith only [hBad_le, hcard_r]
  have hK_le_n8s : (K : ℝ) ≤ (n : ℝ) / (8 * (s : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hK4 : (K : ℝ) ≤ (K : ℝ) ^ 4 := by
      have : (K : ℝ) ^ 1 ≤ (K : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith only [hK_r]) (by omega)
      simpa using this
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
    have hs2 : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith only [hs1]
    nlinarith only [h64, hK4, hK_r, hs1, hs2]
  have hAll_ge_pow : ((n : ℝ) / (8 * (s : ℝ))) ^ d ≤ (All.card : ℝ) := by
    rw [hAll_card, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    calc ((n : ℝ) / (8 * (s : ℝ))) ^ d
        = ∏ _i ∈ Finset.range d, ((n : ℝ) / (8 * (s : ℝ))) := by
            rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range d, ((W.card - i : ℕ) : ℝ) := by
          gcongr with i hi
          have hi_lt : i < d := Finset.mem_range.1 hi
          have h2 : (i : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_trans hi_lt.le hdK)
          have hq : (n : ℝ) / (4 * (s : ℝ)) = 2 * ((n : ℝ) / (8 * (s : ℝ))) := by ring
          have hiW : i ≤ W.card := by
            have h3 : (i : ℝ) ≤ (W.card : ℝ) := by linarith only [h2, hK_le_n8s, hW_ge, hq]
            exact_mod_cast h3
          rw [Nat.cast_sub hiW]
          linarith only [h2, hK_le_n8s, hW_ge, hq]
  exact (mul_le_mul_of_nonneg_left hAll_ge_pow (by norm_num)).trans hGood_ge_half

end CountingHelpers

/-! ## Section 2: Preimage Root/Unroot Split & Per-Cover-Edge Incidence Bounds -/

section IncidenceBounds

/-- Any 2-section walk in `F₀` starting from `v ∈ V_J` uses only edges of `F_root`. -/
private lemma twoSecReach_root_of_mem {r : ℕ}
    {F₀ : Finset (Finset (Fin r))} {V_J : Finset (Fin r)}
    {v w : Fin r} (hv : v ∈ V_J) (hreach : TwoSecReach F₀ v w) :
    TwoSecReach (F₀.filter fun e => ∃ u ∈ e, ∃ v₀ ∈ V_J, TwoSecReach F₀ v₀ u) v w := by
  induction hreach with
  | refl => exact twoSecReach_refl _ v
  | @tail x y hvx hxy ih =>
    rcases hxy with ⟨e, heF₀, hxe, hye⟩
    have he_root : e ∈ F₀.filter fun e => ∃ u ∈ e, ∃ v₀ ∈ V_J, TwoSecReach F₀ v₀ u :=
      Finset.mem_filter.2 ⟨heF₀, x, hxe, v, hv, hvx⟩
    exact Relation.ReflTransGen.tail ih ⟨e, he_root, hxe, hye⟩

/-- Root/unroot 2-section decomposition of a preimage `F₀ ⊆ L.edges \ inducedEdges L V_J`
meeting `V_J`: combining `NoHardExt` on the rooted part with `IsLegal` on the unrooted part
gives `ω^(7 |F₀|) ≤ n^(|V(F₀) \ V_J|) * p₁^(|F₀|)`. -/
private lemma preimage_split_easy_bound
    {k n K r : ℕ} {ε' p₁ : ℝ}
    (hn1 : 1 ≤ n) (hε0 : 0 < ε') (hp₁ : 0 ≤ p₁)
    {L : UniformHypergraph k (Fin r)} {V_J : Finset (Fin r)}
    (hadm : IsAdmissiblePair k n K ε' p₁ L V_J)
    {F₀ : Finset (Finset (Fin r))}
    (hF₀_sub : F₀ ⊆ L.edges \ inducedEdges L V_J)
    (hmeet : (edgeVerts F₀ ∩ V_J).Nonempty) :
    ((n : ℝ) ^ ε') ^ (7 * F₀.card) ≤
      (n : ℝ) ^ ((edgeVerts F₀) \ V_J).card * p₁ ^ F₀.card := by
  set ω : ℝ := (n : ℝ) ^ ε'
  have hω1 : (1 : ℝ) ≤ ω := Real.one_le_rpow (by exact_mod_cast hn1) hε0.le
  have hn_r1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  let F_root := F₀.filter fun e => ∃ u ∈ e, ∃ v₀ ∈ V_J, TwoSecReach F₀ v₀ u
  let F_unroot := F₀ \ F_root
  have hF_disj : Disjoint F_root F_unroot := disjoint_sdiff_self_right
  have hF_union : F_root ∪ F_unroot = F₀ := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hF_card : F_root.card + F_unroot.card = F₀.card := by
    rw [← Finset.card_union_of_disjoint hF_disj, hF_union]
  have hV_disj : Disjoint (edgeVerts F_root) (edgeVerts F_unroot) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases mem_edgeVerts.1 hw1 with ⟨e₁, he₁, hwe₁⟩
    rcases mem_edgeVerts.1 hw2 with ⟨e₂, he₂, hwe₂⟩
    rcases Finset.mem_filter.1 he₁ with ⟨he₁F₀, u, hue₁, v₀, hv₀, hreach⟩
    have hvw : TwoSecReach F₀ v₀ w :=
      Relation.ReflTransGen.tail hreach ⟨e₁, he₁F₀, hue₁, hwe₁⟩
    have he₂_root : e₂ ∈ F_root :=
      Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 he₂).1, w, hwe₂, v₀, hv₀, hvw⟩
    exact (Finset.mem_sdiff.1 he₂).2 he₂_root
  have hV_unroot_disj_VJ : Disjoint (edgeVerts F_unroot) V_J := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases mem_edgeVerts.1 hw1 with ⟨e, he, hwe⟩
    have he_root : e ∈ F_root :=
      Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 he).1, w, hwe, w, hw2, twoSecReach_refl F₀ w⟩
    exact (Finset.mem_sdiff.1 he).2 he_root
  have hV_split : (edgeVerts F₀) \ V_J = (edgeVerts F_root \ V_J) ∪ edgeVerts F_unroot := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_union, mem_edgeVerts]
    constructor
    · rintro ⟨⟨e, heF₀, hwe⟩, hwJ⟩
      by_cases her : e ∈ F_root
      · exact Or.inl ⟨⟨e, her, hwe⟩, hwJ⟩
      · exact Or.inr ⟨e, Finset.mem_sdiff.2 ⟨heF₀, her⟩, hwe⟩
    · rintro (⟨⟨e, her, hwe⟩, hwJ⟩ | ⟨e, heu, hwe⟩)
      · exact ⟨⟨e, (Finset.mem_filter.1 her).1, hwe⟩, hwJ⟩
      · refine ⟨⟨e, (Finset.mem_sdiff.1 heu).1, hwe⟩, ?_⟩
        intro hwJ
        exact Finset.disjoint_left.1 hV_unroot_disj_VJ (mem_edgeVerts.2 ⟨e, heu, hwe⟩) hwJ
  have hV_card : ((edgeVerts F_root) \ V_J).card + (edgeVerts F_unroot).card =
      ((edgeVerts F₀) \ V_J).card := by
    rw [hV_split, Finset.card_union_of_disjoint (hV_disj.mono_left Finset.sdiff_subset)]
  have hroot_ne : F_root.Nonempty := by
    rcases hmeet with ⟨v, hv⟩
    rcases Finset.mem_inter.1 hv with ⟨hvF, hvJ⟩
    rcases mem_edgeVerts.1 hvF with ⟨e, heF₀, hve⟩
    exact ⟨e, Finset.mem_filter.2 ⟨heF₀, v, hve, v, hvJ, twoSecReach_refl F₀ v⟩⟩
  have hroot_ext : IsExtension L.edges V_J F_root := by
    refine ⟨?_, hroot_ne, ?_, ?_⟩
    · exact (Finset.filter_subset _ _).trans (hF₀_sub.trans Finset.sdiff_subset)
    · intro e he hesub
      have he_sdiff : e ∈ L.edges \ inducedEdges L V_J :=
        hF₀_sub (Finset.mem_filter.1 he).1
      rcases Finset.mem_sdiff.1 he_sdiff with ⟨heL, hneind⟩
      exact hneind (mem_inducedEdges.2 ⟨heL, hesub⟩)
    · intro w hw
      rcases mem_edgeVerts.1 hw with ⟨e, he, hwe⟩
      rcases Finset.mem_filter.1 he with ⟨heF₀, u, hue, v₀, hv₀, hreach⟩
      have hvw : TwoSecReach F₀ v₀ w :=
        Relation.ReflTransGen.tail hreach ⟨e, heF₀, hue, hwe⟩
      exact ⟨v₀, hv₀, twoSecReach_root_of_mem hv₀ hvw⟩
  have hroot_bd : ω ^ (7 * F_root.card) ≤
      (n : ℝ) ^ ((edgeVerts F_root) \ V_J).card * p₁ ^ F_root.card :=
    hadm.2.2.2.2.2.2 F_root hroot_ext
  have hunroot_bd : ω ^ (7 * F_unroot.card) ≤
      (n : ℝ) ^ (edgeVerts F_unroot).card * p₁ ^ F_unroot.card := by
    by_cases hne : F_unroot.Nonempty
    · have hsubL : F_unroot ⊆ L.edges :=
        Finset.sdiff_subset.trans (hF₀_sub.trans Finset.sdiff_subset)
      have hleg := hadm.2.2.1 F_unroot hsubL hne
      have hω78 : ω ^ (7 * F_unroot.card) ≤ ω ^ (8 * F_unroot.card) :=
        pow_le_pow_right₀ hω1 (by omega)
      calc ω ^ (7 * F_unroot.card)
          = ω ^ (7 * F_unroot.card) * 1 := (mul_one _).symm
        _ ≤ ω ^ (8 * F_unroot.card) * (n : ℝ) :=
            mul_le_mul hω78 hn_r1 (by norm_num) (by positivity)
        _ ≤ (n : ℝ) ^ (edgeVerts F_unroot).card * p₁ ^ F_unroot.card := hleg
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      simp [edgeVerts]
  calc ω ^ (7 * F₀.card)
      = ω ^ (7 * F_root.card) * ω ^ (7 * F_unroot.card) := by
          rw [← pow_add, ← Nat.mul_add, hF_card]
    _ ≤ ((n : ℝ) ^ ((edgeVerts F_root) \ V_J).card * p₁ ^ F_root.card) *
          ((n : ℝ) ^ (edgeVerts F_unroot).card * p₁ ^ F_unroot.card) :=
        mul_le_mul hroot_bd hunroot_bd (by positivity) (by positivity)
    _ = (n : ℝ) ^ ((edgeVerts F₀) \ V_J).card * p₁ ^ F₀.card := by
        rw [← hV_card, ← hF_card, pow_add, pow_add]
        ring

/-- Cardinality of functions `f : Fin r → Fin n` fixed to `c` outside `B` is `n ^ B.card`. -/
private lemma card_fun_eq_outside {r n : ℕ} (B : Finset (Fin r)) (c : Fin n) :
    ((Finset.univ : Finset (Fin r → Fin n)).filter fun f => ∀ u ∉ B, f u = c).card =
      n ^ B.card := by
  have hbij : ((Finset.univ : Finset (Fin r → Fin n)).filter fun f => ∀ u ∉ B, f u = c).card =
      (Finset.univ : Finset (B → Fin n)).card := by
    refine Finset.card_bij (fun f _ u => f u.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ hf₁ f₂ hf₂ heq
      funext u
      by_cases hu : u ∈ B
      · exact congrFun heq ⟨u, hu⟩
      · rw [(Finset.mem_filter.1 hf₁).2 u hu, (Finset.mem_filter.1 hf₂).2 u hu]
    · intro h _
      refine ⟨fun u => if hu : u ∈ B then h ⟨u, hu⟩ else c, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro u hu
        simp [hu]
      · funext ⟨u, hu⟩
        simp [hu]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

/-- For a fixed `g` on `V_J`, the number of injective extensions `ψ'` whose new edges cover `F`
is at most `r ^ |U_rem| * n ^ (|V_new| - |U_rem|)`, where `U_rem = edgeVerts F \ V_J.image g`. -/
private lemma card_ext_fixed_alpha_le {r n : ℕ} (hn_pos : 0 < n)
    (V_J : Finset (Fin r)) (g : Fin r → Fin n)
    (E_new : Finset (Finset (Fin r))) (F : Finset (Finset (Fin n))) :
    let V_new := (Finset.univ : Finset (Fin r)) \ V_J
    let U_rem := edgeVerts F \ V_J.image g
    ((Finset.univ : Finset (Fin r → Fin n)).filter fun ψ' =>
      Function.Injective ψ' ∧ (∀ u ∈ V_J, ψ' u = g u) ∧
      F ⊆ E_new.image (Finset.image ψ')).card ≤
      r ^ U_rem.card * n ^ (V_new.card - U_rem.card) := by
  intro V_new U_rem
  let S := (Finset.univ : Finset (Fin r → Fin n)).filter fun ψ' =>
    Function.Injective ψ' ∧ (∀ u ∈ V_J, ψ' u = g u) ∧
    F ⊆ E_new.image (Finset.image ψ')
  let Pre := (Finset.univ : Finset (U_rem → Fin r)).filter fun pre =>
    Function.Injective pre ∧ ∀ x : U_rem, pre x ∈ V_new
  let Rest : (U_rem → Fin r) → Finset (Fin r → Fin n) := fun pre =>
    (Finset.univ : Finset (Fin r → Fin n)).filter fun rest =>
      ∀ u ∉ V_new \ Finset.univ.image pre, rest u = ⟨0, hn_pos⟩
  have hpre_ex : ∀ ψ' ∈ S, ∀ x : U_rem, ∃ u ∈ V_new, ψ' u = x.1 := by
    intro ψ' hψ' x
    rcases Finset.mem_filter.1 hψ' with ⟨_, _, hVJ, hFsub⟩
    rcases Finset.mem_sdiff.1 x.2 with ⟨hxV, hxnotJ⟩
    rcases mem_edgeVerts.1 hxV with ⟨e', he'F, hxe'⟩
    rcases Finset.mem_image.1 (hFsub he'F) with ⟨e, _, rfl⟩
    rcases Finset.mem_image.1 hxe' with ⟨u, _, hψu⟩
    refine ⟨u, Finset.mem_sdiff.2 ⟨Finset.mem_univ u, ?_⟩, hψu⟩
    intro huJ
    exact hxnotJ (Finset.mem_image.2 ⟨u, huJ, (hVJ u huJ).symm.trans hψu⟩)
  let encode : { ψ' // ψ' ∈ S } → Σ _ : (U_rem → Fin r), (Fin r → Fin n) := fun ψ' =>
    let pre : U_rem → Fin r := fun x => Classical.choose (hpre_ex ψ'.1 ψ'.2 x)
    let rest : Fin r → Fin n := fun u =>
      if u ∈ V_new \ Finset.univ.image pre then ψ'.1 u else ⟨0, hn_pos⟩
    ⟨pre, rest⟩
  have hmaps : Set.MapsTo encode (S.attach : Set { ψ' // ψ' ∈ S }) (Pre.sigma Rest : Set _) := by
    intro ⟨ψ', hψ'⟩ _
    simp only [Finset.mem_coe, Finset.mem_sigma, encode]
    set pre : U_rem → Fin r := fun x => Classical.choose (hpre_ex ψ' hψ' x)
    have hpre_spec : ∀ x : U_rem, pre x ∈ V_new ∧ ψ' (pre x) = x.1 :=
      fun x => Classical.choose_spec (hpre_ex ψ' hψ' x)
    refine ⟨?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun x => (hpre_spec x).1⟩
      intro x₁ x₂ heq
      apply Subtype.ext
      rw [← (hpre_spec x₁).2, ← (hpre_spec x₂).2, heq]
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u hu => ?_⟩
      exact ite_eq_right hu
  have hinj : Set.InjOn encode (S.attach : Set { ψ' // ψ' ∈ S }) := by
    intro ⟨ψ₁, hψ₁⟩ _ ⟨ψ₂, hψ₂⟩ _ heq
    apply Subtype.ext
    dsimp only
    have hpre1_spec : ∀ x : U_rem,
        Classical.choose (hpre_ex ψ₁ hψ₁ x) ∈ V_new ∧ ψ₁ (Classical.choose (hpre_ex ψ₁ hψ₁ x)) = x.1 :=
      fun x => Classical.choose_spec (hpre_ex ψ₁ hψ₁ x)
    have hpre2_spec : ∀ x : U_rem,
        Classical.choose (hpre_ex ψ₂ hψ₂ x) ∈ V_new ∧ ψ₂ (Classical.choose (hpre_ex ψ₂ hψ₂ x)) = x.1 :=
      fun x => Classical.choose_spec (hpre_ex ψ₂ hψ₂ x)
    have hpre_eq : (fun x : U_rem => Classical.choose (hpre_ex ψ₁ hψ₁ x)) =
        (fun x : U_rem => Classical.choose (hpre_ex ψ₂ hψ₂ x)) :=
      congrArg Sigma.fst heq
    have hrest_eq : (fun u =>
          if u ∈ V_new \ Finset.univ.image (fun x : U_rem => Classical.choose (hpre_ex ψ₁ hψ₁ x))
          then ψ₁ u else ⟨0, hn_pos⟩) =
        (fun u =>
          if u ∈ V_new \ Finset.univ.image (fun x : U_rem => Classical.choose (hpre_ex ψ₂ hψ₂ x))
          then ψ₂ u else ⟨0, hn_pos⟩) := by
      have h2 := eq_of_heq (Sigma.mk.inj_iff.1 heq).2
      exact h2
    funext u
    by_cases huJ : u ∈ V_J
    · rw [(Finset.mem_filter.1 hψ₁).2.2.1 u huJ, (Finset.mem_filter.1 hψ₂).2.2.1 u huJ]
    · have hu_new : u ∈ V_new := Finset.mem_sdiff.2 ⟨Finset.mem_univ u, huJ⟩
      by_cases huim : u ∈ Finset.univ.image (fun x : U_rem => Classical.choose (hpre_ex ψ₁ hψ₁ x))
      · rcases Finset.mem_image.1 huim with ⟨x, _, rfl⟩
        have h1 : ψ₁ (Classical.choose (hpre_ex ψ₁ hψ₁ x)) = x.1 := (hpre1_spec x).2
        have h2 : ψ₂ (Classical.choose (hpre_ex ψ₁ hψ₁ x)) = x.1 := by
          rw [congrFun hpre_eq x]; exact (hpre2_spec x).2
        exact h1.trans h2.symm
      · have hmem1 : u ∈ V_new \ Finset.univ.image (fun x : U_rem => Classical.choose (hpre_ex ψ₁ hψ₁ x)) :=
          Finset.mem_sdiff.2 ⟨hu_new, huim⟩
        have hmem2 : u ∈ V_new \ Finset.univ.image (fun x : U_rem => Classical.choose (hpre_ex ψ₂ hψ₂ x)) := by
          rwa [← hpre_eq]
        have hru := congrFun hrest_eq u
        rw [ite_eq_left hmem1, ite_eq_left hmem2] at hru
        exact hru
  have hcard_le : S.card ≤ (Pre.sigma Rest).card := by
    have h := Finset.card_le_card_of_injOn encode hmaps hinj
    simpa [Finset.card_attach] using h
  have hsigma : (Pre.sigma Rest).card = Pre.card * n ^ (V_new.card - U_rem.card) := by
    rw [Finset.card_sigma]
    have hterm : ∀ pre ∈ Pre, (Rest pre).card = n ^ (V_new.card - U_rem.card) := by
      intro pre hpre
      rcases Finset.mem_filter.1 hpre with ⟨_, hinj_pre, hsub_pre⟩
      rw [card_fun_eq_outside]
      have hsub : Finset.univ.image pre ⊆ V_new := by
        intro u hu
        rcases Finset.mem_image.1 hu with ⟨x, _, rfl⟩
        exact hsub_pre x
      have himg_card : (Finset.univ.image pre).card = U_rem.card := by
        rw [Finset.card_image_of_injective _ hinj_pre, Finset.card_univ, Fintype.card_coe]
      rw [Finset.card_sdiff_of_subset hsub, himg_card]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hPre_le : Pre.card ≤ r ^ U_rem.card := by
    calc Pre.card ≤ (Finset.univ : Finset (U_rem → Fin r)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = r ^ U_rem.card := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  calc S.card ≤ (Pre.sigma Rest).card := hcard_le
    _ = Pre.card * n ^ (V_new.card - U_rem.card) := hsigma
    _ ≤ r ^ U_rem.card * n ^ (V_new.card - U_rem.card) := Nat.mul_le_mul_right _ hPre_le

/-- Per-cover-edge incidence bound: every nonempty `F` contained in some extension of `Φ_ext`
lies in at most `K^(K + 3) * n^d * p₁^(|F|) * ω^(-7 |F|)` extensions of `Φ_ext`. -/
private lemma cover_edge_incidence_bound
    {k n Δ r m : ℕ} {ε' p₁ : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n) (hp0 : 0 < p₁)
    (j : Fin (paramS ε'))
    (L : UniformHypergraph k (Fin r)) (V_J : Finset (Fin r))
    (hadm : IsAdmissiblePair k n (paramK k Δ ε') ε' p₁ L V_J)
    (hm_le : m ≤ n)
    (ψs : Fin m → (Fin r → Fin n))
    (hdeg1 : ∀ x : Fin n, (tupleDeg1 ψs (extBoundary L V_J) x : ℝ) ≤
      (((paramK k Δ ε') ^ 2 * m : ℕ) : ℝ) / (n : ℝ) + 1)
    (hdeg2 : ∀ x y : Fin n, x ≠ y → tupleDeg2 ψs (extBoundary L V_J) x y ≤ 1)
    (S : Finset (Fin n)) (Y : Finset (Finset (Fin n)))
    (F : Finset (Finset (Fin n))) (hF_ne : F.Nonempty)
    (hF_hit : ∃ p₀ : Fin m × (Fin r → Fin n),
      Function.Injective p₀.2 ∧
      (∀ u ∈ V_J, p₀.2 u = ψs p₀.1 u) ∧
      F ⊆ (L.edges \ inducedEdges L V_J).image (Finset.image p₀.2)) :
    let s := paramS ε'
    let K := paramK k Δ ε'
    let ω := (n : ℝ) ^ ε'
    let E_new := L.edges \ inducedEdges L V_J
    let d := ((Finset.univ : Finset (Fin r)) \ V_J).card
    let Φ_ext := (Finset.univ : Finset (Fin m × (Fin r → Fin n))).filter fun p =>
      Function.Injective p.2 ∧
      (∀ u ∈ V_J, p.2 u = ψs p.1 u) ∧
      (∀ u : Fin r, u ∉ V_J → p.2 u ∈ partSlice n s j \ S) ∧
      (∀ u v : Fin r, u ∉ V_J → v ∉ V_J → u ≠ v →
        ({p.2 u, p.2 v} : Finset (Fin n)) ∉ Y)
    ((Φ_ext.filter fun p => F ⊆ E_new.image (Finset.image p.2)).card : ℝ) *
        ω ^ (7 * F.card) ≤
      (K : ℝ) ^ (K + 3) * (n : ℝ) ^ d * p₁ ^ F.card := by
  intro s K ω E_new d Φ_ext
  set V_new : Finset (Fin r) := (Finset.univ : Finset (Fin r)) \ V_J
  set vF : ℕ := (edgeVerts F).card
  set t : ℕ := F.card
  have hn24 : 24 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hK2 : 2 ≤ K := paramK_ge_two hk hΔ hε0 hε1
  have hK_r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hrK : r ≤ K := hadm.2.1
  have hω1 : (1 : ℝ) ≤ ω := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hε0.le
  -- Preimage from witness `p₀` gives `vF ≤ r ≤ K` and legality `ω^(8 t) * n ≤ n^vF * p₁^t`
  have hpre_props : ∀ (α₀ : Fin m) (ψ₀ : Fin r → Fin n),
      Function.Injective ψ₀ →
      (∀ u ∈ V_J, ψ₀ u = ψs α₀ u) →
      F ⊆ E_new.image (Finset.image ψ₀) →
      let F₀ := E_new.filter fun e => e.image ψ₀ ∈ F
      F₀.card = t ∧ (edgeVerts F₀).card = vF ∧
      ((edgeVerts F₀) \ V_J).card = ((edgeVerts F) \ V_J.image (ψs α₀)).card ∧
      ((edgeVerts F₀) ∩ V_J).card = ((edgeVerts F) ∩ V_J.image (ψs α₀)).card := by
    intro α₀ ψ₀ hψ₀_inj hψ₀_VJ hF_sub F₀
    have himgF : F₀.image (Finset.image ψ₀) = F := by
      ext e'
      simp only [F₀, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨_, heF⟩, rfl⟩; exact heF
      · intro he'F
        rcases Finset.mem_image.1 (hF_sub he'F) with ⟨e, he_new, rfl⟩
        exact ⟨e, ⟨he_new, he'F⟩, rfl⟩
    have hF₀_card : F₀.card = t := by
      rw [show t = F.card from rfl, ← himgF,
        Finset.card_image_of_injective _ (Finset.image_injective hψ₀_inj)]
    have himgV : (edgeVerts F₀).image ψ₀ = edgeVerts F := by
      ext x
      simp only [Finset.mem_image, mem_edgeVerts, F₀, Finset.mem_filter]
      constructor
      · rintro ⟨u, ⟨e, ⟨_, heF⟩, hue⟩, rfl⟩
        exact ⟨e.image ψ₀, heF, Finset.mem_image_of_mem ψ₀ hue⟩
      · rintro ⟨e', he'F, hxe'⟩
        rcases Finset.mem_image.1 (hF_sub he'F) with ⟨e, he_new, rfl⟩
        rcases Finset.mem_image.1 hxe' with ⟨u, hue, rfl⟩
        exact ⟨u, ⟨e, ⟨he_new, he'F⟩, hue⟩, rfl⟩
    have hV_card : (edgeVerts F₀).card = vF := by
      rw [show vF = (edgeVerts F).card from rfl, ← himgV, Finset.card_image_of_injective _ hψ₀_inj]
    have himgVJ : V_J.image ψ₀ = V_J.image (ψs α₀) := by
      ext x; simp only [Finset.mem_image]
      constructor <;> rintro ⟨u, hu, rfl⟩
      · exact ⟨u, hu, (hψ₀_VJ u hu).symm⟩
      · exact ⟨u, hu, hψ₀_VJ u hu⟩
    have hsdiff_eq : ((edgeVerts F₀) \ V_J).image ψ₀ = (edgeVerts F) \ V_J.image (ψs α₀) := by
      rw [← himgV, ← himgVJ]
      ext x
      simp only [Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
        exact ⟨⟨u, hu1, rfl⟩, fun ⟨v, hv, heq⟩ => hu2 (hψ₀_inj heq ▸ hv)⟩
      · rintro ⟨⟨u, hu1, rfl⟩, hnot⟩
        exact ⟨u, ⟨hu1, fun hu2 => hnot ⟨u, hu2, rfl⟩⟩, rfl⟩
    have hinter_eq : ((edgeVerts F₀) ∩ V_J).image ψ₀ = (edgeVerts F) ∩ V_J.image (ψs α₀) := by
      rw [← himgV, ← himgVJ]
      ext x
      simp only [Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
        exact ⟨⟨u, hu1, rfl⟩, ⟨u, hu2, rfl⟩⟩
      · rintro ⟨⟨u, hu1, rfl⟩, ⟨v, hv, heq⟩⟩
        exact ⟨u, ⟨hu1, hψ₀_inj heq ▸ hv⟩, rfl⟩
    refine ⟨hF₀_card, hV_card, ?_, ?_⟩
    · rw [← hsdiff_eq, Finset.card_image_of_injective _ hψ₀_inj]
    · rw [← hinter_eq, Finset.card_image_of_injective _ hψ₀_inj]
  have hvF_le_r : vF ≤ r := by
    rcases hF_hit with ⟨⟨α₀, ψ₀⟩, hψ₀_inj, hψ₀_VJ, hF_sub⟩
    have hp := hpre_props α₀ ψ₀ hψ₀_inj hψ₀_VJ hF_sub
    rw [← hp.2.1]
    simpa using Finset.card_le_univ (edgeVerts (E_new.filter fun e => e.image ψ₀ ∈ F))
  have hvF_le_K : vF ≤ K := hvF_le_r.trans hrK
  have hlegal_F : ω ^ (8 * t) * (n : ℝ) ≤ (n : ℝ) ^ vF * p₁ ^ t := by
    rcases hF_hit with ⟨⟨α₀, ψ₀⟩, hψ₀_inj, hψ₀_VJ, hF_sub⟩
    let F₀ := E_new.filter fun e => e.image ψ₀ ∈ F
    have hp := hpre_props α₀ ψ₀ hψ₀_inj hψ₀_VJ hF_sub
    have hF₀_sub : F₀ ⊆ L.edges := (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have hF₀_ne : F₀.Nonempty := Finset.card_pos.1 (by rw [hp.1]; exact Finset.card_pos.2 hF_ne)
    have hleg := hadm.2.2.1 F₀ hF₀_sub hF₀_ne
    rw [hp.1, hp.2.1] at hleg
    exact hleg
  -- Structural properties of any `p ∈ Φ_ext` covering `F`
  have hhit_props : ∀ p ∈ Φ_ext, F ⊆ E_new.image (Finset.image p.2) →
      (edgeVerts F ∩ V_J.image (ψs p.1) ⊆ (extBoundary L V_J).image (ψs p.1)) ∧
      (edgeVerts F ∩ V_J.image (ψs p.1)).card < vF ∧
      ((edgeVerts F) \ V_J.image (ψs p.1)).card ≤ d := by
    intro p hp hF_sub
    rcases Finset.mem_filter.1 hp with ⟨_, hinj, hVJ, _, _⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_inter.1 hx with ⟨hxV, hxJ⟩
      rcases mem_edgeVerts.1 hxV with ⟨e', he'F, hxe'⟩
      rcases Finset.mem_image.1 (hF_sub he'F) with ⟨e, he_new, rfl⟩
      rcases Finset.mem_image.1 hxe' with ⟨w, hwe, hψw⟩
      rcases Finset.mem_image.1 hxJ with ⟨u, huJ, hψu⟩
      have hwu : w = u := hinj (hψw.trans (hψu.symm.trans (hVJ u huJ).symm))
      subst hwu
      rcases Finset.mem_sdiff.1 he_new with ⟨heL, hneind⟩
      exact Finset.mem_image.2 ⟨w, mem_relBoundary.2 ⟨huJ, e, heL, hneind, hwe⟩, hψu⟩
    · rcases hF_ne with ⟨e', he'F⟩
      rcases Finset.mem_image.1 (hF_sub he'F) with ⟨e, he_new, rfl⟩
      rcases Finset.mem_sdiff.1 he_new with ⟨heL, hneind⟩
      have hnot_sub : ¬ e ⊆ V_J := fun hsub => hneind (mem_inducedEdges.2 ⟨heL, hsub⟩)
      rw [Finset.not_subset] at hnot_sub
      rcases hnot_sub with ⟨u, hue, huJ⟩
      have hssub : edgeVerts F ∩ V_J.image (ψs p.1) ⊂ edgeVerts F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_left, ?_⟩
        intro heq
        have hmem : p.2 u ∈ edgeVerts F :=
          mem_edgeVerts.2 ⟨e.image p.2, he'F, Finset.mem_image_of_mem p.2 hue⟩
        rw [← heq] at hmem
        rcases Finset.mem_image.1 (Finset.mem_inter.1 hmem).2 with ⟨v, hvJ, hψv⟩
        have huv : u = v := hinj (hψv.symm.trans (hVJ v hvJ).symm)
        exact huJ (huv ▸ hvJ)
      exact Finset.card_lt_card hssub
    · have hsub : (edgeVerts F) \ V_J.image (ψs p.1) ⊆ V_new.image p.2 := by
        intro x hx
        rcases Finset.mem_sdiff.1 hx with ⟨hxV, hxnotJ⟩
        rcases mem_edgeVerts.1 hxV with ⟨e', he'F, hxe'⟩
        rcases Finset.mem_image.1 (hF_sub he'F) with ⟨e, _, rfl⟩
        rcases Finset.mem_image.1 hxe' with ⟨u, _, rfl⟩
        refine Finset.mem_image.2 ⟨u, Finset.mem_sdiff.2 ⟨Finset.mem_univ u, ?_⟩, rfl⟩
        intro huJ
        exact hxnotJ (Finset.mem_image.2 ⟨u, huJ, (hVJ u huJ).symm⟩)
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
  -- Partition by `b = (edgeVerts F ∩ V_J.image (ψs p.1)).card ∈ Finset.range vF`
  let Slice : ℕ → Finset (Fin m × (Fin r → Fin n)) := fun b =>
    Φ_ext.filter fun p =>
      F ⊆ E_new.image (Finset.image p.2) ∧ (edgeVerts F ∩ V_J.image (ψs p.1)).card = b
  have hpart : (Φ_ext.filter fun p => F ⊆ E_new.image (Finset.image p.2)) =
      (Finset.range vF).biUnion Slice := by
    ext p
    simp only [Slice, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hp, hFsub⟩
      exact ⟨(edgeVerts F ∩ V_J.image (ψs p.1)).card, (hhit_props p hp hFsub).2.1, hp, hFsub, rfl⟩
    · rintro ⟨_, _, hp, hFsub, _⟩
      exact ⟨hp, hFsub⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.range vF) : Set ℕ) Slice := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    exact hne ((Finset.mem_filter.1 h1).2.2.symm.trans (Finset.mem_filter.1 h2).2.2)
  have hcard_sum : ((Φ_ext.filter fun p => F ⊆ E_new.image (Finset.image p.2)).card : ℝ) =
      ∑ b ∈ Finset.range vF, ((Slice b).card : ℝ) := by
    rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  -- Helper: bound `Slice b` by `(number of α's) * r^(vF - b) * n^(d - (vF - b))`
  have hSlice_le : ∀ b, ∀ A : Finset (Fin m),
      (∀ p ∈ Slice b, p.1 ∈ A) →
      (Slice b).card ≤ A.card * (r ^ (vF - b) * n ^ (d - (vF - b))) := by
    intro b A hA
    let A' := A.filter fun α => (edgeVerts F ∩ V_J.image (ψs α)).card = b
    have hsub' : Slice b ⊆ (A'.sigma fun α =>
        (Finset.univ : Finset (Fin r → Fin n)).filter fun ψ' =>
          Function.Injective ψ' ∧ (∀ u ∈ V_J, ψ' u = ψs α u) ∧
          F ⊆ E_new.image (Finset.image ψ')).image (fun q => (q.1, q.2)) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpΦ, hFsub, hb⟩
      rcases Finset.mem_filter.1 hpΦ with ⟨_, hinj, hVJ, _, _⟩
      refine Finset.mem_image.2 ⟨⟨p.1, p.2⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨hA p hp, hb⟩, ?_⟩, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hinj, hVJ, hFsub⟩
    calc (Slice b).card
        ≤ ((A'.sigma fun α =>
            (Finset.univ : Finset (Fin r → Fin n)).filter fun ψ' =>
              Function.Injective ψ' ∧ (∀ u ∈ V_J, ψ' u = ψs α u) ∧
              F ⊆ E_new.image (Finset.image ψ')).image (fun q => (q.1, q.2))).card :=
          Finset.card_le_card hsub'
      _ ≤ (A'.sigma fun α =>
            (Finset.univ : Finset (Fin r → Fin n)).filter fun ψ' =>
              Function.Injective ψ' ∧ (∀ u ∈ V_J, ψ' u = ψs α u) ∧
              F ⊆ E_new.image (Finset.image ψ')).card := Finset.card_image_le
      _ = ∑ α ∈ A',
            ((Finset.univ : Finset (Fin r → Fin n)).filter fun ψ' =>
              Function.Injective ψ' ∧ (∀ u ∈ V_J, ψ' u = ψs α u) ∧
              F ⊆ E_new.image (Finset.image ψ')).card := Finset.card_sigma _ _
      _ ≤ ∑ _α ∈ A', (r ^ (vF - b) * n ^ (d - (vF - b))) := by
          refine Finset.sum_le_sum fun α hα => ?_
          have hb : (edgeVerts F ∩ V_J.image (ψs α)).card = b := (Finset.mem_filter.1 hα).2
          have hsdiff_card : ((edgeVerts F) \ V_J.image (ψs α)).card = vF - b := by
            have h := Finset.card_sdiff_add_card_inter (edgeVerts F) (V_J.image (ψs α))
            omega
          have hle := card_ext_fixed_alpha_le hn_pos V_J (ψs α) E_new F
          simpa [hsdiff_card, d] using hle
      _ = A'.card * (r ^ (vF - b) * n ^ (d - (vF - b))) := by simp
      _ ≤ A.card * (r ^ (vF - b) * n ^ (d - (vF - b))) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
  -- Now bound each slice `b ∈ Finset.range vF`
  have hterm : ∀ b ∈ Finset.range vF,
      ((Slice b).card : ℝ) * ω ^ (7 * t) ≤
        (1 + if b = 1 then (K : ℝ) ^ 2 else 0) * (K : ℝ) ^ K * (n : ℝ) ^ d * p₁ ^ t := by
    intro b hb_mem
    have hb_lt : b < vF := Finset.mem_range.1 hb_mem
    by_cases hSne : (Slice b).Nonempty
    · rcases hSne with ⟨p₀, hp₀⟩
      rcases Finset.mem_filter.1 hp₀ with ⟨hp₀Φ, hFsub₀, hb₀⟩
      have hvFb_le_d : vF - b ≤ d := by
        have h1 := (hhit_props p₀ hp₀Φ hFsub₀).2.2
        have h2 := Finset.card_sdiff_add_card_inter (edgeVerts F) (V_J.image (ψs p₀.1))
        omega
      have hω78 : ω ^ (7 * t) ≤ ω ^ (8 * t) := pow_le_pow_right₀ hω1 (by omega)
      by_cases hb0 : b = 0
      · subst hb0
        have hS0 : (Slice 0).card ≤ m * (r ^ vF * n ^ (d - vF)) := by
          have := hSlice_le 0 Finset.univ (fun _ _ => Finset.mem_univ _)
          simpa using this
        have hr_le : (r : ℝ) ^ vF ≤ (K : ℝ) ^ K := by
          calc (r : ℝ) ^ vF ≤ (K : ℝ) ^ vF := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hrK) _
            _ ≤ (K : ℝ) ^ K := pow_le_pow_right₀ (by linarith only [hK_r]) hvF_le_K
        have hpow_d : (n : ℝ) ^ (d - vF) * (n : ℝ) ^ vF = (n : ℝ) ^ d := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : vF ≤ d)]
        have hmul_leg : (m : ℝ) * (n : ℝ) ^ (d - vF) * ω ^ (7 * t) ≤ (n : ℝ) ^ d * p₁ ^ t := by
          have hm_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le
          have h1 : (m : ℝ) * (n : ℝ) ^ (d - vF) * ω ^ (7 * t) ≤
              (ω ^ (8 * t) * (n : ℝ)) * (n : ℝ) ^ (d - vF) := by
            have hmn : (m : ℝ) * ω ^ (7 * t) ≤ (n : ℝ) * ω ^ (8 * t) :=
              mul_le_mul hm_r hω78 (by positivity) (by positivity)
            have := mul_le_mul_of_nonneg_right hmn (pow_nonneg hn_rpos.le (d - vF))
            linarith only [this]
          have h2 : (ω ^ (8 * t) * (n : ℝ)) * (n : ℝ) ^ (d - vF) ≤
              ((n : ℝ) ^ vF * p₁ ^ t) * (n : ℝ) ^ (d - vF) :=
            mul_le_mul_of_nonneg_right hlegal_F (pow_nonneg hn_rpos.le (d - vF))
          have h3 : ((n : ℝ) ^ vF * p₁ ^ t) * (n : ℝ) ^ (d - vF) = (n : ℝ) ^ d * p₁ ^ t := by
            calc ((n : ℝ) ^ vF * p₁ ^ t) * (n : ℝ) ^ (d - vF)
                = ((n : ℝ) ^ (d - vF) * (n : ℝ) ^ vF) * p₁ ^ t := by ring
              _ = (n : ℝ) ^ d * p₁ ^ t := by rw [hpow_d]
          linarith only [h1, h2, h3]
        have hS0_r : ((Slice 0).card : ℝ) ≤ (m : ℝ) * ((r : ℝ) ^ vF * (n : ℝ) ^ (d - vF)) := by
          exact_mod_cast hS0
        rw [ite_eq_right (by decide : (0 : ℕ) ≠ 1), add_zero, one_mul]
        calc ((Slice 0).card : ℝ) * ω ^ (7 * t)
            ≤ (r : ℝ) ^ vF * ((m : ℝ) * (n : ℝ) ^ (d - vF) * ω ^ (7 * t)) := by
              have := mul_le_mul_of_nonneg_right hS0_r (pow_nonneg (by positivity : (0 : ℝ) ≤ ω) (7 * t))
              linarith only [this]
          _ ≤ (K : ℝ) ^ K * ((n : ℝ) ^ d * p₁ ^ t) :=
              mul_le_mul hr_le hmul_leg (by positivity) (by positivity)
          _ = (K : ℝ) ^ K * (n : ℝ) ^ d * p₁ ^ t := by ring
      · by_cases hb1 : b = 1
        · subst hb1
          let A1 := (edgeVerts F).biUnion fun x =>
            (Finset.univ : Finset (Fin m)).filter fun α => x ∈ (extBoundary L V_J).image (ψs α)
          have hA1 : ∀ p ∈ Slice 1, p.1 ∈ A1 := by
            intro p hp
            rcases Finset.mem_filter.1 hp with ⟨hpΦ, hFsub, hb1'⟩
            have hne : (edgeVerts F ∩ V_J.image (ψs p.1)).Nonempty :=
              Finset.card_pos.1 (by omega)
            rcases hne with ⟨x, hx⟩
            have hxB := (hhit_props p hpΦ hFsub).1 hx
            exact Finset.mem_biUnion.2 ⟨x, (Finset.mem_inter.1 hx).1,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hxB⟩⟩
          have hA1_card : (A1.card : ℝ) ≤ (vF : ℝ) * ((K : ℝ) ^ 2 + 1) := by
            have h1 : A1.card ≤ ∑ x ∈ edgeVerts F, tupleDeg1 ψs (extBoundary L V_J) x :=
              Finset.card_biUnion_le
            have h2 : (A1.card : ℝ) ≤ ∑ x ∈ edgeVerts F, (tupleDeg1 ψs (extBoundary L V_J) x : ℝ) := by
              exact_mod_cast h1
            have h3 : ∑ x ∈ edgeVerts F, (tupleDeg1 ψs (extBoundary L V_J) x : ℝ) ≤
                ∑ _x ∈ edgeVerts F, ((K : ℝ) ^ 2 + 1) := by
              refine Finset.sum_le_sum fun x _ => ?_
              have hd1 := hdeg1 x
              have hfrac : (((K ^ 2 * m : ℕ) : ℝ) / (n : ℝ)) ≤ (K : ℝ) ^ 2 := by
                rw [div_le_iff₀ hn_rpos]
                push_cast
                have hm_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le
                exact mul_le_mul_of_nonneg_left hm_r (by positivity)
              linarith only [hd1, hfrac]
            have h4 : ∑ _x ∈ edgeVerts F, ((K : ℝ) ^ 2 + 1) = (vF : ℝ) * ((K : ℝ) ^ 2 + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
            linarith only [h2, h3, h4]
          have hS1 : ((Slice 1).card : ℝ) ≤
              (A1.card : ℝ) * ((r : ℝ) ^ (vF - 1) * (n : ℝ) ^ (d - (vF - 1))) := by
            exact_mod_cast hSlice_le 1 A1 hA1
          have hvr_le : (vF : ℝ) * (r : ℝ) ^ (vF - 1) ≤ (K : ℝ) ^ K := by
            have hvK : (vF : ℝ) ≤ (K : ℝ) := by exact_mod_cast hvF_le_K
            have hr1 : (r : ℝ) ^ (vF - 1) ≤ (K : ℝ) ^ (K - 1) := by
              calc (r : ℝ) ^ (vF - 1) ≤ (K : ℝ) ^ (vF - 1) :=
                    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hrK) _
                _ ≤ (K : ℝ) ^ (K - 1) :=
                    pow_le_pow_right₀ (by linarith only [hK_r]) (by omega)
            calc (vF : ℝ) * (r : ℝ) ^ (vF - 1)
                ≤ (K : ℝ) * (K : ℝ) ^ (K - 1) :=
                  mul_le_mul hvK hr1 (by positivity) (by positivity)
              _ = (K : ℝ) ^ K := by
                  rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ K)]
          have hmul_leg : (n : ℝ) ^ (d - (vF - 1)) * ω ^ (7 * t) ≤ (n : ℝ) ^ d * p₁ ^ t := by
            have hpow_d1 : (n : ℝ) ^ (d - (vF - 1)) * (n : ℝ) ^ vF = (n : ℝ) ^ d * (n : ℝ) := by
              rw [← pow_add, ← pow_succ]
              congr 1
              omega
            have h1 : ((n : ℝ) ^ (d - (vF - 1)) * ω ^ (7 * t)) * (n : ℝ) ≤
                ((n : ℝ) ^ d * p₁ ^ t) * (n : ℝ) := by
              calc ((n : ℝ) ^ (d - (vF - 1)) * ω ^ (7 * t)) * (n : ℝ)
                  ≤ (ω ^ (8 * t) * (n : ℝ)) * (n : ℝ) ^ (d - (vF - 1)) := by
                    have h := mul_le_mul_of_nonneg_right hω78 (mul_nonneg (pow_nonneg hn_rpos.le (d - (vF - 1))) hn_rpos.le)
                    linarith only [h]
                _ ≤ ((n : ℝ) ^ vF * p₁ ^ t) * (n : ℝ) ^ (d - (vF - 1)) :=
                    mul_le_mul_of_nonneg_right hlegal_F (pow_nonneg hn_rpos.le (d - (vF - 1)))
                _ = ((n : ℝ) ^ (d - (vF - 1)) * (n : ℝ) ^ vF) * p₁ ^ t := by ring
                _ = ((n : ℝ) ^ d * (n : ℝ)) * p₁ ^ t := by rw [hpow_d1]
                _ = ((n : ℝ) ^ d * p₁ ^ t) * (n : ℝ) := by ring
            exact le_of_mul_le_mul_right h1 hn_rpos
          rw [ite_eq_left rfl]
          calc ((Slice 1).card : ℝ) * ω ^ (7 * t)
              ≤ ((vF : ℝ) * ((K : ℝ) ^ 2 + 1)) * ((r : ℝ) ^ (vF - 1) * (n : ℝ) ^ (d - (vF - 1))) * ω ^ (7 * t) := by
                have hA1' := mul_le_mul_of_nonneg_right hA1_card
                  (mul_nonneg (pow_nonneg (Nat.cast_nonneg r) (vF - 1))
                    (pow_nonneg hn_rpos.le (d - (vF - 1))))
                exact mul_le_mul_of_nonneg_right (hS1.trans hA1') (by positivity)
            _ = (1 + (K : ℝ) ^ 2) * ((vF : ℝ) * (r : ℝ) ^ (vF - 1)) *
                  ((n : ℝ) ^ (d - (vF - 1)) * ω ^ (7 * t)) := by ring
            _ ≤ (1 + (K : ℝ) ^ 2) * (K : ℝ) ^ K * ((n : ℝ) ^ d * p₁ ^ t) := by
                have h1 : (1 + (K : ℝ) ^ 2) * ((vF : ℝ) * (r : ℝ) ^ (vF - 1)) ≤
                    (1 + (K : ℝ) ^ 2) * (K : ℝ) ^ K :=
                  mul_le_mul_of_nonneg_left hvr_le (by positivity)
                exact mul_le_mul h1 hmul_leg (by positivity) (by positivity)
            _ = (1 + (K : ℝ) ^ 2) * (K : ℝ) ^ K * (n : ℝ) ^ d * p₁ ^ t := by ring
        · -- Case `2 ≤ b < vF`
          have hb2 : 2 ≤ b := by omega
          let A2 := (edgeVerts F).offDiag.biUnion fun xy =>
            (Finset.univ : Finset (Fin m)).filter fun α =>
              xy.1 ∈ (extBoundary L V_J).image (ψs α) ∧ xy.2 ∈ (extBoundary L V_J).image (ψs α)
          have hA2 : ∀ p ∈ Slice b, p.1 ∈ A2 := by
            intro p hp
            rcases Finset.mem_filter.1 hp with ⟨hpΦ, hFsub, hb'⟩
            have hgt1 : 1 < (edgeVerts F ∩ V_J.image (ψs p.1)).card := by omega
            rcases Finset.one_lt_card.1 hgt1 with ⟨x, hx, y, hy, hxy⟩
            have hxB := (hhit_props p hpΦ hFsub).1 hx
            have hyB := (hhit_props p hpΦ hFsub).1 hy
            refine Finset.mem_biUnion.2 ⟨(x, y),
              Finset.mem_offDiag.2 ⟨(Finset.mem_inter.1 hx).1, (Finset.mem_inter.1 hy).1, hxy⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hxB, hyB⟩⟩
          have hA2_card : A2.card ≤ vF ^ 2 := by
            calc A2.card
                ≤ ∑ xy ∈ (edgeVerts F).offDiag,
                    tupleDeg2 ψs (extBoundary L V_J) xy.1 xy.2 := Finset.card_biUnion_le
              _ ≤ ∑ _xy ∈ (edgeVerts F).offDiag, 1 := by
                  refine Finset.sum_le_sum fun xy hxy => ?_
                  exact hdeg2 xy.1 xy.2 (Finset.mem_offDiag.1 hxy).2.2
              _ = (edgeVerts F).offDiag.card := by simp
              _ = vF * vF - vF := Finset.offDiag_card (edgeVerts F)
              _ ≤ vF ^ 2 := by rw [sq]; exact Nat.sub_le _ _
          have hS2 : ((Slice b).card : ℝ) ≤
              ((vF ^ 2 : ℕ) : ℝ) * ((r : ℝ) ^ (vF - b) * (n : ℝ) ^ (d - (vF - b))) := by
            have h1 := (hSlice_le b A2 hA2).trans (Nat.mul_le_mul_right _ hA2_card)
            exact_mod_cast h1
          have hv2r_le : ((vF ^ 2 : ℕ) : ℝ) * (r : ℝ) ^ (vF - b) ≤ (K : ℝ) ^ K := by
            have hv2 : ((vF ^ 2 : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
              have : vF ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hvF_le_K 2
              exact_mod_cast this
            have hrb : (r : ℝ) ^ (vF - b) ≤ (K : ℝ) ^ (K - 2) := by
              calc (r : ℝ) ^ (vF - b) ≤ (K : ℝ) ^ (vF - b) :=
                    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hrK) _
                _ ≤ (K : ℝ) ^ (K - 2) :=
                    pow_le_pow_right₀ (by linarith only [hK_r]) (by omega)
            calc ((vF ^ 2 : ℕ) : ℝ) * (r : ℝ) ^ (vF - b)
                ≤ (K : ℝ) ^ 2 * (K : ℝ) ^ (K - 2) :=
                  mul_le_mul hv2 hrb (by positivity) (by positivity)
              _ = (K : ℝ) ^ K := by
                  rw [← pow_add, Nat.add_sub_of_le hK2]
          -- Use `preimage_split_easy_bound` on witness `p₀`
          have heasy : ω ^ (7 * t) ≤ (n : ℝ) ^ (vF - b) * p₁ ^ t := by
            rcases Finset.mem_filter.1 hp₀Φ with ⟨_, hψ₀_inj, hψ₀_VJ, _, _⟩
            let F₀ := E_new.filter fun e => e.image p₀.2 ∈ F
            have hp := hpre_props p₀.1 p₀.2 hψ₀_inj hψ₀_VJ hFsub₀
            have hmeet : (edgeVerts F₀ ∩ V_J).Nonempty :=
              Finset.card_pos.1 (by rw [hp.2.2.2, hb₀]; omega)
            have hsdiff_b : ((edgeVerts F₀) \ V_J).card = vF - b := by
              rw [hp.2.2.1]
              have h := Finset.card_sdiff_add_card_inter (edgeVerts F) (V_J.image (ψs p₀.1))
              omega
            have hbd := preimage_split_easy_bound (by omega : 1 ≤ n) hε0 hp0.le hadm
              (Finset.filter_subset _ _) hmeet
            rw [hp.1, hsdiff_b] at hbd
            exact hbd
          have hmul_easy : (n : ℝ) ^ (d - (vF - b)) * ω ^ (7 * t) ≤ (n : ℝ) ^ d * p₁ ^ t := by
            have hpow_db : (n : ℝ) ^ (d - (vF - b)) * (n : ℝ) ^ (vF - b) = (n : ℝ) ^ d := by
              rw [← pow_add, Nat.sub_add_cancel hvFb_le_d]
            calc (n : ℝ) ^ (d - (vF - b)) * ω ^ (7 * t)
                ≤ (n : ℝ) ^ (d - (vF - b)) * ((n : ℝ) ^ (vF - b) * p₁ ^ t) :=
                  mul_le_mul_of_nonneg_left heasy (pow_nonneg hn_rpos.le _)
              _ = ((n : ℝ) ^ (d - (vF - b)) * (n : ℝ) ^ (vF - b)) * p₁ ^ t := by ring
              _ = (n : ℝ) ^ d * p₁ ^ t := by rw [hpow_db]
          rw [ite_eq_right hb1, add_zero, one_mul]
          calc ((Slice b).card : ℝ) * ω ^ (7 * t)
              ≤ (((vF ^ 2 : ℕ) : ℝ) * (r : ℝ) ^ (vF - b)) *
                  ((n : ℝ) ^ (d - (vF - b)) * ω ^ (7 * t)) := by
                have := mul_le_mul_of_nonneg_right hS2 (by positivity : (0 : ℝ) ≤ ω ^ (7 * t))
                linarith only [this]
            _ ≤ (K : ℝ) ^ K * ((n : ℝ) ^ d * p₁ ^ t) :=
                mul_le_mul hv2r_le hmul_easy (by positivity) (by positivity)
            _ = (K : ℝ) ^ K * (n : ℝ) ^ d * p₁ ^ t := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.1 hSne, Finset.card_empty]
      simp only [Nat.cast_zero, zero_mul]
      positivity
  -- Sum over `b ∈ Finset.range vF`
  have hcoeff_sum : ∑ b ∈ Finset.range vF, (1 + if b = 1 then (K : ℝ) ^ 2 else 0) ≤ (K : ℝ) ^ 3 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hite : ∑ b ∈ Finset.range vF, (if b = 1 then (K : ℝ) ^ 2 else 0) ≤ (K : ℝ) ^ 2 := by
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · positivity
    have hvK : (vF : ℝ) ≤ (K : ℝ) := by exact_mod_cast hvF_le_K
    have hK2_le : (K : ℝ) + (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := by
      have h1 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith only [hK_r]
      have h2 : 2 * (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := by
        have : (K : ℝ) ^ 3 = (K : ℝ) * (K : ℝ) ^ 2 := by ring
        nlinarith only [hK_r, this]
      linarith only [h1, h2]
    linarith only [hvK, hite, hK2_le]
  calc ((Φ_ext.filter fun p => F ⊆ E_new.image (Finset.image p.2)).card : ℝ) * ω ^ (7 * t)
      = (∑ b ∈ Finset.range vF, ((Slice b).card : ℝ)) * ω ^ (7 * t) := by rw [hcard_sum]
    _ = ∑ b ∈ Finset.range vF, ((Slice b).card : ℝ) * ω ^ (7 * t) := Finset.sum_mul _ _ _
    _ ≤ ∑ b ∈ Finset.range vF,
          (1 + if b = 1 then (K : ℝ) ^ 2 else 0) * (K : ℝ) ^ K * (n : ℝ) ^ d * p₁ ^ t :=
        Finset.sum_le_sum hterm
    _ = (∑ b ∈ Finset.range vF, (1 + if b = 1 then (K : ℝ) ^ 2 else 0)) *
          ((K : ℝ) ^ K * (n : ℝ) ^ d * p₁ ^ t) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (K : ℝ) ^ 3 * ((K : ℝ) ^ K * (n : ℝ) ^ d * p₁ ^ t) :=
        mul_le_mul_of_nonneg_right hcoeff_sum (by positivity)
    _ = (K : ℝ) ^ (K + 3) * (n : ℝ) ^ d * p₁ ^ t := by
        rw [pow_add]; ring

end IncidenceBounds

/-! ## Section 3: Single-Configuration Failure Bound -/

section SingleConfigBound

/-- Per-configuration failure bound: for any fixed admissible pair `(L, V_J)`, slice `j`,
size `m ∈ [1, n]`, degree-bounded `ψs`, and forbidden sets `(S, Y)`, the probability that no
pair-avoiding extension of `ψs` lands in `G₁` is at most `exp(-ω^4 * m)`. -/
private lemma single_config_fail_prob_le
    {k n Δ r m : ℕ} {ε' p₁ : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n) (hp0 : 0 < p₁) (hp1 : p₁ < 1)
    (j : Fin (paramS ε'))
    (L : UniformHypergraph k (Fin r)) (V_J : Finset (Fin r))
    (hadm : IsAdmissiblePair k n (paramK k Δ ε') ε' p₁ L V_J)
    (hm1 : 1 ≤ m) (hm_le : m ≤ n)
    (ψs : Fin m → (Fin r → Fin n))
    (hψ_inj : ∀ α : Fin m, Set.InjOn (ψs α) (V_J : Set (Fin r)))
    (hdeg1 : ∀ x : Fin n, (tupleDeg1 ψs (extBoundary L V_J) x : ℝ) ≤
      (((paramK k Δ ε') ^ 2 * m : ℕ) : ℝ) / (n : ℝ) + 1)
    (hdeg2 : ∀ x y : Fin n, x ≠ y → tupleDeg2 ψs (extBoundary L V_J) x y ≤ 1)
    (S : Finset (Fin n)) (Y : Finset (Finset (Fin n)))
    (hY2 : ∀ e ∈ Y, e.card = 2)
    (hS : (S.card : ℝ) ≤ (n : ℝ) / (2 * (paramS ε' : ℝ)))
    (hY : (Y.card : ℝ) ≤ (((paramK k Δ ε') ^ 2 * n : ℕ) : ℝ)) :
    let s := paramS ε'
    let ω := (n : ℝ) ^ ε'
    ∑ G₁ ∈ (completeEdgesFinset k n).powerset.filter (fun G₁ =>
        ¬ ∃ (α : Fin m) (ψ' : Fin r → Fin n),
          Function.Injective ψ' ∧
          (∀ u ∈ V_J, ψ' u = ψs α u) ∧
          (∀ u : Fin r, u ∉ V_J → ψ' u ∈ partSlice n s j \ S) ∧
          (∀ u v : Fin r, u ∉ V_J → v ∉ V_J → u ≠ v →
            ({ψ' u, ψ' v} : Finset (Fin n)) ∉ Y) ∧
          (∀ e ∈ L.edges \ inducedEdges L V_J, e.image ψ' ∈ G₁)),
      bernProb (completeEdgesFinset k n) p₁ G₁ ≤
      Real.exp (- ω ^ 4 * (m : ℝ)) := by
  intro s ω
  set K : ℕ := paramK k Δ ε'
  set V₀ : Finset (Finset (Fin n)) := completeEdgesFinset k n
  set E_new : Finset (Finset (Fin r)) := L.edges \ inducedEdges L V_J
  set r₀ : ℕ := E_new.card
  set V_new : Finset (Fin r) := (Finset.univ : Finset (Fin r)) \ V_J
  set d : ℕ := V_new.card
  have hs20 : 20 ≤ s := paramS_ge hε0 hε1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hK2 : 2 ≤ K := paramK_ge_two hk hΔ hε0 hε1
  have hrK : r ≤ K := hadm.2.1
  have hn24 : 24 ≤ n := le_trans (le_max_left _ _) hn
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hω_ge_O : paramOmega0 k Δ ε' ≤ ω := omega_ge_paramOmega0 hε0 hn
  have hω2 : 2 ≤ ω := omega_ge_two hε0 hε1 hn
  have hω_pos : 0 < ω := by linarith only [hω2]
  have hr₀_ge1 : 1 ≤ r₀ := by
    have hcard := Finset.card_sdiff_of_subset (inducedEdges_subset L V_J)
    have hlt := hadm.2.2.2.2.2.1
    rw [show r₀ = (L.edges \ inducedEdges L V_J).card from rfl, hcard]
    omega
  have hr₀_le : r₀ ≤ K.choose k := by
    have hsub : E_new ⊆ (Finset.univ : Finset (Fin r)).powersetCard k := by
      intro e he
      have heL : e ∈ L.edges := Finset.sdiff_subset he
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ e, L.edge_card e heL⟩
    calc r₀ ≤ ((Finset.univ : Finset (Fin r)).powersetCard k).card := Finset.card_le_card hsub
      _ = r.choose k := by simp
      _ ≤ K.choose k := Nat.choose_le_choose k hrK
  have h30r₀_le_ω : 30 * (r₀ : ℝ) ≤ ω := by
    have h1 : 32 * (k : ℝ) * (s : ℝ) * ((K.choose k : ℕ) : ℝ) ≤ ω :=
      paramOmega0_ge_32ksChoose.trans hω_ge_O
    have hr₀_r : (r₀ : ℝ) ≤ ((K.choose k : ℕ) : ℝ) := by exact_mod_cast hr₀_le
    have hks : (1 : ℝ) ≤ (k : ℝ) * (s : ℝ) := by
      have : 1 ≤ k * s := by nlinarith
      exact_mod_cast this
    have h32 : 30 * (r₀ : ℝ) ≤ 32 * (k : ℝ) * (s : ℝ) * ((K.choose k : ℕ) : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ ((K.choose k : ℕ) : ℝ) := Nat.cast_nonneg _
      have hmul : 30 * ((K.choose k : ℕ) : ℝ) ≤ 32 * ((k : ℝ) * (s : ℝ)) * ((K.choose k : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hks]) hnonneg
      linarith only [hr₀_r, hmul]
    linarith only [h1, h32]
  let Φ_ext : Finset (Fin m × (Fin r → Fin n)) :=
    (Finset.univ : Finset (Fin m × (Fin r → Fin n))).filter fun p =>
      Function.Injective p.2 ∧
      (∀ u ∈ V_J, p.2 u = ψs p.1 u) ∧
      (∀ u : Fin r, u ∉ V_J → p.2 u ∈ partSlice n s j \ S) ∧
      (∀ u v : Fin r, u ∉ V_J → v ∉ V_J → u ≠ v →
        ({p.2 u, p.2 v} : Finset (Fin n)) ∉ Y)
  let extEdgeSet : Fin m × (Fin r → Fin n) → Finset (Finset (Fin n)) :=
    fun p => E_new.image (Finset.image p.2)
  let ℒ : Finset (Finset (Finset (Fin n))) := Φ_ext.image extEdgeSet
  have hℒ_on : IsHypergraphOn V₀ ℒ := by
    intro E hE
    rcases Finset.mem_image.1 hE with ⟨p, hp, rfl⟩
    have hinj : Function.Injective p.2 := (Finset.mem_filter.1 hp).2.1
    refine ⟨?_, ?_⟩
    · exact (Finset.card_pos.1 (by omega : 0 < E_new.card)).image _
    · intro e' he'
      rcases Finset.mem_image.1 he' with ⟨e, he_new, rfl⟩
      rw [mem_completeEdgesFinset, Finset.card_image_of_injective _ hinj]
      exact L.edge_card e (Finset.sdiff_subset he_new)
  have hℒ_bd : ∀ E ∈ ℒ, E.card ≤ r₀ := by
    intro E hE
    rcases Finset.mem_image.1 hE with ⟨p, _, rfl⟩
    exact Finset.card_image_le
  -- Bad `G₁` sets are independent sets of `ℒ`
  have hfail_le_indep :
      ∑ G₁ ∈ V₀.powerset.filter (fun G₁ =>
          ¬ ∃ (α : Fin m) (ψ' : Fin r → Fin n),
            Function.Injective ψ' ∧
            (∀ u ∈ V_J, ψ' u = ψs α u) ∧
            (∀ u : Fin r, u ∉ V_J → ψ' u ∈ partSlice n s j \ S) ∧
            (∀ u v : Fin r, u ∉ V_J → v ∉ V_J → u ≠ v →
              ({ψ' u, ψ' v} : Finset (Fin n)) ∉ Y) ∧
            (∀ e ∈ E_new, e.image ψ' ∈ G₁)),
        bernProb V₀ p₁ G₁ ≤ indepProb V₀ ℒ p₁ := by
    unfold indepProb
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun G₁ _ _ => bernProb_nonneg V₀ hp0.le hp1.le G₁)
    intro G₁ hG₁
    rcases Finset.mem_filter.1 hG₁ with ⟨hG₁pow, hnot⟩
    rw [mem_indepSets]
    refine ⟨Finset.mem_powerset.1 hG₁pow, fun E hE hEG₁ => ?_⟩
    rcases Finset.mem_image.1 hE with ⟨⟨α, ψ'⟩, hp, rfl⟩
    rcases Finset.mem_filter.1 hp with ⟨_, hinj, hVJ, hnew, hYav⟩
    apply hnot
    refine ⟨α, ψ', hinj, hVJ, hnew, hYav, fun e he => hEG₁ (Finset.mem_image_of_mem _ he)⟩
  -- Lower bound `|Φ_ext| ≥ (1/2) * (n / (8 s))^d * m`
  have hΦ_ge : (1 / 2 : ℝ) * ((n : ℝ) / (8 * (s : ℝ))) ^ d * (m : ℝ) ≤ (Φ_ext.card : ℝ) := by
    have hcard_eq : Φ_ext.card = ∑ α : Fin m,
        ((Finset.univ : Finset (Fin r → Fin n)).filter fun ψ' =>
          Function.Injective ψ' ∧
          (∀ u ∈ V_J, ψ' u = ψs α u) ∧
          (∀ u : Fin r, u ∉ V_J → ψ' u ∈ partSlice n s j \ S) ∧
          (∀ u v : Fin r, u ∉ V_J → v ∉ V_J → u ≠ v →
            ({ψ' u, ψ' v} : Finset (Fin n)) ∉ Y)).card := by
      have hbij : Φ_ext.card = ((Finset.univ : Finset (Fin m)).sigma fun α =>
          (Finset.univ : Finset (Fin r → Fin n)).filter fun ψ' =>
            Function.Injective ψ' ∧
            (∀ u ∈ V_J, ψ' u = ψs α u) ∧
            (∀ u : Fin r, u ∉ V_J → ψ' u ∈ partSlice n s j \ S) ∧
            (∀ u v : Fin r, u ∉ V_J → v ∉ V_J → u ≠ v →
              ({ψ' u, ψ' v} : Finset (Fin n)) ∉ Y)).card := by
        refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.1 hp with ⟨_, h1, h2, h3, h4⟩
          exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h3, h4⟩⟩
        · intro p₁ _ p₂ _ h
          exact Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
        · intro q hq
          rcases Finset.mem_sigma.1 hq with ⟨_, hq2⟩
          rcases Finset.mem_filter.1 hq2 with ⟨_, h1, h2, h3, h4⟩
          exact ⟨(q.1, q.2), Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h3, h4⟩, rfl⟩
      rw [hbij, Finset.card_sigma]
    rw [hcard_eq, Nat.cast_sum]
    calc (1 / 2 : ℝ) * ((n : ℝ) / (8 * (s : ℝ))) ^ d * (m : ℝ)
        = ∑ _α : Fin m, ((1 / 2 : ℝ) * ((n : ℝ) / (8 * (s : ℝ))) ^ d) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ α : Fin m, _ := by
          refine Finset.sum_le_sum fun α _ => ?_
          exact card_avoid_pairs_ge hk hΔ hε0 hε1 hn hrK j V_J (ψs α) (hψ_inj α) S Y hY2 hS hY
  -- Lower bound `minCoverWeight V₀ ℒ q₂ ≥ ω^4 * m`
  set q₂ : ℝ := p₁ / (30 * (r₀ : ℝ))
  have hq₂_pos : 0 < q₂ := div_pos hp0 (by positivity)
  have hmcw_ge : ω ^ 4 * (m : ℝ) ≤ minCoverWeight V₀ ℒ q₂ := by
    rcases exists_minCoverWeight q₂ hℒ_on with ⟨𝒞, h𝒞_on, h𝒞_cov, h𝒞_eq⟩
    rw [← h𝒞_eq]
    let 𝒞' := 𝒞.filter fun F => ∃ p ∈ Φ_ext, F ⊆ extEdgeSet p
    have hcov_sub : coverWeight q₂ 𝒞' ≤ coverWeight q₂ 𝒞 :=
      coverWeight_mono hq₂_pos.le (Finset.filter_subset _ _)
    -- Double counting `|Φ_ext| ≤ ∑ F ∈ 𝒞', |{p ∈ Φ_ext : F ⊆ extEdgeSet p}|`
    have hdc : (Φ_ext.card : ℝ) ≤
        ∑ F ∈ 𝒞', ((Φ_ext.filter fun p => F ⊆ extEdgeSet p).card : ℝ) := by
      have hsub : Φ_ext ⊆ 𝒞'.biUnion fun F => Φ_ext.filter fun p => F ⊆ extEdgeSet p := by
        intro p hp
        rcases h𝒞_cov (extEdgeSet p) (Finset.mem_image_of_mem _ hp) with ⟨F, hF𝒞, _, hFsub⟩
        exact Finset.mem_biUnion.2 ⟨F, Finset.mem_filter.2 ⟨hF𝒞, p, hp, hFsub⟩,
          Finset.mem_filter.2 ⟨hp, hFsub⟩⟩
      have hnat : Φ_ext.card ≤ ∑ F ∈ 𝒞', (Φ_ext.filter fun p => F ⊆ extEdgeSet p).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have hF_bd : ∀ F ∈ 𝒞',
        ((Φ_ext.filter fun p => F ⊆ extEdgeSet p).card : ℝ) * ω ^ 6 ≤
          (K : ℝ) ^ (K + 3) * (n : ℝ) ^ d * q₂ ^ F.card := by
      intro F hF
      rcases Finset.mem_filter.1 hF with ⟨hF𝒞, p₀, hp₀Φ, hFsub₀⟩
      have hF_ne : F.Nonempty := (h𝒞_on F hF𝒞).1
      have hF_pos : 1 ≤ F.card := Finset.card_pos.2 hF_ne
      have hp₀_props := (Finset.mem_filter.1 hp₀Φ).2
      have hinc := cover_edge_incidence_bound hk hΔ hε0 hε1 hn hp0 j L V_J hadm hm_le
        ψs hdeg1 hdeg2 S Y F hF_ne ⟨p₀, hp₀_props.1, hp₀_props.2.1, hFsub₀⟩
      have hp₁_le : p₁ ≤ ω * q₂ := by
        have hr₀_pos : (0 : ℝ) < 30 * (r₀ : ℝ) := by positivity
        have h1 : p₁ = (30 * (r₀ : ℝ)) * q₂ := by
          simp only [q₂]; field_simp [hr₀_pos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_right h30r₀_le_ω hq₂_pos.le
      have hp₁_pow : p₁ ^ F.card ≤ ω ^ F.card * q₂ ^ F.card := by
        calc p₁ ^ F.card ≤ (ω * q₂) ^ F.card := pow_le_pow_left₀ hp0.le hp₁_le _
          _ = ω ^ F.card * q₂ ^ F.card := mul_pow ω q₂ F.card
      have hω6 : ω ^ 6 * ω ^ F.card ≤ ω ^ (7 * F.card) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by linarith only [hω2]) (by omega)
      have hmul : (((Φ_ext.filter fun p => F ⊆ extEdgeSet p).card : ℝ) * ω ^ 6) * ω ^ F.card ≤
          ((K : ℝ) ^ (K + 3) * (n : ℝ) ^ d * q₂ ^ F.card) * ω ^ F.card := by
        calc (((Φ_ext.filter fun p => F ⊆ extEdgeSet p).card : ℝ) * ω ^ 6) * ω ^ F.card
            = ((Φ_ext.filter fun p => F ⊆ extEdgeSet p).card : ℝ) * (ω ^ 6 * ω ^ F.card) := by ring
          _ ≤ ((Φ_ext.filter fun p => F ⊆ extEdgeSet p).card : ℝ) * ω ^ (7 * F.card) :=
              mul_le_mul_of_nonneg_left hω6 (Nat.cast_nonneg _)
          _ ≤ (K : ℝ) ^ (K + 3) * (n : ℝ) ^ d * p₁ ^ F.card := hinc
          _ ≤ (K : ℝ) ^ (K + 3) * (n : ℝ) ^ d * (ω ^ F.card * q₂ ^ F.card) :=
              mul_le_mul_of_nonneg_left hp₁_pow (by positivity)
          _ = ((K : ℝ) ^ (K + 3) * (n : ℝ) ^ d * q₂ ^ F.card) * ω ^ F.card := by ring
      exact le_of_mul_le_mul_right hmul (pow_pos hω_pos F.card)
    have hsum_dc : (Φ_ext.card : ℝ) * ω ^ 6 ≤
        (K : ℝ) ^ (K + 3) * (n : ℝ) ^ d * coverWeight q₂ 𝒞' := by
      calc (Φ_ext.card : ℝ) * ω ^ 6
          ≤ (∑ F ∈ 𝒞', ((Φ_ext.filter fun p => F ⊆ extEdgeSet p).card : ℝ)) * ω ^ 6 :=
            mul_le_mul_of_nonneg_right hdc (by positivity)
        _ = ∑ F ∈ 𝒞', ((Φ_ext.filter fun p => F ⊆ extEdgeSet p).card : ℝ) * ω ^ 6 :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ F ∈ 𝒞', (K : ℝ) ^ (K + 3) * (n : ℝ) ^ d * q₂ ^ F.card :=
            Finset.sum_le_sum hF_bd
        _ = (K : ℝ) ^ (K + 3) * (n : ℝ) ^ d * coverWeight q₂ 𝒞' := by
            rw [coverWeight, Finset.mul_sum]
    have hdK : d ≤ K := by
      calc d ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_card Finset.sdiff_subset
        _ = r := by simp
        _ ≤ K := hrK
    have h8sd : (8 * (s : ℝ)) ^ d ≤ (8 * (s : ℝ)) ^ K :=
      pow_le_pow_right₀ (by
        have hs20r : (20 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs20
        linarith only [hs20r] : (1 : ℝ) ≤ 8 * (s : ℝ)) hdK
    have hdc_const : 2 * (8 * (s : ℝ)) ^ d * (K : ℝ) ^ (K + 3) ≤ ω := by
      have h1 : 2 * (8 * (s : ℝ)) ^ K * (K : ℝ) ^ (K + 3) ≤ ω :=
        paramOmega0_ge_doubleCount.trans hω_ge_O
      have h2 : 2 * (8 * (s : ℝ)) ^ d * (K : ℝ) ^ (K + 3) ≤
          2 * (8 * (s : ℝ)) ^ K * (K : ℝ) ^ (K + 3) := by
        gcongr
      linarith only [h1, h2]
    have hcw_nonneg : 0 ≤ coverWeight q₂ 𝒞' := coverWeight_nonneg hq₂_pos.le 𝒞'
    have hstep1 : ((n : ℝ) ^ d) * ((m : ℝ) * ω ^ 6) ≤
        ((n : ℝ) ^ d) * (2 * (8 * (s : ℝ)) ^ d * (K : ℝ) ^ (K + 3) * coverWeight q₂ 𝒞') := by
      have h8s_pos : (0 : ℝ) < (8 * (s : ℝ)) ^ d := by positivity
      have hmul := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hΦ_ge (by positivity : (0 : ℝ) ≤ ω ^ 6)).trans hsum_dc)
        (by positivity : (0 : ℝ) ≤ 2 * (8 * (s : ℝ)) ^ d)
      have hlhs : 2 * (8 * (s : ℝ)) ^ d *
            ((1 / 2 : ℝ) * ((n : ℝ) / (8 * (s : ℝ))) ^ d * (m : ℝ) * ω ^ 6) =
          (n : ℝ) ^ d * ((m : ℝ) * ω ^ 6) := by
        rw [div_pow]
        field_simp [h8s_pos.ne']
      have hrhs : 2 * (8 * (s : ℝ)) ^ d * ((K : ℝ) ^ (K + 3) * (n : ℝ) ^ d * coverWeight q₂ 𝒞') =
          (n : ℝ) ^ d * (2 * (8 * (s : ℝ)) ^ d * (K : ℝ) ^ (K + 3) * coverWeight q₂ 𝒞') := by ring
      linarith only [hmul, hlhs, hrhs]
    have hstep2 : (m : ℝ) * ω ^ 6 ≤
        2 * (8 * (s : ℝ)) ^ d * (K : ℝ) ^ (K + 3) * coverWeight q₂ 𝒞' :=
      le_of_mul_le_mul_left hstep1 (pow_pos hn_rpos d)
    have hstep3 : ω * (ω ^ 5 * (m : ℝ)) ≤ ω * coverWeight q₂ 𝒞' := by
      have h1 : 2 * (8 * (s : ℝ)) ^ d * (K : ℝ) ^ (K + 3) * coverWeight q₂ 𝒞' ≤
          ω * coverWeight q₂ 𝒞' :=
        mul_le_mul_of_nonneg_right hdc_const hcw_nonneg
      have h2 : ω * (ω ^ 5 * (m : ℝ)) = (m : ℝ) * ω ^ 6 := by ring
      linarith only [hstep2, h1, h2]
    have hstep4 : ω ^ 5 * (m : ℝ) ≤ coverWeight q₂ 𝒞' :=
      le_of_mul_le_mul_left hstep3 hω_pos
    have hω45 : ω ^ 4 * (m : ℝ) ≤ ω ^ 5 * (m : ℝ) := by
      have : ω ^ 4 ≤ ω ^ 5 := pow_le_pow_right₀ (by linarith only [hω2]) (by omega)
      exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg m)
    linarith only [hω45, hstep4, hcov_sub]
  calc ∑ G₁ ∈ V₀.powerset.filter _, bernProb V₀ p₁ G₁
      ≤ indepProb V₀ ℒ p₁ := hfail_le_indep
    _ ≤ Real.exp (- minCoverWeight V₀ ℒ q₂) :=
        smallEdge_exp_bound hℒ_on hr₀_ge1 hℒ_bd hp0 hp1
    _ ≤ Real.exp (- ω ^ 4 * (m : ℝ)) := by
        apply Real.exp_le_exp.2
        linarith only [hmcw_ge]

end SingleConfigBound

/-! ## Section 4: Union Bound (Lemma 3.7) -/

/-- Lemma 3.7 (Uncoloured Single-Lemma Pair-Avoiding Admissible Layer Extension):
the event `HasLayerExtEvent k n Δ ε' p₁ G₁` fails with probability at most `exp(-(1/4) ω^4)`. -/
theorem layerExt_prob_bound
    {k n Δ : ℕ} {ε' p₁ : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n) (hp0 : 0 < p₁) (hp1 : p₁ < 1) :
    layerExtFailProb k n Δ ε' p₁ ≤
      Real.exp (-(1 / 4 : ℝ) * ((n : ℝ) ^ ε') ^ 4) := by
  set s : ℕ := paramS ε'
  set K : ℕ := paramK k Δ ε'
  set ω : ℝ := (n : ℝ) ^ ε'
  set V₀ : Finset (Finset (Fin n)) := completeEdgesFinset k n
  have hn24 : 24 ≤ n := le_trans (le_max_left _ _) hn
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_r1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hω2 : 2 ≤ ω := omega_ge_two hε0 hε1 hn
  have hω_pos : 0 < ω := by linarith only [hω2]
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_r1
  have hbern_nonneg : ∀ G₁, 0 ≤ bernProb V₀ p₁ G₁ :=
    fun G₁ => bernProb_nonneg V₀ hp0.le hp1.le G₁
  -- Count of valid `(S, Y)` pairs with `S.card + Y.card ≤ B`
  let PairUniv : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  let SYSet : ℕ → Finset (Finset (Fin n) × Finset (Finset (Fin n))) := fun m =>
    ((Finset.univ : Finset (Fin n)).powerset ×ˢ PairUniv.powerset).filter fun sy =>
      sy.1.card + sy.2.card ≤ Nat.floor (ω ^ 3 * (m : ℝ))
  have hSY_card : ∀ m, 1 ≤ m →
      ((SYSet m).card : ℝ) ≤ (n : ℝ) ^ ((3 * ω ^ 3 + 1) * (m : ℝ)) := by
    intro m hm1
    set B : ℕ := Nat.floor (ω ^ 3 * (m : ℝ))
    let U_SY : Finset (Fin n ⊕ Finset (Fin n)) :=
      (Finset.univ : Finset (Fin n)).image (Sum.inl : Fin n → Fin n ⊕ Finset (Fin n)) ∪
      PairUniv.image (Sum.inr : Finset (Fin n) → Fin n ⊕ Finset (Fin n))
    have hU_card : U_SY.card ≤ n ^ 2 := by
      have h1 : U_SY.card ≤
          ((Finset.univ : Finset (Fin n)).image (Sum.inl : Fin n → Fin n ⊕ Finset (Fin n))).card +
          (PairUniv.image (Sum.inr : Finset (Fin n) → Fin n ⊕ Finset (Fin n))).card :=
        Finset.card_union_le _ _
      have h2 : ((Finset.univ : Finset (Fin n)).image (Sum.inl : Fin n → Fin n ⊕ Finset (Fin n))).card ≤ n := by
        exact Finset.card_image_le.trans (by simp)
      have h3 : (PairUniv.image (Sum.inr : Finset (Fin n) → Fin n ⊕ Finset (Fin n))).card ≤ n.choose 2 := by
        exact Finset.card_image_le.trans (by simp [PairUniv])
      have h4 : n + n.choose 2 ≤ n ^ 2 := by
        rw [Nat.choose_two_right, sq]
        have hdiv : n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
        have hmul : n + n * (n - 1) = n * n := by
          calc n + n * (n - 1) = n * 1 + n * (n - 1) := by ring
            _ = n * (1 + (n - 1)) := by rw [← Nat.mul_add]
            _ = n * n := by rw [Nat.add_sub_of_le (by omega : 1 ≤ n)]
        omega
      omega
    have hinj_SY : (SYSet m).card ≤ (U_SY.powerset.filter fun T => T.card ≤ min U_SY.card B).card := by
      let enc : Finset (Fin n) × Finset (Finset (Fin n)) → Finset (Fin n ⊕ Finset (Fin n)) :=
        fun sy => sy.1.image Sum.inl ∪ sy.2.image Sum.inr
      refine Finset.card_le_card_of_injOn enc ?_ ?_
      · intro sy hsy
        rcases Finset.mem_filter.1 hsy with ⟨hmem, hle⟩
        rcases Finset.mem_product.1 hmem with ⟨hS, hY⟩
        have hTsub : enc sy ⊆ U_SY := by
          intro z hz
          rcases Finset.mem_union.1 hz with hz1 | hz2
          · rcases Finset.mem_image.1 hz1 with ⟨x, _, rfl⟩
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
          · rcases Finset.mem_image.1 hz2 with ⟨e, he, rfl⟩
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_powerset.1 hY he))
        have hTcard : (enc sy).card ≤ B := by
          calc (enc sy).card ≤ (sy.1.image Sum.inl).card + (sy.2.image Sum.inr).card :=
                Finset.card_union_le _ _
            _ ≤ sy.1.card + sy.2.card := add_le_add Finset.card_image_le Finset.card_image_le
            _ ≤ B := hle
        exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hTsub,
          le_min (Finset.card_le_card hTsub) hTcard⟩
      · intro sy₁ _ sy₂ _ heq
        apply Prod.ext
        · ext x
          have hx : Sum.inl x ∈ enc sy₁ ↔ Sum.inl x ∈ enc sy₂ := by rw [heq]
          simpa [enc] using hx
        · ext e
          have he : Sum.inr e ∈ enc sy₁ ↔ Sum.inr e ∈ enc sy₂ := by rw [heq]
          simpa [enc] using he
    have hnat_le : (SYSet m).card ≤ (n ^ 2 + 1) * (n ^ 2) ^ B := by
      have h1 : (U_SY.powerset.filter fun T => T.card ≤ min U_SY.card B).card =
          binomLe U_SY.card (min U_SY.card B) := card_powerset_filter_le U_SY (min U_SY.card B)
      have h2 : binomLe U_SY.card (min U_SY.card B) ≤ binomLe (n ^ 2) (min (n ^ 2) B) := by
        unfold binomLe
        have hmin_le : min U_SY.card B ≤ min (n ^ 2) B := min_le_min_right B hU_card
        calc ∑ b ∈ Finset.range (min U_SY.card B + 1), U_SY.card.choose b
            ≤ ∑ b ∈ Finset.range (min U_SY.card B + 1), (n ^ 2).choose b :=
              Finset.sum_le_sum fun b _ => Nat.choose_le_choose b hU_card
          _ ≤ ∑ b ∈ Finset.range (min (n ^ 2) B + 1), (n ^ 2).choose b :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hmin_le))
      have h3 : binomLe (n ^ 2) (min (n ^ 2) B) ≤ (n ^ 2 + 1) * (n ^ 2) ^ (min (n ^ 2) B) :=
        binomLe_le_succ_mul_pow (by nlinarith : 1 ≤ n ^ 2) (min_le_left _ _)
      have h4 : (n ^ 2) ^ (min (n ^ 2) B) ≤ (n ^ 2) ^ B :=
        Nat.pow_le_pow_right (by nlinarith : 1 ≤ n ^ 2) (min_le_right _ _)
      calc (SYSet m).card ≤ binomLe U_SY.card (min U_SY.card B) := by rwa [← h1]
        _ ≤ (n ^ 2 + 1) * (n ^ 2) ^ (min (n ^ 2) B) := h2.trans h3
        _ ≤ (n ^ 2 + 1) * (n ^ 2) ^ B := Nat.mul_le_mul_left _ h4
    have hreal_le : ((SYSet m).card : ℝ) ≤ ((n : ℝ) ^ 2 + 1) * ((n : ℝ) ^ 2) ^ B := by
      exact_mod_cast hnat_le
    have hB_le : (B : ℝ) ≤ ω ^ 3 * (m : ℝ) := Nat.floor_le (by positivity)
    have hpow1 : ((n : ℝ) ^ 2) ^ B ≤ (n : ℝ) ^ (2 * ω ^ 3 * (m : ℝ)) := by
      calc ((n : ℝ) ^ 2) ^ B = (n : ℝ) ^ (2 * B) := by rw [← pow_mul]
        _ = (n : ℝ) ^ ((2 * B : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (n : ℝ) ^ (2 * ω ^ 3 * (m : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le hn_r1
            push_cast
            linarith only [hB_le]
    have hpref : (n : ℝ) ^ 2 + 1 ≤ (n : ℝ) ^ (ω ^ 3 * (m : ℝ) + (m : ℝ)) := by
      have h1 : (n : ℝ) ^ 2 + 1 ≤ (n : ℝ) ^ 3 := by
        have : (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) ^ 2 := by ring
        have hn24r : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn24
        nlinarith only [this, hn24r]
      have h2 : (3 : ℝ) ≤ ω ^ 3 * (m : ℝ) + (m : ℝ) := by
        have hω3 : (8 : ℝ) ≤ ω ^ 3 := by
          have : ω ^ 3 = ω * (ω * ω) := by ring
          nlinarith only [hω2, this]
        have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        nlinarith only [hω3, hm1r]
      calc (n : ℝ) ^ 2 + 1 ≤ (n : ℝ) ^ 3 := h1
        _ = (n : ℝ) ^ (3 : ℝ) := (Real.rpow_natCast (n : ℝ) 3).symm
        _ ≤ (n : ℝ) ^ (ω ^ 3 * (m : ℝ) + (m : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hn_r1 h2
    calc ((SYSet m).card : ℝ)
        ≤ ((n : ℝ) ^ 2 + 1) * ((n : ℝ) ^ 2) ^ B := hreal_le
      _ ≤ (n : ℝ) ^ (ω ^ 3 * (m : ℝ) + (m : ℝ)) * (n : ℝ) ^ (2 * ω ^ 3 * (m : ℝ)) :=
          mul_le_mul hpref hpow1 (by positivity) (by positivity)
      _ = (n : ℝ) ^ ((3 * ω ^ 3 + 1) * (m : ℝ)) := by
          rw [← Real.rpow_add hn_rpos]
          congr 1; ring
  -- Main union bound over `(j, r, E, V_J, m, ψs, (S, Y))`
  let EdgesSet : (r : ℕ) → Finset (Finset (Finset (Fin r))) := fun r =>
    ((Finset.univ : Finset (Fin r)).powersetCard k).powerset
  let BadG₁ := V₀.powerset.filter fun G₁ => ¬ HasLayerExtEvent k n Δ ε' p₁ G₁
  -- Per-configuration bad set for a given `(j, r, E, V_J, m, ψs, sy)`
  let ConfigBad : Fin s → (r : ℕ) → Finset (Finset (Fin r)) → Finset (Fin r) →
      (m : ℕ) → (Fin m → (Fin r → Fin n)) →
      (Finset (Fin n) × Finset (Finset (Fin n))) → Finset (Finset (Finset (Fin n))) :=
    fun j r E V_J m ψs sy =>
      if hE : ∀ e ∈ E, e.card = k then
        let L : UniformHypergraph k (Fin r) := ⟨E, hE⟩
        if IsAdmissiblePair k n K ε' p₁ L V_J ∧
           1 ≤ m ∧ m ≤ n ∧
           (∀ α : Fin m, Set.InjOn (ψs α) (V_J : Set (Fin r))) ∧
           (∀ x : Fin n, (tupleDeg1 ψs (extBoundary L V_J) x : ℝ) ≤
             ((K ^ 2 * m : ℕ) : ℝ) / (n : ℝ) + 1) ∧
           (∀ x y : Fin n, x ≠ y → tupleDeg2 ψs (extBoundary L V_J) x y ≤ 1) ∧
           (∀ e ∈ sy.2, e.card = 2) ∧
           (sy.1.card : ℝ) ≤ (n : ℝ) / (2 * (s : ℝ)) ∧
           ((sy.1.card + sy.2.card : ℕ) : ℝ) ≤ ω ^ 3 * (m : ℝ) ∧
           (sy.2.card : ℝ) ≤ ((K ^ 2 * n : ℕ) : ℝ) then
          V₀.powerset.filter fun G₁ =>
            ¬ ∃ (α : Fin m) (ψ' : Fin r → Fin n),
              Function.Injective ψ' ∧
              (∀ u ∈ V_J, ψ' u = ψs α u) ∧
              (∀ u : Fin r, u ∉ V_J → ψ' u ∈ partSlice n s j \ sy.1) ∧
              (∀ u v : Fin r, u ∉ V_J → v ∉ V_J → u ≠ v →
                ({ψ' u, ψ' v} : Finset (Fin n)) ∉ sy.2) ∧
              (∀ e ∈ L.edges \ inducedEdges L V_J, e.image ψ' ∈ G₁)
        else ∅
      else ∅
  have hConfig_le : ∀ j r E V_J m ψs sy,
      ∑ G₁ ∈ ConfigBad j r E V_J m ψs sy, bernProb V₀ p₁ G₁ ≤ Real.exp (- ω ^ 4 * (m : ℝ)) := by
    intro j r E V_J m ψs sy
    dsimp only [ConfigBad]
    split_ifs with hE hcond
    · rcases hcond with ⟨hadm, hm1, hm_le, hψ_inj, hdeg1, hdeg2, hY2, hS, _, hY⟩
      exact single_config_fail_prob_le hk hΔ hε0 hε1 hn hp0 hp1 j ⟨E, hE⟩ V_J hadm hm1 hm_le
        ψs hψ_inj hdeg1 hdeg2 sy.1 sy.2 hY2 hS hY
    · simp only [Finset.sum_empty]; exact (Real.exp_pos _).le
    · simp only [Finset.sum_empty]; exact (Real.exp_pos _).le
  have hBad_sub : BadG₁ ⊆ (Finset.univ : Finset (Fin s)).biUnion fun j =>
      (Finset.Icc 1 K).biUnion fun r =>
      (EdgesSet r).biUnion fun E =>
      (Finset.univ : Finset (Finset (Fin r))).biUnion fun V_J =>
      (Finset.Icc 1 n).biUnion fun m =>
      (Finset.univ : Finset (Fin m → (Fin r → Fin n))).biUnion fun ψs =>
      (SYSet m).biUnion fun sy => ConfigBad j r E V_J m ψs sy := by
    intro G₁ hG₁
    rcases Finset.mem_filter.1 hG₁ with ⟨hG₁pow, hnot⟩
    unfold HasLayerExtEvent at hnot
    dsimp only at hnot
    push Not at hnot
    rcases hnot with ⟨j, r, L, V_J, hadm, m, hm1, hm_le, ψs, hψ_inj, hdeg1, hdeg2,
      S, Y, hY2, hS, hSY, hY, hfail⟩
    have hE_mem : L.edges ∈ EdgesSet r := by
      rw [Finset.mem_powerset]
      intro e he
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ e, L.edge_card e he⟩
    have hSY_mem : (S, Y) ∈ SYSet m := by
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ S),
        Finset.mem_powerset.2 (fun e he => Finset.mem_powersetCard.2 ⟨Finset.subset_univ e, hY2 e he⟩)⟩, ?_⟩
      exact Nat.le_floor hSY
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j,
      Finset.mem_biUnion.2 ⟨r, Finset.mem_Icc.2 ⟨hadm.1, hadm.2.1⟩,
      Finset.mem_biUnion.2 ⟨L.edges, hE_mem,
      Finset.mem_biUnion.2 ⟨V_J, Finset.mem_univ V_J,
      Finset.mem_biUnion.2 ⟨m, Finset.mem_Icc.2 ⟨hm1, hm_le⟩,
      Finset.mem_biUnion.2 ⟨ψs, Finset.mem_univ ψs,
      Finset.mem_biUnion.2 ⟨(S, Y), hSY_mem, ?_⟩⟩⟩⟩⟩⟩⟩
    have hcond : IsAdmissiblePair k n K ε' p₁ ⟨L.edges, L.edge_card⟩ V_J ∧
        1 ≤ m ∧ m ≤ n ∧
        (∀ α : Fin m, Set.InjOn (ψs α) (V_J : Set (Fin r))) ∧
        (∀ x : Fin n, (tupleDeg1 ψs (extBoundary ⟨L.edges, L.edge_card⟩ V_J) x : ℝ) ≤
          ((K ^ 2 * m : ℕ) : ℝ) / (n : ℝ) + 1) ∧
        (∀ x y : Fin n, x ≠ y → tupleDeg2 ψs (extBoundary ⟨L.edges, L.edge_card⟩ V_J) x y ≤ 1) ∧
        (∀ e ∈ Y, e.card = 2) ∧
        (S.card : ℝ) ≤ (n : ℝ) / (2 * (s : ℝ)) ∧
        ((S.card + Y.card : ℕ) : ℝ) ≤ ω ^ 3 * (m : ℝ) ∧
        (Y.card : ℝ) ≤ ((K ^ 2 * n : ℕ) : ℝ) :=
      ⟨hadm, hm1, hm_le, hψ_inj, hdeg1, hdeg2, hY2, hS, hSY, hY⟩
    simp only [ConfigBad, dite_eq_left L.edge_card, ite_eq_left hcond]
    refine Finset.mem_filter.2 ⟨hG₁pow, ?_⟩
    rintro ⟨α, ψ', h1, h2, h3, h4, h5⟩
    rcases hfail α ψ' h1 h2 h3 h4 with ⟨e, he, hnotG₁⟩
    exact hnotG₁ (h5 e he)
  -- Per-`(j, r, E, V_J)` inner sum bound `≤ 2 * exp(-(1/2) ω^4)`
  have hinner_le : ∀ j (r : ℕ), r ∈ Finset.Icc 1 K → ∀ E V_J,
      ∑ G₁ ∈ (Finset.Icc 1 n).biUnion (fun m =>
          (Finset.univ : Finset (Fin m → (Fin r → Fin n))).biUnion fun ψs =>
          (SYSet m).biUnion fun sy => ConfigBad j r E V_J m ψs sy),
        bernProb V₀ p₁ G₁ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * ω ^ 4) := by
    intro j r hr E V_J
    have hrK : r ≤ K := (Finset.mem_Icc.1 hr).2
    have h1 : ∑ G₁ ∈ (Finset.Icc 1 n).biUnion (fun m =>
          (Finset.univ : Finset (Fin m → (Fin r → Fin n))).biUnion fun ψs =>
          (SYSet m).biUnion fun sy => ConfigBad j r E V_J m ψs sy),
        bernProb V₀ p₁ G₁ ≤
        ∑ m ∈ Finset.Icc 1 n, ∑ ψs : Fin m → (Fin r → Fin n), ∑ sy ∈ SYSet m,
          ∑ G₁ ∈ ConfigBad j r E V_J m ψs sy, bernProb V₀ p₁ G₁ := by
      calc _ ≤ ∑ m ∈ Finset.Icc 1 n,
              ∑ G₁ ∈ (Finset.univ : Finset (Fin m → (Fin r → Fin n))).biUnion (fun ψs =>
                (SYSet m).biUnion fun sy => ConfigBad j r E V_J m ψs sy),
                bernProb V₀ p₁ G₁ := sum_le_sum_biUnion hbern_nonneg (Finset.Subset.refl _)
        _ ≤ ∑ m ∈ Finset.Icc 1 n, ∑ ψs : Fin m → (Fin r → Fin n),
              ∑ G₁ ∈ (SYSet m).biUnion (fun sy => ConfigBad j r E V_J m ψs sy),
                bernProb V₀ p₁ G₁ :=
            Finset.sum_le_sum fun m _ => sum_le_sum_biUnion hbern_nonneg (Finset.Subset.refl _)
        _ ≤ _ := Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun ψs _ =>
            sum_le_sum_biUnion hbern_nonneg (Finset.Subset.refl _)
    have hm_term : ∀ m ∈ Finset.Icc 1 n,
        ∑ ψs : Fin m → (Fin r → Fin n), ∑ sy ∈ SYSet m,
          ∑ G₁ ∈ ConfigBad j r E V_J m ψs sy, bernProb V₀ p₁ G₁ ≤
          (Real.exp (-(1 / 2 : ℝ) * ω ^ 4)) ^ m := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
      have hsum_const : ∑ ψs : Fin m → (Fin r → Fin n), ∑ sy ∈ SYSet m,
            ∑ G₁ ∈ ConfigBad j r E V_J m ψs sy, bernProb V₀ p₁ G₁ ≤
          ((n : ℝ) ^ (K * m)) * ((SYSet m).card : ℝ) * Real.exp (- ω ^ 4 * (m : ℝ)) := by
        calc _ ≤ ∑ _ψs : Fin m → (Fin r → Fin n), ∑ _sy ∈ SYSet m, Real.exp (- ω ^ 4 * (m : ℝ)) :=
              Finset.sum_le_sum fun ψs _ => Finset.sum_le_sum fun sy _ =>
                hConfig_le j r E V_J m ψs sy
          _ = (((Fintype.card (Fin m → (Fin r → Fin n)) : ℕ) : ℝ) * ((SYSet m).card : ℝ)) *
                Real.exp (- ω ^ 4 * (m : ℝ)) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
          _ ≤ ((n : ℝ) ^ (K * m)) * ((SYSet m).card : ℝ) * Real.exp (- ω ^ 4 * (m : ℝ)) := by
              have hcard_ψ : Fintype.card (Fin m → (Fin r → Fin n)) ≤ n ^ (K * m) := by
                rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
                  Fintype.card_fin, ← pow_mul]
                exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right m hrK)
              have hcard_r : (Fintype.card (Fin m → (Fin r → Fin n)) : ℝ) ≤ (n : ℝ) ^ (K * m) := by
                exact_mod_cast hcard_ψ
              gcongr
      have hexp_comb : ((n : ℝ) ^ (K * m)) * ((SYSet m).card : ℝ) * Real.exp (- ω ^ 4 * (m : ℝ)) ≤
          (Real.exp (-(1 / 2 : ℝ) * ω ^ 4)) ^ m := by
        have h1 : ((n : ℝ) ^ (K * m)) * ((SYSet m).card : ℝ) ≤
            (n : ℝ) ^ (((K : ℝ) + 3 * ω ^ 3 + 1) * (m : ℝ)) := by
          calc ((n : ℝ) ^ (K * m)) * ((SYSet m).card : ℝ)
              ≤ (n : ℝ) ^ (K * m) * (n : ℝ) ^ ((3 * ω ^ 3 + 1) * (m : ℝ)) :=
                mul_le_mul_of_nonneg_left (hSY_card m hm1) (by positivity)
            _ = (n : ℝ) ^ (((K * m : ℕ) : ℝ)) * (n : ℝ) ^ ((3 * ω ^ 3 + 1) * (m : ℝ)) := by
                rw [Real.rpow_natCast]
            _ = (n : ℝ) ^ (((K : ℝ) + 3 * ω ^ 3 + 1) * (m : ℝ)) := by
                rw [← Real.rpow_add hn_rpos]; congr 1; push_cast; ring
        have h2 : (n : ℝ) ^ (((K : ℝ) + 3 * ω ^ 3 + 1) * (m : ℝ)) ≤
            Real.exp ((1 / 2 : ℝ) * ω ^ 4 * (m : ℝ)) := by
          rw [Real.rpow_def_of_pos hn_rpos]
          apply Real.exp_le_exp.2
          have hub := union_exponent_bound hk hΔ hε0 hε1 hn
          have := mul_le_mul_of_nonneg_right hub (Nat.cast_nonneg m)
          linarith only [this]
        calc ((n : ℝ) ^ (K * m)) * ((SYSet m).card : ℝ) * Real.exp (- ω ^ 4 * (m : ℝ))
            ≤ Real.exp ((1 / 2 : ℝ) * ω ^ 4 * (m : ℝ)) * Real.exp (- ω ^ 4 * (m : ℝ)) :=
              mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
          _ = Real.exp ((m : ℝ) * (-(1 / 2 : ℝ) * ω ^ 4)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ = (Real.exp (-(1 / 2 : ℝ) * ω ^ 4)) ^ m := Real.exp_nat_mul _ m
      exact hsum_const.trans hexp_comb
    have hx_le : Real.exp (-(1 / 2 : ℝ) * ω ^ 4) ≤ 1 / 2 := by
      have hω4 : (16 : ℝ) ≤ ω ^ 4 := by
        have h2 : (4 : ℝ) ≤ ω ^ 2 := by nlinarith only [hω2]
        have : ω ^ 4 = (ω ^ 2) ^ 2 := by ring
        nlinarith only [h2, this]
      have h1 : (2 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * ω ^ 4) := by
        linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * ω ^ 4)]
      have h2 : Real.exp (-(1 / 2 : ℝ) * ω ^ 4) = (Real.exp ((1 / 2 : ℝ) * ω ^ 4))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [h2]
      calc (Real.exp ((1 / 2 : ℝ) * ω ^ 4))⁻¹ ≤ (2 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) h1
        _ = 1 / 2 := by norm_num
    calc _ ≤ ∑ m ∈ Finset.Icc 1 n, (Real.exp (-(1 / 2 : ℝ) * ω ^ 4)) ^ m :=
            h1.trans (Finset.sum_le_sum hm_term)
      _ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * ω ^ 4) :=
            geom_sum_Icc_le (Real.exp_pos _) hx_le
  -- Outer union bound over `j, r, E, V_J`
  unfold layerExtFailProb
  have houter : ∑ G₁ ∈ BadG₁, bernProb V₀ p₁ G₁ ≤
      (s : ℝ) * (K : ℝ) * (2 : ℝ) ^ (K + K.choose k) * (2 * Real.exp (-(1 / 2 : ℝ) * ω ^ 4)) := by
    calc ∑ G₁ ∈ BadG₁, bernProb V₀ p₁ G₁
        ≤ ∑ j : Fin s, ∑ r ∈ Finset.Icc 1 K, ∑ E ∈ EdgesSet r, ∑ V_J : Finset (Fin r),
            ∑ G₁ ∈ (Finset.Icc 1 n).biUnion (fun m =>
              (Finset.univ : Finset (Fin m → (Fin r → Fin n))).biUnion fun ψs =>
              (SYSet m).biUnion fun sy => ConfigBad j r E V_J m ψs sy),
              bernProb V₀ p₁ G₁ := by
          calc _ ≤ ∑ j : Fin s,
                  ∑ G₁ ∈ (Finset.Icc 1 K).biUnion (fun r =>
                    (EdgesSet r).biUnion fun E =>
                    (Finset.univ : Finset (Finset (Fin r))).biUnion fun V_J =>
                    (Finset.Icc 1 n).biUnion fun m =>
                    (Finset.univ : Finset (Fin m → (Fin r → Fin n))).biUnion fun ψs =>
                    (SYSet m).biUnion fun sy => ConfigBad j r E V_J m ψs sy),
                    bernProb V₀ p₁ G₁ := sum_le_sum_biUnion hbern_nonneg hBad_sub
            _ ≤ ∑ j : Fin s, ∑ r ∈ Finset.Icc 1 K,
                  ∑ G₁ ∈ (EdgesSet r).biUnion (fun E =>
                    (Finset.univ : Finset (Finset (Fin r))).biUnion fun V_J =>
                    (Finset.Icc 1 n).biUnion fun m =>
                    (Finset.univ : Finset (Fin m → (Fin r → Fin n))).biUnion fun ψs =>
                    (SYSet m).biUnion fun sy => ConfigBad j r E V_J m ψs sy),
                    bernProb V₀ p₁ G₁ :=
                Finset.sum_le_sum fun j _ => sum_le_sum_biUnion hbern_nonneg (Finset.Subset.refl _)
            _ ≤ ∑ j : Fin s, ∑ r ∈ Finset.Icc 1 K, ∑ E ∈ EdgesSet r,
                  ∑ G₁ ∈ (Finset.univ : Finset (Finset (Fin r))).biUnion (fun V_J =>
                    (Finset.Icc 1 n).biUnion fun m =>
                    (Finset.univ : Finset (Fin m → (Fin r → Fin n))).biUnion fun ψs =>
                    (SYSet m).biUnion fun sy => ConfigBad j r E V_J m ψs sy),
                    bernProb V₀ p₁ G₁ :=
                Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ =>
                  sum_le_sum_biUnion hbern_nonneg (Finset.Subset.refl _)
            _ ≤ _ := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ =>
                Finset.sum_le_sum fun E _ => sum_le_sum_biUnion hbern_nonneg (Finset.Subset.refl _)
      _ ≤ ∑ _j : Fin s, ∑ r ∈ Finset.Icc 1 K, ∑ _E ∈ EdgesSet r, ∑ _V_J : Finset (Fin r),
            (2 * Real.exp (-(1 / 2 : ℝ) * ω ^ 4)) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r hr =>
            Finset.sum_le_sum fun E _ => Finset.sum_le_sum fun V_J _ => hinner_le j r hr E V_J
      _ ≤ ∑ _j : Fin s, ∑ _r ∈ Finset.Icc 1 K,
            ((2 : ℝ) ^ (K + K.choose k) * (2 * Real.exp (-(1 / 2 : ℝ) * ω ^ 4))) := by
          refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun r hr => ?_
          have hrK : r ≤ K := (Finset.mem_Icc.1 hr).2
          have hE_card : (EdgesSet r).card = 2 ^ (r.choose k) := by
            simp [EdgesSet]
          have hVJ_card : (Finset.univ : Finset (Finset (Fin r))).card = 2 ^ r := by
            simp [Fintype.card_finset]
          rw [Finset.sum_const, Finset.sum_const, hE_card, hVJ_card, nsmul_eq_mul, nsmul_eq_mul]
          have hpow : ((2 ^ (r.choose k) : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K + K.choose k) := by
            push_cast
            rw [← pow_add]
            exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
              (by have := Nat.choose_le_choose k hrK; omega)
          calc ((2 ^ (r.choose k) : ℕ) : ℝ) * (((2 ^ r : ℕ) : ℝ) * (2 * Real.exp (-(1 / 2 : ℝ) * ω ^ 4)))
              = (((2 ^ (r.choose k) : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ)) * (2 * Real.exp (-(1 / 2 : ℝ) * ω ^ 4)) := by ring
            _ ≤ (2 : ℝ) ^ (K + K.choose k) * (2 * Real.exp (-(1 / 2 : ℝ) * ω ^ 4)) :=
                mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (s : ℝ) * (K : ℝ) * (2 : ℝ) ^ (K + K.choose k) * (2 * Real.exp (-(1 / 2 : ℝ) * ω ^ 4)) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, nsmul_eq_mul]
          ring
  have hpref := union_prefactor_le_exp hε0 hε1 hn
  calc ∑ G₁ ∈ BadG₁, bernProb V₀ p₁ G₁
      ≤ (s : ℝ) * (K : ℝ) * (2 : ℝ) ^ (K + K.choose k) * (2 * Real.exp (-(1 / 2 : ℝ) * ω ^ 4)) := houter
    _ ≤ (8 * (s : ℝ) * (K : ℝ) * (2 : ℝ) ^ (K + K.choose k)) * Real.exp (-(1 / 2 : ℝ) * ω ^ 4) := by
        have hpos : 0 ≤ (s : ℝ) * (K : ℝ) * (2 : ℝ) ^ (K + K.choose k) * Real.exp (-(1 / 2 : ℝ) * ω ^ 4) := by
          positivity
        linarith only [hpos]
    _ ≤ Real.exp ((1 / 4 : ℝ) * ω ^ 4) * Real.exp (-(1 / 2 : ℝ) * ω ^ 4) :=
        mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
    _ = Real.exp (-(1 / 4 : ℝ) * ω ^ 4) := by
        rw [← Real.exp_add]; congr 1; ring

end HypergraphSpanning1DensityUniversality
