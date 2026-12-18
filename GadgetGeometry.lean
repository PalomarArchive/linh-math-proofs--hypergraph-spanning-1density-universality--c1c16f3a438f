module

public import Defs
public import PreEmbedDefs

/-!
# GadgetGeometry: Hard-Extension Closure and Well-Separated `t`-Gadgets (Section 3.2)

Formalizes Lemmas 3.2 and 3.3:
- `exists_hard_ext_closure` (Lemma 3.2): iterative absorption of hard extensions yields a
  2-section connected closure `T ⊇ S` with no hard extensions and `|T| ≤ (k / ε') |S|`.
- `exists_well_separated_gadgets` (Lemma 3.3): every vertex has a `t`-gadget of size `≤ K`,
  stabilization index `t_*` enforces strict edge/boundary growth up to `t_*`, and pigeonholing
  isomorphism types plus greedy ball deletion yields `⌈δ n⌉` pairwise distance-`≥ D` copies.
-/

@[expose] public section

namespace HypergraphSpanning1DensityUniversality

open scoped BigOperators Classical

/-! ## Section 1: 2-Section Path Crossing and Diameter Helpers -/

section TwoSecHelpers

variable {V : Type*} [DecidableEq V]

/-- If `v` is 2-section reachable from `r` in `F` with `r ∈ A` and `v ∉ A`, then some edge of `F`
crosses between `A` and its complement. -/
private lemma exists_crossing_of_twoSecReach {F : Finset (Finset V)} {A : Finset V} {r v : V}
    (hreach : TwoSecReach F r v) (hr : r ∈ A) (hv : v ∉ A) :
    ∃ a ∈ A, ∃ b, b ∉ A ∧ TwoSecAdj F a b := by
  induction hreach with
  | refl => exact absurd hr hv
  | @tail x y _ hxy ih =>
    by_cases hx : x ∈ A
    · exact ⟨x, hx, y, hv, hxy⟩
    · exact ih hx

omit [DecidableEq V] in
/-- If every edge in `E` is contained in `W`, then `TwoSecDistLE E r u v` with `u ∈ W` implies
`v ∈ W`. -/
private lemma mem_of_twoSecDistLE {E : Finset (Finset V)} {W : Finset V}
    (hEW : ∀ e ∈ E, e ⊆ W) {r : ℕ} {u v : V} (hu : u ∈ W) (hd : TwoSecDistLE E r u v) :
    v ∈ W := by
  induction r generalizing v with
  | zero => exact hd ▸ hu
  | succ r ih =>
    rcases hd with hd | ⟨w, _, ⟨e, he, _, hve⟩⟩
    · exact ih hd
    · exact hEW e he hve

/-- Monotonicity of `TwoSecDistLE` in the edge set. -/
private lemma twoSecDistLE_mono_edges {E₁ E₂ : Finset (Finset V)} (hE : E₁ ⊆ E₂)
    {r : ℕ} {u v : V} (hd : TwoSecDistLE E₁ r u v) : TwoSecDistLE E₂ r u v := by
  induction r generalizing v with
  | zero => exact hd
  | succ r ih =>
    rcases hd with hd | ⟨w, huw, hwv⟩
    · exact Or.inl (ih hd)
    · exact Or.inr ⟨w, ih huw, twoSecAdj_mono hE hwv⟩

/-- In a 2-section connected vertex set `W` of cardinality at most `K`, any two vertices of `W`
have 2-section distance at most `K` in `H`. -/
private lemma twoSecDistLE_of_twoSecConn {k : ℕ} {H : UniformHypergraph k V} {W : Finset V} {K : ℕ}
    (hconn : TwoSecConn H.edges W) (hcard : W.card ≤ K) {u v : V} (hu : u ∈ W) (hv : v ∈ W) :
    TwoSecDistLE H.edges K u v := by
  let E := H.edges.filter (fun e => e ⊆ W)
  have hEW : ∀ e ∈ E, e ⊆ W := fun e he => (Finset.mem_filter.1 he).2
  let B : ℕ → Finset V := fun r => W.filter (fun w => TwoSecDistLE E r u w)
  have hB_mono : ∀ r, B r ⊆ B (r + 1) := by
    intro r w hw
    rcases Finset.mem_filter.1 hw with ⟨hwW, hdw⟩
    exact Finset.mem_filter.2 ⟨hwW, Or.inl hdw⟩
  have hB_stab : ∀ r, B r = B (r + 1) → ∀ r', r ≤ r' → B r' = B r := by
    intro r heq r' hr
    induction hr with
    | refl => rfl
    | @step m hm ih =>
      apply Finset.Subset.antisymm
      · intro w hw
        rcases Finset.mem_filter.1 hw with ⟨hwW, hdw⟩
        rcases hdw with hdw | ⟨z, huz, hzw⟩
        · rw [← ih]; exact Finset.mem_filter.2 ⟨hwW, hdw⟩
        · have hzW : z ∈ W := mem_of_twoSecDistLE hEW hu huz
          have hzB : z ∈ B r := ih ▸ Finset.mem_filter.2 ⟨hzW, huz⟩
          have hzr : TwoSecDistLE E r u z := (Finset.mem_filter.1 hzB).2
          have hw1 : w ∈ B (r + 1) := Finset.mem_filter.2 ⟨hwW, Or.inr ⟨z, hzr, hzw⟩⟩
          rwa [← heq] at hw1
      · rw [← ih]; exact hB_mono m
  have hex_stab : ∃ r ≤ W.card, B r = B (r + 1) := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ r ≤ W.card + 1, r ≤ (B r).card := by
      intro r
      induction r with
      | zero => intro _; exact Nat.zero_le _
      | succ r ih =>
        intro hr
        have hlt : (B r).card < (B (r + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hB_mono r, hno r (by omega)⟩)
        have := ih (by omega)
        omega
    have hBsub : B (W.card + 1) ⊆ W := Finset.filter_subset _ _
    have hle := Finset.card_le_card hBsub
    have hge := hgrow (W.card + 1) (le_refl _)
    omega
  rcases hex_stab with ⟨r₀, hr₀, hstab⟩
  have hB_le : ∀ r', B r' ⊆ B W.card := by
    intro r'
    by_cases hle : r' ≤ W.card
    · intro w hw
      rcases Finset.mem_filter.1 hw with ⟨hwW, hdw⟩
      exact Finset.mem_filter.2 ⟨hwW, twoSecDistLE_mono hle hdw⟩
    · rw [hB_stab r₀ hstab r' (by omega), hB_stab r₀ hstab W.card hr₀]
  rcases twoSecReach_iff_exists_distLE.1 (hconn u hu v hv) with ⟨r', hr'⟩
  have hvB : v ∈ B W.card := hB_le r' (Finset.mem_filter.2 ⟨hv, hr'⟩)
  have hvE : TwoSecDistLE E W.card u v := (Finset.mem_filter.1 hvB).2
  exact twoSecDistLE_mono hcard (twoSecDistLE_mono_edges (Finset.filter_subset _ _) hvE)

/-- Growing `A` to `S_cur ∪ edgeVerts F` one edge of `F` at a time adds at most `k - 1` new
vertices per edge of `F`. -/
private lemma card_sdiff_edgeVerts_le {k : ℕ} {H : UniformHypergraph k V}
    {S_cur : Finset V} {F : Finset (Finset V)} (hExt : IsExtension H.edges S_cur F) :
    ((edgeVerts F) \ S_cur).card ≤ (k - 1) * F.card := by
  rcases hExt with ⟨hFE, _, hFnot, hFreach⟩
  let S_next := S_cur ∪ edgeVerts F
  have haux : ∀ m : ℕ, ∀ A : Finset V,
      S_cur ⊆ A → A ⊆ S_next → (F.filter (fun e => ¬ e ⊆ A)).card = m →
      S_next.card - A.card ≤ (k - 1) * m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro A hSA hAS hm
      set U := F.filter (fun e => ¬ e ⊆ A)
      by_cases hU : U = ∅
      · have hsub : S_next ⊆ A := by
          intro x hx
          rcases Finset.mem_union.1 hx with hxS | hxF
          · exact hSA hxS
          · rcases mem_edgeVerts.1 hxF with ⟨e, heF, hxe⟩
            by_contra hxA
            have heU : e ∈ U := Finset.mem_filter.2 ⟨heF, fun h => hxA (h hxe)⟩
            rw [hU] at heU
            exact Finset.notMem_empty e heU
        have hEq : S_next = A := Finset.Subset.antisymm hsub hAS
        rw [hEq, Nat.sub_self]
        exact Nat.zero_le _
      · rcases Finset.nonempty_iff_ne_empty.2 hU with ⟨e₀, he₀U⟩
        rcases Finset.mem_filter.1 he₀U with ⟨he₀F, he₀not⟩
        rcases Finset.not_subset.1 he₀not with ⟨v, hve₀, hvA⟩
        have hvF : v ∈ edgeVerts F := mem_edgeVerts.2 ⟨e₀, he₀F, hve₀⟩
        rcases hFreach v hvF with ⟨r, hrS, hrv⟩
        rcases exists_crossing_of_twoSecReach hrv (hSA hrS) hvA with
          ⟨a, haA, b, hbA, ⟨e, heF, hae, hbe⟩⟩
        have heU : e ∈ U := Finset.mem_filter.2 ⟨heF, fun h => hbA (h hbe)⟩
        let A' := A ∪ e
        have hSA' : S_cur ⊆ A' := hSA.trans Finset.subset_union_left
        have hA'S : A' ⊆ S_next := by
          intro x hx
          rcases Finset.mem_union.1 hx with hxA | hxe
          · exact hAS hxA
          · exact Finset.mem_union_right _ (mem_edgeVerts.2 ⟨e, heF, hxe⟩)
        set U' := F.filter (fun e' => ¬ e' ⊆ A')
        have hU'sub : U' ⊆ U.erase e := by
          intro e' he'
          rcases Finset.mem_filter.1 he' with ⟨he'F, he'not⟩
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨he'F, fun h => he'not (h.trans Finset.subset_union_left)⟩⟩
          intro hEq
          rw [hEq] at he'not
          exact he'not Finset.subset_union_right
        have hU'lt : U'.card + 1 ≤ m := by
          have h1 : U'.card ≤ (U.erase e).card := Finset.card_le_card hU'sub
          have h2 : (U.erase e).card + 1 = U.card := Finset.card_erase_add_one heU
          omega
        have hstep : A'.card - A.card ≤ k - 1 := by
          have hEq : A' = A ∪ (e \ A) := (Finset.union_sdiff_self_eq_union).symm
          have hdisj : Disjoint A (e \ A) := Finset.disjoint_sdiff
          have hcardA' : A'.card = A.card + (e \ A).card := by
            rw [hEq, Finset.card_union_of_disjoint hdisj]
          have hsdiff : e \ A ⊆ e.erase a := by
            intro x hx
            rcases Finset.mem_sdiff.1 hx with ⟨hxe, hxA⟩
            exact Finset.mem_erase.2 ⟨fun h => hxA (h ▸ haA), hxe⟩
          have hle1 : (e \ A).card ≤ (e.erase a).card := Finset.card_le_card hsdiff
          rw [Finset.card_erase_of_mem hae, H.edge_card e (hFE heF)] at hle1
          omega
        have hA_le_A' : A.card ≤ A'.card := Finset.card_le_card Finset.subset_union_left
        have hA'_le_S : A'.card ≤ S_next.card := Finset.card_le_card hA'S
        have hih := ih U'.card (by omega) A' hSA' hA'S rfl
        have hmul : (k - 1) * U'.card + (k - 1) ≤ (k - 1) * m := by
          calc (k - 1) * U'.card + (k - 1)
              = (k - 1) * (U'.card + 1) := by ring
            _ ≤ (k - 1) * m := Nat.mul_le_mul_left _ hU'lt
        omega
  have hfilter : F.filter (fun e => ¬ e ⊆ S_cur) = F :=
    Finset.filter_true_of_mem fun e he => hFnot e he
  have hSnext_card : S_next.card - S_cur.card = ((edgeVerts F) \ S_cur).card := by
    have hEq : S_next = S_cur ∪ ((edgeVerts F) \ S_cur) :=
      (Finset.union_sdiff_self_eq_union).symm
    rw [hEq, Finset.card_union_of_disjoint Finset.disjoint_sdiff, Nat.add_sub_cancel_left]
  rw [← hSnext_card]
  exact haux F.card S_cur (Finset.Subset.refl _) Finset.subset_union_left (by rw [hfilter])

/-- A singleton `{v}` in a legal hypergraph has no hard extensions. -/
private lemma noHardExt_singleton {n : ℕ} {ε' p₁ : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε') (hp0 : 0 ≤ p₁)
    {V : Type*} [DecidableEq V] {E : Finset (Finset V)} (hlegal : IsLegal n ε' p₁ E) (v : V) :
    NoHardExt n ε' p₁ E {v} := by
  intro F ⟨hFE, hFne, _, _⟩
  unfold IsEasyExt
  have hleg := hlegal F hFE hFne
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hω_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ε' :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hε0.le
  have hcard_sdiff : (edgeVerts F).card ≤ ((edgeVerts F) \ {v}).card + 1 := by
    have hsub : edgeVerts F ⊆ ((edgeVerts F) \ {v}) ∪ {v} := by
      intro x hx
      by_cases h : x = v
      · exact Finset.mem_union_right _ (Finset.mem_singleton.2 h)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, by simp [h]⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp))
  have hpow_le : (n : ℝ) ^ (edgeVerts F).card ≤ (n : ℝ) ^ ((edgeVerts F) \ {v}).card * (n : ℝ) := by
    calc (n : ℝ) ^ (edgeVerts F).card
        ≤ (n : ℝ) ^ (((edgeVerts F) \ {v}).card + 1) :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) hcard_sdiff
      _ = (n : ℝ) ^ ((edgeVerts F) \ {v}).card * (n : ℝ) := pow_succ _ _
  have hω78 : ((n : ℝ) ^ ε') ^ (7 * F.card) ≤ ((n : ℝ) ^ ε') ^ (8 * F.card) :=
    pow_le_pow_right₀ hω_ge1 (by omega)
  have hmul : ((n : ℝ) ^ ε') ^ (7 * F.card) * (n : ℝ) ≤
      ((n : ℝ) ^ ((edgeVerts F) \ {v}).card * p₁ ^ F.card) * (n : ℝ) := by
    calc ((n : ℝ) ^ ε') ^ (7 * F.card) * (n : ℝ)
        ≤ ((n : ℝ) ^ ε') ^ (8 * F.card) * (n : ℝ) := by gcongr
      _ ≤ (n : ℝ) ^ (edgeVerts F).card * p₁ ^ F.card := hleg
      _ ≤ ((n : ℝ) ^ ((edgeVerts F) \ {v}).card * (n : ℝ)) * p₁ ^ F.card :=
          mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hp0 _)
      _ = ((n : ℝ) ^ ((edgeVerts F) \ {v}).card * p₁ ^ F.card) * (n : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hn_pos

end TwoSecHelpers

/-! ## Section 2: Lemma 3.2 (Hard-Extension Closure) -/

/-- Lemma 3.2 (Hard-Extension Closure): every nonempty 2-section connected `S ⊆ Fin n` in
`H ∈ ℋ_n^(k)(Δ, ε', p₁)` is contained in a 2-section connected `T` with no hard extensions in `H`
and `|T| ≤ (k / ε') |S|`. -/
theorem exists_hard_ext_closure
    {k n Δ : ℕ} {ε' p₁ : ℝ}
    (hk : 3 ≤ k) (hn : 2 ≤ n) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hp0 : 0 < p₁) (hp1 : p₁ < 1)
    (H : UniformHypergraph k (Fin n)) (hH : InFamilyH k n Δ ε' p₁ H)
    (S : Finset (Fin n)) (hSne : S.Nonempty) (hSconn : TwoSecConn H.edges S) :
    ∃ T : Finset (Fin n),
      S ⊆ T ∧ TwoSecConn H.edges T ∧ NoHardExt n ε' p₁ H.edges T ∧
      (T.card : ℝ) ≤ ((k : ℝ) / ε') * (S.card : ℝ) := by
  set ω : ℝ := (n : ℝ) ^ ε'
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hω_gt1 : (1 : ℝ) < ω := Real.one_lt_rpow hn_gt1 hε0
  have hω_pos : 0 < ω := by linarith
  have hS_pos : 1 ≤ S.card := Finset.card_pos.2 hSne
  -- Strong induction on `n - S_cur.card`, maintaining the multiplicative potential invariant.
  have hloop : ∀ m : ℕ, ∀ S_cur : Finset (Fin n),
      n - S_cur.card = m →
      S ⊆ S_cur →
      TwoSecConn H.edges S_cur →
      S_cur.card - S.card ≤ (k - 1) * ((inducedEdges H S_cur).card - (inducedEdges H S).card) →
      (S_cur = S ∨
        ((inducedEdges H S).card < (inducedEdges H S_cur).card ∧
          (n : ℝ) ^ S_cur.card * p₁ ^ (inducedEdges H S_cur).card <
            (n : ℝ) ^ S.card * p₁ ^ (inducedEdges H S).card *
              ω ^ (7 * ((inducedEdges H S_cur).card - (inducedEdges H S).card)))) →
      ∃ T : Finset (Fin n),
        S ⊆ T ∧ TwoSecConn H.edges T ∧ NoHardExt n ε' p₁ H.edges T ∧
        (T.card : ℝ) ≤ ((k : ℝ) / ε') * (S.card : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro S_cur hm hSS hconn hcard_diff hpot
      by_cases hno : NoHardExt n ε' p₁ H.edges S_cur
      · refine ⟨S_cur, hSS, hconn, hno, ?_⟩
        rcases hpot with hEq | ⟨he_lt, hstrict⟩
        · rw [hEq]
          have h1 : (1 : ℝ) ≤ (k : ℝ) / ε' := by
            rw [le_div_iff₀ hε0]
            have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
          nlinarith
        · set eT := (inducedEdges H S_cur).card
          set eS := (inducedEdges H S).card
          have heT_pos : 0 < eT := lt_of_le_of_lt (Nat.zero_le _) he_lt
          have hFT_ne : (inducedEdges H S_cur).Nonempty := Finset.card_pos.1 heT_pos
          have hleg := hH.2 (inducedEdges H S_cur) (inducedEdges_subset H S_cur) hFT_ne
          have hVsub : edgeVerts (inducedEdges H S_cur) ⊆ S_cur := by
            intro x hx
            rcases mem_edgeVerts.1 hx with ⟨e, he, hxe⟩
            exact (mem_inducedEdges.1 he).2 hxe
          have hpowV : (n : ℝ) ^ (edgeVerts (inducedEdges H S_cur)).card ≤ (n : ℝ) ^ S_cur.card :=
            pow_le_pow_right₀ (by linarith) (Finset.card_le_card hVsub)
          have hleg' : ω ^ (8 * eT) * (n : ℝ) ≤ (n : ℝ) ^ S_cur.card * p₁ ^ eT :=
            hleg.trans (mul_le_mul_of_nonneg_right hpowV (pow_nonneg hp0.le _))
          have hpS_le1 : p₁ ^ eS ≤ 1 := pow_le_one₀ hp0.le hp1.le
          have hω8_ge : ω ^ (eT - eS) * ω ^ (7 * (eT - eS)) ≤ ω ^ (8 * eT) := by
            rw [← pow_add]
            exact pow_le_pow_right₀ hω_gt1.le (by omega)
          have hchain : (ω ^ (eT - eS) * (n : ℝ)) * ω ^ (7 * (eT - eS)) <
              (n : ℝ) ^ S.card * ω ^ (7 * (eT - eS)) := by
            calc (ω ^ (eT - eS) * (n : ℝ)) * ω ^ (7 * (eT - eS))
                = (ω ^ (eT - eS) * ω ^ (7 * (eT - eS))) * (n : ℝ) := by ring
              _ ≤ ω ^ (8 * eT) * (n : ℝ) := by gcongr
              _ ≤ (n : ℝ) ^ S_cur.card * p₁ ^ eT := hleg'
              _ < (n : ℝ) ^ S.card * p₁ ^ eS * ω ^ (7 * (eT - eS)) := hstrict
              _ ≤ (n : ℝ) ^ S.card * 1 * ω ^ (7 * (eT - eS)) := by gcongr
              _ = (n : ℝ) ^ S.card * ω ^ (7 * (eT - eS)) := by ring
          have hcancel : ω ^ (eT - eS) * (n : ℝ) < (n : ℝ) ^ S.card :=
            lt_of_mul_lt_mul_right hchain (pow_nonneg hω_pos.le _)
          have hpow_lhs : ω ^ (eT - eS) * (n : ℝ) =
              (n : ℝ) ^ (ε' * ((eT - eS : ℕ) : ℝ) + 1) := by
            have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by linarith
            rw [Real.rpow_add (by linarith : (0 : ℝ) < (n : ℝ)), Real.rpow_one,
              Real.rpow_mul hn_nonneg, Real.rpow_natCast]
          have hpow_rhs : (n : ℝ) ^ S.card = (n : ℝ) ^ (S.card : ℝ) :=
            (Real.rpow_natCast (n : ℝ) S.card).symm
          rw [hpow_lhs, hpow_rhs] at hcancel
          have hexp : ε' * ((eT - eS : ℕ) : ℝ) + 1 < (S.card : ℝ) :=
            (Real.rpow_lt_rpow_left_iff hn_gt1).1 hcancel
          have hS_le_T : S.card ≤ S_cur.card := Finset.card_le_card hSS
          have hdiff_R : (S_cur.card : ℝ) - (S.card : ℝ) ≤
              ((k - 1 : ℕ) : ℝ) * ((eT - eS : ℕ) : ℝ) := by
            have h1 : ((S_cur.card - S.card : ℕ) : ℝ) ≤
                (((k - 1) * (eT - eS) : ℕ) : ℝ) := by exact_mod_cast hcard_diff
            rw [Nat.cast_sub hS_le_T, Nat.cast_mul] at h1
            exact h1
          have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          have he_bound : ((eT - eS : ℕ) : ℝ) ≤ ((S.card : ℝ) - 1) / ε' := by
            rw [le_div_iff₀ hε0]; linarith
          have hk_ge1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
            have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          have hT_le : (S_cur.card : ℝ) ≤ (S.card : ℝ) + ((k : ℝ) - 1) * (((S.card : ℝ) - 1) / ε') := by
            rw [hk1] at hdiff_R
            have hmul := mul_le_mul_of_nonneg_left he_bound hk_ge1
            linarith
          have hfinal : (S.card : ℝ) + ((k : ℝ) - 1) * (((S.card : ℝ) - 1) / ε') ≤
              ((k : ℝ) / ε') * (S.card : ℝ) := by
            have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_pos
            have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hnum : ε' * (S.card : ℝ) + ((k : ℝ) - 1) * ((S.card : ℝ) - 1) ≤
                (k : ℝ) * (S.card : ℝ) := by nlinarith
            have hdiv := div_le_div_of_nonneg_right hnum hε0.le
            have hL : (ε' * (S.card : ℝ) + ((k : ℝ) - 1) * ((S.card : ℝ) - 1)) / ε' =
                (S.card : ℝ) + ((k : ℝ) - 1) * (((S.card : ℝ) - 1) / ε') := by
              field_simp [hε0.ne']
            have hR : ((k : ℝ) * (S.card : ℝ)) / ε' = ((k : ℝ) / ε') * (S.card : ℝ) := by ring
            linarith
          exact hT_le.trans hfinal
      · -- Hard extension step: absorb a hard extension `F` into `S_next := S_cur ∪ edgeVerts F`.
        unfold NoHardExt at hno
        push Not at hno
        rcases hno with ⟨F, hFext, hFhard⟩
        unfold IsEasyExt at hFhard
        push Not at hFhard
        rcases hFext with ⟨hFE, hFne, hFnot, hFreach⟩
        let S_next := S_cur ∪ edgeVerts F
        have hcur_sub : S_cur ⊆ S_next := Finset.subset_union_left
        have hS_next_sub : S ⊆ S_next := hSS.trans hcur_sub
        -- Strict vertex growth: `S_cur.card < S_next.card`.
        have hcard_lt : S_cur.card < S_next.card := by
          rcases hFne with ⟨e₀, he₀⟩
          rcases Finset.not_subset.1 (hFnot e₀ he₀) with ⟨x, hxe₀, hxcur⟩
          have hxnext : x ∈ S_next := Finset.mem_union_right _ (mem_edgeVerts.2 ⟨e₀, he₀, hxe₀⟩)
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨hcur_sub, fun hEq => hxcur (hEq ▸ hxnext)⟩)
        have hm_lt : n - S_next.card < m := by
          have hle_n : S_next.card ≤ n := by
            simpa using (Finset.card_le_univ S_next)
          omega
        -- 2-section connectedness of `S_next`.
        have hF_sub_ind : F ⊆ inducedEdges H S_next := by
          intro e he
          refine mem_inducedEdges.2 ⟨hFE he, fun x hxe => ?_⟩
          exact Finset.mem_union_right _ (mem_edgeVerts.2 ⟨e, he, hxe⟩)
        have hconn_next : TwoSecConn H.edges S_next := by
          have hreach_to_cur : ∀ x ∈ S_next, ∃ r ∈ S_cur,
              TwoSecReach (H.edges.filter (fun e => e ⊆ S_next)) r x := by
            intro x hx
            rcases Finset.mem_union.1 hx with hxcur | hxF
            · exact ⟨x, hxcur, twoSecReach_refl _ x⟩
            · rcases hFreach x hxF with ⟨r, hr, hrx⟩
              exact ⟨r, hr, twoSecReach_mono hF_sub_ind hrx⟩
          intro u hu v hv
          rcases hreach_to_cur u hu with ⟨r₁, hr₁, hr₁u⟩
          rcases hreach_to_cur v hv with ⟨r₂, hr₂, hr₂v⟩
          have hr₁r₂ : TwoSecReach (H.edges.filter (fun e => e ⊆ S_next)) r₁ r₂ :=
            twoSecReach_mono (inducedEdges_mono H hcur_sub) (hconn r₁ hr₁ r₂ hr₂)
          exact twoSecReach_trans (twoSecReach_symm hr₁u) (twoSecReach_trans hr₁r₂ hr₂v)
        -- Edge growth: `F ⊆ inducedEdges H S_next \ inducedEdges H S_cur`.
        have hF_sub_sdiff : F ⊆ inducedEdges H S_next \ inducedEdges H S_cur := by
          intro e he
          refine Finset.mem_sdiff.2 ⟨hF_sub_ind he, fun hmem => ?_⟩
          exact hFnot e he (mem_inducedEdges.1 hmem).2
        have hind_sub : inducedEdges H S_cur ⊆ inducedEdges H S_next := inducedEdges_mono H hcur_sub
        have hindS_sub : inducedEdges H S ⊆ inducedEdges H S_cur := inducedEdges_mono H hSS
        have hF_le_de : F.card ≤ (inducedEdges H S_next).card - (inducedEdges H S_cur).card := by
          have h1 := Finset.card_le_card hF_sub_sdiff
          rwa [Finset.card_sdiff_of_subset hind_sub] at h1
        have hF_pos : 1 ≤ F.card := Finset.card_pos.2 hFne
        have he_cur_le : (inducedEdges H S_cur).card ≤ (inducedEdges H S_next).card :=
          Finset.card_le_card hind_sub
        have he_S_le : (inducedEdges H S).card ≤ (inducedEdges H S_cur).card :=
          Finset.card_le_card hindS_sub
        -- Vertex-to-edge growth bound.
        have hdv_eq : S_next.card - S_cur.card = ((edgeVerts F) \ S_cur).card := by
          have hEq : S_next = S_cur ∪ ((edgeVerts F) \ S_cur) :=
            (Finset.union_sdiff_self_eq_union).symm
          rw [hEq, Finset.card_union_of_disjoint Finset.disjoint_sdiff, Nat.add_sub_cancel_left]
        have hstep_card : S_next.card - S_cur.card ≤
            (k - 1) * ((inducedEdges H S_next).card - (inducedEdges H S_cur).card) := by
          rw [hdv_eq]
          exact (card_sdiff_edgeVerts_le ⟨hFE, hFne, hFnot, hFreach⟩).trans
            (Nat.mul_le_mul_left _ hF_le_de)
        have hcard_diff_next : S_next.card - S.card ≤
            (k - 1) * ((inducedEdges H S_next).card - (inducedEdges H S).card) := by
          have hS_le_cur : S.card ≤ S_cur.card := Finset.card_le_card hSS
          have hcur_le_next : S_cur.card ≤ S_next.card := Finset.card_le_card hcur_sub
          have hadd : (k - 1) * ((inducedEdges H S_cur).card - (inducedEdges H S).card) +
              (k - 1) * ((inducedEdges H S_next).card - (inducedEdges H S_cur).card) =
              (k - 1) * ((inducedEdges H S_next).card - (inducedEdges H S).card) := by
            rw [← Nat.mul_add]
            congr 1
            omega
          omega
        -- Multiplicative potential decrease across the step.
        set Δv := S_next.card - S_cur.card
        set Δe := (inducedEdges H S_next).card - (inducedEdges H S_cur).card
        set δe := Δe - F.card
        have hstep_pot : (n : ℝ) ^ Δv * p₁ ^ Δe < ω ^ (7 * Δe) := by
          have hΔe_eq : Δe = F.card + δe := by omega
          have hp_δe : p₁ ^ δe ≤ 1 := pow_le_one₀ hp0.le hp1.le
          have hω_δe : (1 : ℝ) ≤ ω ^ (7 * δe) := one_le_pow₀ hω_gt1.le
          rw [hΔe_eq, pow_add, mul_add, pow_add]
          calc (n : ℝ) ^ Δv * (p₁ ^ F.card * p₁ ^ δe)
              = ((n : ℝ) ^ Δv * p₁ ^ F.card) * p₁ ^ δe := by ring
            _ ≤ ((n : ℝ) ^ Δv * p₁ ^ F.card) * 1 := by gcongr
            _ = (n : ℝ) ^ ((edgeVerts F) \ S_cur).card * p₁ ^ F.card := by rw [mul_one, hdv_eq]
            _ < ω ^ (7 * F.card) := hFhard
            _ = ω ^ (7 * F.card) * 1 := (mul_one _).symm
            _ ≤ ω ^ (7 * F.card) * ω ^ (7 * δe) := by gcongr
        have hcur_pot_le : (n : ℝ) ^ S_cur.card * p₁ ^ (inducedEdges H S_cur).card ≤
            (n : ℝ) ^ S.card * p₁ ^ (inducedEdges H S).card *
              ω ^ (7 * ((inducedEdges H S_cur).card - (inducedEdges H S).card)) := by
          rcases hpot with rfl | ⟨_, hstrict⟩
          · simp
          · exact hstrict.le
        have hpot_next : (n : ℝ) ^ S_next.card * p₁ ^ (inducedEdges H S_next).card <
            (n : ℝ) ^ S.card * p₁ ^ (inducedEdges H S).card *
              ω ^ (7 * ((inducedEdges H S_next).card - (inducedEdges H S).card)) := by
          have hv_eq : S_next.card = S_cur.card + Δv := by
            have := Finset.card_le_card hcur_sub; omega
          have he_eq : (inducedEdges H S_next).card = (inducedEdges H S_cur).card + Δe := by omega
          have h7_eq : 7 * ((inducedEdges H S_next).card - (inducedEdges H S).card) =
              7 * ((inducedEdges H S_cur).card - (inducedEdges H S).card) + 7 * Δe := by omega
          have hcur_pos : 0 < (n : ℝ) ^ S_cur.card * p₁ ^ (inducedEdges H S_cur).card := by
            positivity
          calc (n : ℝ) ^ S_next.card * p₁ ^ (inducedEdges H S_next).card
              = ((n : ℝ) ^ S_cur.card * p₁ ^ (inducedEdges H S_cur).card) *
                  ((n : ℝ) ^ Δv * p₁ ^ Δe) := by
                rw [hv_eq, he_eq, pow_add, pow_add]; ring
            _ < ((n : ℝ) ^ S_cur.card * p₁ ^ (inducedEdges H S_cur).card) * ω ^ (7 * Δe) :=
                mul_lt_mul_of_pos_left hstep_pot hcur_pos
            _ ≤ ((n : ℝ) ^ S.card * p₁ ^ (inducedEdges H S).card *
                  ω ^ (7 * ((inducedEdges H S_cur).card - (inducedEdges H S).card))) *
                  ω ^ (7 * Δe) :=
                mul_le_mul_of_nonneg_right hcur_pot_le (pow_nonneg hω_pos.le _)
            _ = (n : ℝ) ^ S.card * p₁ ^ (inducedEdges H S).card *
                  ω ^ (7 * ((inducedEdges H S_next).card - (inducedEdges H S).card)) := by
                rw [h7_eq, pow_add]; ring
        exact ih (n - S_next.card) hm_lt S_next rfl hS_next_sub hconn_next hcard_diff_next
          (Or.inr ⟨by omega, hpot_next⟩)
  exact hloop (n - S.card) S rfl (Finset.Subset.refl S) hSconn (by simp) (Or.inl rfl)

/-! ## Section 3: Helper Lemmas for Lemma 3.3 (Filtration, Stabilization, Transfer, Greedy Packing) -/

section GadgetHelpers

/-- A concrete `t`-gadget filtration rooted at `v` inside `H`. -/
private structure ConcreteGadget (k n t : ℕ) (ε' p₁ : ℝ) (H : UniformHypergraph k (Fin n))
    (v : Fin n) (K : ℕ) where
  T : Fin (t + 1) → Finset (Fin n)
  T_zero : T ⟨0, Nat.zero_lt_succ t⟩ = {v}
  T_mono : ∀ i (hi : i < t), T ⟨i, by omega⟩ ⊆ T ⟨i + 1, by omega⟩
  T_nbhd : ∀ i (hi : i < t), closedNbhd H (T ⟨i, by omega⟩) ⊆ T ⟨i + 1, by omega⟩
  T_conn : ∀ i : Fin (t + 1), TwoSecConn H.edges (T i)
  T_noHard : ∀ i : Fin (t + 1), NoHardExt n ε' p₁ H.edges (T i)
  T_card_le : (T ⟨t, Nat.lt_succ_self t⟩).card ≤ K

/-- Lemma 3.3(1): Every vertex `v : Fin n` has a concrete `t`-gadget of size `≤ K`. -/
private lemma exists_concrete_gadget
    {k n Δ : ℕ} {ε' p₁ : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hn : 2 ≤ n) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hp0 : 0 < p₁) (hp1 : p₁ < 1)
    (H : UniformHypergraph k (Fin n)) (hH : InFamilyH k n Δ ε' p₁ H) (v : Fin n) :
    Nonempty (ConcreteGadget k n (paramT ε') ε' p₁ H v (paramK k Δ ε')) := by
  set t := paramT ε'
  set B : ℕ := Nat.ceil (((k ^ 2 * Δ : ℕ) : ℝ) / ε')
  -- Build the filtration inductively on `ℕ` up to `t`.
  have hstep : ∀ A : Finset (Fin n), A.Nonempty → TwoSecConn H.edges A →
      ∃ A' : Finset (Fin n),
        A ⊆ A' ∧ closedNbhd H A ⊆ A' ∧ TwoSecConn H.edges A' ∧
        NoHardExt n ε' p₁ H.edges A' ∧ A'.card ≤ B * A.card := by
    intro A hAne hAconn
    let N := closedNbhd H A
    have hAN : A ⊆ N := subset_closedNbhdOf H.edges A
    have hNne : N.Nonempty := hAne.mono hAN
    have hNconn : TwoSecConn H.edges N := twoSecConn_closedNbhd H hAne hAconn
    have hNcard : N.card ≤ k * Δ * A.card :=
      closedNbhd_card_le (by omega) hΔ H hH.1 A
    rcases exists_hard_ext_closure hk hn hε0 hε1 hp0 hp1 H hH N hNne hNconn with
      ⟨A', hNA', hA'conn, hA'noHard, hA'card⟩
    refine ⟨A', hAN.trans hNA', hNA', hA'conn, hA'noHard, ?_⟩
    have hR : (A'.card : ℝ) ≤ (B : ℝ) * (A.card : ℝ) := by
      have hNcardR : (N.card : ℝ) ≤ ((k * Δ : ℕ) : ℝ) * (A.card : ℝ) := by
        exact_mod_cast (show N.card ≤ (k * Δ) * A.card by simpa [Nat.mul_assoc] using hNcard)
      have hBge : (((k ^ 2 * Δ : ℕ) : ℝ) / ε') ≤ (B : ℝ) := Nat.le_ceil _
      calc (A'.card : ℝ)
          ≤ ((k : ℝ) / ε') * (N.card : ℝ) := hA'card
        _ ≤ ((k : ℝ) / ε') * (((k * Δ : ℕ) : ℝ) * (A.card : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hNcardR (by positivity)
        _ = (((k ^ 2 * Δ : ℕ) : ℝ) / ε') * (A.card : ℝ) := by
            push_cast; ring
        _ ≤ (B : ℝ) * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right hBge (by positivity)
    exact_mod_cast hR
  -- Inductively build prefixes of length `m`.
  have hbuild : ∀ m : ℕ, ∃ f : ℕ → Finset (Fin n),
      f 0 = {v} ∧
      (∀ i < m, f i ⊆ f (i + 1)) ∧
      (∀ i < m, closedNbhd H (f i) ⊆ f (i + 1)) ∧
      (∀ i ≤ m, (f i).Nonempty) ∧
      (∀ i ≤ m, TwoSecConn H.edges (f i)) ∧
      (∀ i ≤ m, NoHardExt n ε' p₁ H.edges (f i)) ∧
      (∀ i ≤ m, (f i).card ≤ B ^ i) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ => {v}, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _), ?_, ?_, ?_, ?_⟩
      · intro i hi; rw [Nat.le_zero.1 hi]; exact Finset.singleton_nonempty v
      · intro i hi; rw [Nat.le_zero.1 hi]
        intro x hx y hy
        rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
        exact twoSecReach_refl _ v
      · intro i hi; rw [Nat.le_zero.1 hi]
        exact noHardExt_singleton hn hε0 hp0.le hH.2 v
      · intro i hi; rw [Nat.le_zero.1 hi]; simp
    | succ m ih =>
      rcases ih with ⟨f, hf0, hfmono, hfnbhd, hfne, hfconn, hfnoHard, hfcard⟩
      rcases hstep (f m) (hfne m (le_refl _)) (hfconn m (le_refl _)) with
        ⟨A', hsub, hnbhd, hconn, hnoHard, hcard⟩
      let g : ℕ → Finset (Fin n) := fun i => if i ≤ m then f i else A'
      have hg_le : ∀ i ≤ m, g i = f i := fun i hi => by simp [g, hi]
      have hg_succ : g (m + 1) = A' := by simp [g]
      refine ⟨g, by rw [hg_le 0 (Nat.zero_le _), hf0], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        by_cases him : i < m
        · rw [hg_le i (by omega), hg_le (i + 1) (by omega)]; exact hfmono i him
        · have hEq : i = m := by omega
          subst hEq
          rw [hg_le i (le_refl _), hg_succ]; exact hsub
      · intro i hi
        by_cases him : i < m
        · rw [hg_le i (by omega), hg_le (i + 1) (by omega)]; exact hfnbhd i him
        · have hEq : i = m := by omega
          subst hEq
          rw [hg_le i (le_refl _), hg_succ]; exact hnbhd
      · intro i hi
        by_cases him : i ≤ m
        · rw [hg_le i him]; exact hfne i him
        · have hEq : i = m + 1 := by omega
          subst hEq; rw [hg_succ]; exact (hfne m (le_refl _)).mono hsub
      · intro i hi
        by_cases him : i ≤ m
        · rw [hg_le i him]; exact hfconn i him
        · have hEq : i = m + 1 := by omega
          subst hEq; rw [hg_succ]; exact hconn
      · intro i hi
        by_cases him : i ≤ m
        · rw [hg_le i him]; exact hfnoHard i him
        · have hEq : i = m + 1 := by omega
          subst hEq; rw [hg_succ]; exact hnoHard
      · intro i hi
        by_cases him : i ≤ m
        · rw [hg_le i him]; exact hfcard i him
        · have hEq : i = m + 1 := by omega
          subst hEq; rw [hg_succ, pow_succ']
          exact hcard.trans (Nat.mul_le_mul_left B (hfcard m (le_refl _)))
  rcases hbuild t with ⟨f, hf0, hfmono, hfnbhd, _, hfconn, hfnoHard, hfcard⟩
  refine ⟨⟨fun i => f i.val, hf0, fun i hi => hfmono i hi, fun i hi => hfnbhd i hi,
    fun i => hfconn i.val (by omega), fun i => hfnoHard i.val (by omega), ?_⟩⟩
  exact hfcard t (le_refl _)

/-- Transitivity of monotonicity for a filtration indexed by `Fin (t + 1)`. -/
private lemma filtration_mono_le {V : Type*} {t : ℕ} {T : Fin (t + 1) → Finset V}
    (hmono : ∀ i (hi : i < t), T ⟨i, by omega⟩ ⊆ T ⟨i + 1, by omega⟩)
    {a b : Fin (t + 1)} (hab : a.val ≤ b.val) : T a ⊆ T b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have : a = b := Fin.ext (by omega)
    rw [this]
  | succ d ih =>
    have hb_lt : b.val ≤ t := Nat.lt_succ_iff.1 b.isLt
    let mid : Fin (t + 1) := ⟨a.val + d, by omega⟩
    have h1 : T a ⊆ T mid := ih (b := mid) (by simp [mid]) (by simp [mid])
    have h2 : T mid ⊆ T ⟨a.val + d + 1, by omega⟩ := hmono (a.val + d) (by omega)
    have hb_eq : (⟨a.val + d + 1, by omega⟩ : Fin (t + 1)) = b := Fin.ext (by dsimp; omega)
    rw [hb_eq] at h2
    exact h1.trans h2

/-- Membership in `s.image f` for injective `f`. -/
private lemma mem_image_iff_of_inj {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {s : Finset α} {a : α} :
    f a ∈ s.image f ↔ a ∈ s := by
  simp [hf.eq_iff]

/-- Image of set difference under an injective function. -/
private lemma image_sdiff_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (s t : Finset α) :
    (s \ t).image f = s.image f \ t.image f := by
  ext y
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨a, ⟨has, hat⟩, rfl⟩
    exact ⟨⟨a, has, rfl⟩, fun ⟨b, hbt, hba⟩ => hat (hf hba ▸ hbt)⟩
  · rintro ⟨⟨a, has, rfl⟩, hnot⟩
    exact ⟨a, ⟨has, fun hat => hnot ⟨a, hat, rfl⟩⟩, rfl⟩

/-- Lemma 3.3(2): Stabilization index structure for a canonical `t`-gadget `(J, v₀, T)`. -/
private lemma exists_stabilization_index {k r t : ℕ}
    (J : UniformHypergraph k (Fin r)) (v₀ : Fin r) (T : Fin (t + 1) → Finset (Fin r))
    (hT0 : T ⟨0, Nat.zero_lt_succ t⟩ = {v₀})
    (hTt : T ⟨t, Nat.lt_succ_self t⟩ = Finset.univ)
    (hmono : ∀ i (hi : i < t), T ⟨i, by omega⟩ ⊆ T ⟨i + 1, by omega⟩)
    (hnbhd : ∀ i (hi : i < t), closedNbhd J (T ⟨i, by omega⟩) ⊆ T ⟨i + 1, by omega⟩)
    (hconn : ∀ i : Fin (t + 1), TwoSecConn J.edges (T i)) :
    ∃ (t_star : ℕ) (_ht_star : t_star ≤ t),
      (∀ i (hi : i ≤ t), t_star ≤ i → T ⟨i, by omega⟩ = Finset.univ) ∧
      (∀ i (hi : i < t_star),
        T ⟨i, by omega⟩ ≠ T ⟨i + 1, by omega⟩ ∧
        (inducedEdges J (T ⟨i, by omega⟩)).card < (inducedEdges J (T ⟨i + 1, by omega⟩)).card ∧
        (relBoundary (inducedEdges J (T ⟨i + 1, by omega⟩))
          (inducedEdges J (T ⟨i, by omega⟩)) (T ⟨i, by omega⟩)).Nonempty) := by
  have hmono_le : ∀ a b : Fin (t + 1), a.val ≤ b.val → T a ⊆ T b :=
    fun _ _ hab => filtration_mono_le hmono hab
  let S_stab : Finset (Fin (t + 1)) := Finset.univ.filter (fun i => T i = Finset.univ)
  have hS_ne : S_stab.Nonempty := ⟨⟨t, Nat.lt_succ_self t⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hTt⟩⟩
  let i_star : Fin (t + 1) := S_stab.min' hS_ne
  have hi_star_mem : i_star ∈ S_stab := Finset.min'_mem S_stab hS_ne
  have hT_star : T i_star = Finset.univ := (Finset.mem_filter.1 hi_star_mem).2
  refine ⟨i_star.val, by omega, ?_, ?_⟩
  · intro i hi hle
    exact Finset.Subset.antisymm (Finset.subset_univ _)
      (hT_star ▸ hmono_le i_star ⟨i, by omega⟩ hle)
  · intro i hi
    have hi_lt_t : i < t := by omega
    have hne : T ⟨i, by omega⟩ ≠ T ⟨i + 1, by omega⟩ := by
      intro hEq
      have hnbhd_self : closedNbhd J (T ⟨i, by omega⟩) ⊆ T ⟨i, by omega⟩ :=
        (hnbhd i hi_lt_t).trans (by rw [hEq])
      have hclosed : ∀ x y : Fin r, x ∈ T ⟨i, by omega⟩ → TwoSecReach J.edges x y →
          y ∈ T ⟨i, by omega⟩ := by
        intro x y hx hreach
        induction hreach with
        | refl => exact hx
        | @tail a b _ hab ih =>
          rcases hab with ⟨e, heJ, hae, hbe⟩
          exact hnbhd_self (mem_closedNbhdOf.2 (Or.inr ⟨e, heJ, hbe, a, ih, hae⟩))
      have hv0_mem : v₀ ∈ T ⟨i, by omega⟩ := by
        have hv0 : v₀ ∈ T ⟨0, Nat.zero_lt_succ t⟩ := by rw [hT0]; exact Finset.mem_singleton_self v₀
        exact hmono_le ⟨0, Nat.zero_lt_succ t⟩ ⟨i, by omega⟩ (Nat.zero_le _) hv0
      have hconn_univ : TwoSecConn J.edges Finset.univ := hTt ▸ hconn ⟨t, Nat.lt_succ_self t⟩
      have hTi_univ : T ⟨i, by omega⟩ = Finset.univ := by
        apply Finset.Subset.antisymm (Finset.subset_univ _)
        intro y _
        have hreach : TwoSecReach (J.edges.filter (fun e => e ⊆ Finset.univ)) v₀ y :=
          hconn_univ v₀ (Finset.mem_univ _) y (Finset.mem_univ _)
        exact hclosed v₀ y hv0_mem (twoSecReach_mono (Finset.filter_subset _ _) hreach)
      have hmem_stab : (⟨i, by omega⟩ : Fin (t + 1)) ∈ S_stab :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hTi_univ⟩
      have hle_min : i_star ≤ ⟨i, by omega⟩ := Finset.min'_le S_stab _ hmem_stab
      exact absurd hle_min (not_le_of_gt hi)
    -- Use 2-section connectedness of `T (i + 1)` to exhibit a crossing edge.
    have hssub : T ⟨i, by omega⟩ ⊂ T ⟨i + 1, by omega⟩ :=
      Finset.ssubset_iff_subset_ne.2 ⟨hmono i hi_lt_t, hne⟩
    rcases Finset.exists_of_ssubset hssub with ⟨y, hy1, hy0⟩
    have hv0_mem : v₀ ∈ T ⟨i, by omega⟩ := by
      have hv0 : v₀ ∈ T ⟨0, Nat.zero_lt_succ t⟩ := by rw [hT0]; exact Finset.mem_singleton_self v₀
      exact hmono_le ⟨0, Nat.zero_lt_succ t⟩ ⟨i, by omega⟩ (Nat.zero_le _) hv0
    have hreach : TwoSecReach (inducedEdges J (T ⟨i + 1, by omega⟩)) v₀ y :=
      hconn ⟨i + 1, by omega⟩ v₀ (hmono i hi_lt_t hv0_mem) y hy1
    rcases exists_crossing_of_twoSecReach hreach hv0_mem hy0 with
      ⟨a, ha0, b, hb0, ⟨e, he1, hae, hbe⟩⟩
    have he_not0 : e ∉ inducedEdges J (T ⟨i, by omega⟩) := fun h =>
      hb0 ((mem_inducedEdges.1 h).2 hbe)
    have hind_sub : inducedEdges J (T ⟨i, by omega⟩) ⊆ inducedEdges J (T ⟨i + 1, by omega⟩) :=
      inducedEdges_mono J (hmono i hi_lt_t)
    refine ⟨hne, ?_, ?_⟩
    · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨hind_sub, fun hEq => he_not0 (hEq ▸ he1)⟩)
    · exact ⟨a, mem_relBoundary.2 ⟨ha0, e, he1, he_not0, hae⟩⟩

/-- Transfer `TwoSecReach` forward along an injection `φ`. -/
private lemma twoSecReach_image {V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : Finset (Finset V)} (φ : V → W) {u v : V} (h : TwoSecReach F u v) :
    TwoSecReach (F.image (Finset.image φ)) (φ u) (φ v) := by
  induction h with
  | refl => exact twoSecReach_refl _ _
  | @tail x y _ hxy ih =>
    rcases hxy with ⟨e, he, hxe, hye⟩
    exact Relation.ReflTransGen.tail ih
      ⟨e.image φ, Finset.mem_image_of_mem _ he, Finset.mem_image_of_mem _ hxe,
        Finset.mem_image_of_mem _ hye⟩

/-- Transfer `TwoSecReach` backward along an injection `φ`. -/
private lemma twoSecReach_preimage {V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : Finset (Finset V)} {φ : V → W} (hφ : Function.Injective φ) {u v : V}
    (h : TwoSecReach (F.image (Finset.image φ)) (φ u) (φ v)) :
    TwoSecReach F u v := by
  -- Generalize endpoints so induction works cleanly.
  have haux : ∀ x y : W, TwoSecReach (F.image (Finset.image φ)) x y →
      ∀ u' : V, φ u' = x → ∃ v' : V, φ v' = y ∧ TwoSecReach F u' v' := by
    intro x y hxy
    induction hxy with
    | refl => intro u' hu'; exact ⟨u', hu', twoSecReach_refl _ _⟩
    | @tail a b _ hab ih =>
      intro u' hu'
      rcases ih u' hu' with ⟨a', ha', hua'⟩
      rcases hab with ⟨e', he', hae', hbe'⟩
      rcases Finset.mem_image.1 he' with ⟨e, heF, rfl⟩
      rcases Finset.mem_image.1 hae' with ⟨a'', ha''e, ha''eq⟩
      rcases Finset.mem_image.1 hbe' with ⟨b', hb'e, hb'eq⟩
      have ha_eq : a'' = a' := hφ (ha''eq.trans ha'.symm)
      subst ha_eq
      exact ⟨b', hb'eq, Relation.ReflTransGen.tail hua' ⟨e, heF, ha''e, hb'e⟩⟩
  rcases haux (φ u) (φ v) h u rfl with ⟨v', hv', huv'⟩
  have : v' = v := hφ hv'
  rwa [← this]

/-- Greedy independent-set packing in `H` using closed 2-section balls of radius `R`. -/
private lemma exists_greedy_ball_packing {k n Δ : ℕ} (hk : 1 ≤ k) (hΔ_pos : 1 ≤ Δ)
    (H : UniformHypergraph k (Fin n)) (hΔ : maxDegree H ≤ Δ) (R : ℕ) (Rset : Finset (Fin n)) :
    ∃ A : Finset (Fin n),
      A ⊆ Rset ∧
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → v ∉ closedBall H u R) ∧
      Rset.card ≤ A.card * (k * Δ) ^ R := by
  have haux : ∀ m : ℕ, ∀ S : Finset (Fin n), S.card = m →
      ∃ A : Finset (Fin n),
        A ⊆ S ∧
        (∀ u ∈ A, ∀ v ∈ A, u ≠ v → v ∉ closedBall H u R) ∧
        S.card ≤ A.card * (k * Δ) ^ R := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro S hm
      by_cases hS : S = ∅
      · exact ⟨∅, by simp [hS], by simp, by simp [hS]⟩
      · rcases Finset.nonempty_iff_ne_empty.2 hS with ⟨u, huS⟩
        let S' := S \ closedBall H u R
        have hu_ball : u ∈ closedBall H u R :=
          Finset.mem_filter.2 ⟨Finset.mem_univ u, twoSecDistLE_refl H.edges R u⟩
        have hS'_lt : S'.card < m := by
          have hssub : S' ⊂ S := Finset.ssubset_iff_subset_ne.2
            ⟨Finset.sdiff_subset, fun hEq => (Finset.mem_sdiff.1 (hEq ▸ huS)).2 hu_ball⟩
          exact hm ▸ Finset.card_lt_card hssub
        rcases ih S'.card hS'_lt S' rfl with ⟨A', hA'sub, hA'sep, hA'card⟩
        refine ⟨insert u A', ?_, ?_, ?_⟩
        · exact Finset.insert_subset huS (hA'sub.trans Finset.sdiff_subset)
        · intro x hx y hy hxy
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · rcases Finset.mem_insert.1 hy with rfl | hy'
            · exact absurd rfl hxy
            · exact (Finset.mem_sdiff.1 (hA'sub hy')).2
          · rcases Finset.mem_insert.1 hy with rfl | hy'
            · intro hmem
              have hxball : x ∈ closedBall H y R :=
                Finset.mem_filter.2 ⟨Finset.mem_univ x,
                  twoSecDistLE_symm (Finset.mem_filter.1 hmem).2⟩
              exact (Finset.mem_sdiff.1 (hA'sub hx')).2 hxball
            · exact hA'sep x hx' y hy' hxy
        · have hu_not_A' : u ∉ A' := fun h => (Finset.mem_sdiff.1 (hA'sub h)).2 hu_ball
          have hSsub : S ⊆ S' ∪ closedBall H u R := by
            intro x hx
            by_cases hxb : x ∈ closedBall H u R
            · exact Finset.mem_union_right _ hxb
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hxb⟩)
          have hball_le : (closedBall H u R).card ≤ (k * Δ) ^ R :=
            closedBall_card_le hk hΔ_pos H hΔ u R
          calc S.card
              ≤ (S' ∪ closedBall H u R).card := Finset.card_le_card hSsub
            _ ≤ S'.card + (closedBall H u R).card := Finset.card_union_le _ _
            _ ≤ A'.card * (k * Δ) ^ R + (k * Δ) ^ R := Nat.add_le_add hA'card hball_le
            _ = (A'.card + 1) * (k * Δ) ^ R := by ring
            _ = (insert u A').card * (k * Δ) ^ R := by rw [Finset.card_insert_of_notMem hu_not_A']
  exact haux Rset.card Rset rfl

end GadgetHelpers

/-! ## Section 4: Lemma 3.3 (Well-Separated `t`-Gadgets) -/

/-- Lemma 3.3 (Gadget Existence, Stabilization Structure, and `⌈δ n⌉` Well-Separated Copies):
for `n ≥ n₀(k, Δ, ε')`, every `H ∈ ℋ_n^(k)(Δ, ε', p₁)` contains `⌈δ n⌉` pairwise distance-`≥ D`
copies of a single canonical `t`-gadget type. -/
theorem exists_well_separated_gadgets
    {k n Δ : ℕ} {ε' p₁ : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n) (hp0 : 0 < p₁) (hp1 : p₁ < 1)
    (H : UniformHypergraph k (Fin n)) (hH : InFamilyH k n Δ ε' p₁ H) :
    HasWellSeparatedGadgets k n Δ ε' p₁ H := by
  unfold HasWellSeparatedGadgets
  set t := paramT ε'
  set K := paramK k Δ ε'
  set D := paramD k Δ ε'
  set m := Nat.ceil ((n : ℝ) ^ (-ε') * (n : ℝ))
  have hn24 : 24 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := by omega
  have ht41 : 41 ≤ t := paramT_ge hε0 hε1
  -- Step 1: Choose a concrete `t`-gadget `G v` for every vertex `v : Fin n`.
  let G : ∀ v : Fin n, ConcreteGadget k n t ε' p₁ H v K :=
    fun v => Classical.choice (exists_concrete_gadget hk hΔ hn2 hε0 hε1 hp0 hp1 H hH v)
  -- For each `v`, fix an equivalence `e_v : Fin (G v).T t .card ≃ (G v).T t` and embedding `emb v`.
  let rOf : Fin n → ℕ := fun v => ((G v).T ⟨t, Nat.lt_succ_self t⟩).card
  have hrK : ∀ v : Fin n, rOf v ≤ K := fun v => (G v).T_card_le
  have hr1 : ∀ v : Fin n, 1 ≤ rOf v := by
    intro v
    have h0 : v ∈ (G v).T ⟨0, Nat.zero_lt_succ t⟩ := by
      rw [(G v).T_zero]; exact Finset.mem_singleton_self v
    have hmono : ∀ j : ℕ, (hj : j ≤ t) → v ∈ (G v).T ⟨j, by omega⟩ := by
      intro j
      induction j with
      | zero => intro _; exact h0
      | succ j ih => intro hj; exact (G v).T_mono j (by omega) (ih (by omega))
    exact Finset.card_pos.2 ⟨v, hmono t (le_refl _)⟩
  let eqvOf : ∀ v : Fin n, Fin (rOf v) ≃ { x : Fin n // x ∈ (G v).T ⟨t, Nat.lt_succ_self t⟩ } :=
    fun v => ((G v).T ⟨t, Nat.lt_succ_self t⟩).equivFin.symm
  let embOf : ∀ v : Fin n, Fin (rOf v) → Fin n := fun v x => (eqvOf v x).val
  have hemb_inj : ∀ v : Fin n, Function.Injective (embOf v) := fun v x y hxy =>
    (eqvOf v).injective (Subtype.ext hxy)
  have hemb_img : ∀ v : Fin n, Finset.univ.image (embOf v) = (G v).T ⟨t, Nat.lt_succ_self t⟩ := by
    intro v
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, embOf]
    constructor
    · rintro ⟨a, rfl⟩; exact (eqvOf v a).property
    · intro hx; exact ⟨(eqvOf v).symm ⟨x, hx⟩, by simp⟩
  -- Canonical edge set on `Fin (rOf v)` and `Fin K`.
  let edgesOf : ∀ v : Fin n, Finset (Finset (Fin (rOf v))) := fun v =>
    (inducedEdges H ((G v).T ⟨t, Nat.lt_succ_self t⟩)).image
      (fun e => Finset.univ.filter (fun x : Fin (rOf v) => embOf v x ∈ e))
  have hedges_img : ∀ v : Fin n,
      (edgesOf v).image (Finset.image (embOf v)) =
        inducedEdges H ((G v).T ⟨t, Nat.lt_succ_self t⟩) := by
    intro v
    ext e
    simp only [edgesOf, Finset.mem_image]
    constructor
    · rintro ⟨e', ⟨e₀, he₀, rfl⟩, rfl⟩
      have hEq : (Finset.univ.filter (fun x : Fin (rOf v) => embOf v x ∈ e₀)).image (embOf v) = e₀ := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hxe, rfl⟩; exact hxe
        · intro hye
          have hyT : y ∈ (G v).T ⟨t, Nat.lt_succ_self t⟩ := (mem_inducedEdges.1 he₀).2 hye
          refine ⟨(eqvOf v).symm ⟨y, hyT⟩, ?_, ?_⟩
          · simpa [embOf] using hye
          · simp [embOf]
      rwa [hEq]
    · intro he
      refine ⟨Finset.univ.filter (fun x : Fin (rOf v) => embOf v x ∈ e), ⟨e, he, rfl⟩, ?_⟩
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hxe, rfl⟩; exact hxe
      · intro hye
        have hyT : y ∈ (G v).T ⟨t, Nat.lt_succ_self t⟩ := (mem_inducedEdges.1 he).2 hye
        refine ⟨(eqvOf v).symm ⟨y, hyT⟩, ?_, ?_⟩
        · simpa [embOf] using hye
        · simp [embOf]
  have hedges_card : ∀ v : Fin n, ∀ e ∈ edgesOf v, e.card = k := by
    intro v e he
    have he' : e.image (embOf v) ∈ inducedEdges H ((G v).T ⟨t, Nat.lt_succ_self t⟩) := by
      rw [← hedges_img v]; exact Finset.mem_image_of_mem _ he
    rw [← Finset.card_image_of_injective e (hemb_inj v)]
    exact H.edge_card _ (mem_inducedEdges.1 he').1
  -- Birth index of each `x : Fin K` in `(G v).T`.
  let birthOf : Fin n → (Fin K → Fin (t + 1)) := fun v x =>
    if hx : x.val < rOf v then
      let Sx : Finset (Fin (t + 1)) :=
        Finset.univ.filter (fun i => embOf v ⟨x.val, hx⟩ ∈ (G v).T i)
      have hne : Sx.Nonempty :=
        ⟨⟨t, Nat.lt_succ_self t⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (eqvOf v ⟨x.val, hx⟩).2⟩⟩
      Sx.min' hne
    else
      ⟨0, Nat.zero_lt_succ t⟩
  have hmem_T_iff_birth : ∀ (v : Fin n) (x : Fin (rOf v)) (i : Fin (t + 1)),
      embOf v x ∈ (G v).T i ↔ birthOf v ⟨x.val, lt_of_lt_of_le x.isLt (hrK v)⟩ ≤ i := by
    intro v x i
    simp only [birthOf, x.isLt, ↓reduceDIte]
    set Sx : Finset (Fin (t + 1)) := Finset.univ.filter (fun j => embOf v x ∈ (G v).T j)
    have hne : Sx.Nonempty :=
      ⟨⟨t, Nat.lt_succ_self t⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (eqvOf v x).2⟩⟩
    constructor
    · intro hmem
      exact Finset.min'_le Sx i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩)
    · intro hle
      have hmin_mem : embOf v x ∈ (G v).T (Sx.min' hne) :=
        (Finset.mem_filter.1 (Finset.min'_mem Sx hne)).2
      exact filtration_mono_le (G v).T_mono hle hmin_mem
  -- Step 2: Encode every vertex's gadget into a finite code space of cardinality `paramNgad`.
  let CodeType := Fin (K + 1) × (Fin K → Fin (t + 1)) × Finset (Finset (Fin K))
  let CodeSet : Finset CodeType :=
    (Finset.univ : Finset (Fin (K + 1))) ×ˢ
      ((Finset.univ : Finset (Fin K → Fin (t + 1))) ×ˢ (completeEdgesFinset k K).powerset)
  have hCodeSet_card : CodeSet.card = paramNgad k Δ ε' := by
    dsimp only [CodeSet]
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Finset.card_powerset, card_completeEdgesFinset]
    unfold paramNgad
    change (K + 1) * ((t + 1) ^ K * 2 ^ K.choose k) = (K + 1) * (t + 1) ^ K * 2 ^ K.choose k
    ring
  let encode : Fin n → CodeType := fun v =>
    (⟨rOf v, Nat.lt_succ_of_le (hrK v)⟩,
      birthOf v,
      (edgesOf v).image (Finset.image (Fin.castLE (hrK v))))
  have hencode_mem : ∀ v : Fin n, encode v ∈ CodeSet := by
    intro v
    refine Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Finset.mem_powerset]
    intro e he
    rcases Finset.mem_image.1 he with ⟨e₀, he₀, rfl⟩
    rw [mem_completeEdgesFinset, Finset.card_image_of_injective _ (Fin.castLE_injective (hrK v))]
    exact hedges_card v e₀ he₀
  -- Step 3: Pigeonhole on `CodeSet` to get `R*` with `n ≤ paramNgad * |R*|`.
  have hCode_ne : CodeSet.Nonempty := ⟨encode ⟨0, by omega⟩, hencode_mem ⟨0, by omega⟩⟩
  let fiber : CodeType → Finset (Fin n) := fun c => Finset.univ.filter (fun v => encode v = c)
  rcases Finset.exists_max_image CodeSet (fun c => (fiber c).card) hCode_ne with
    ⟨c_star, hc_star_mem, hc_star_max⟩
  let Rstar : Finset (Fin n) := fiber c_star
  have hRstar_card : n ≤ paramNgad k Δ ε' * Rstar.card := by
    have hsum : ∑ c ∈ CodeSet, (fiber c).card = n := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (f := encode) (s := (Finset.univ : Finset (Fin n))) (t := CodeSet)
        (fun v _ => hencode_mem v)
      simpa [fiber] using hpart.symm
    calc n = ∑ c ∈ CodeSet, (fiber c).card := hsum.symm
      _ ≤ ∑ _c ∈ CodeSet, Rstar.card := Finset.sum_le_sum fun c hc => hc_star_max c hc
      _ = CodeSet.card * Rstar.card := by simp
      _ = paramNgad k Δ ε' * Rstar.card := by rw [hCodeSet_card]
  have hRstar_ne : Rstar.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.card_empty, Nat.mul_zero] at hRstar_card
    omega
  rcases hRstar_ne with ⟨v_rep, hv_rep⟩
  have hc_rep : encode v_rep = c_star := (Finset.mem_filter.1 hv_rep).2
  -- Step 4: Define the canonical gadget `(r, J, v₀, T)` from `v_rep`.
  let r : ℕ := rOf v_rep
  let J : UniformHypergraph k (Fin r) :=
    { edges := edgesOf v_rep
      edge_card := hedges_card v_rep }
  let φ_rep : Fin r → Fin n := embOf v_rep
  have hφ_rep_inj : Function.Injective φ_rep := hemb_inj v_rep
  have hφ_rep_img : Finset.univ.image φ_rep = (G v_rep).T ⟨t, Nat.lt_succ_self t⟩ := hemb_img v_rep
  have hJ_img : J.edges.image (Finset.image φ_rep) =
      inducedEdges H ((G v_rep).T ⟨t, Nat.lt_succ_self t⟩) := hedges_img v_rep
  let v₀ : Fin r := (eqvOf v_rep).symm ⟨v_rep, by
    have hv0 : v_rep ∈ (G v_rep).T ⟨0, Nat.zero_lt_succ t⟩ := by
      rw [(G v_rep).T_zero]; exact Finset.mem_singleton_self v_rep
    have hmono : ∀ j : ℕ, (hj : j ≤ t) → v_rep ∈ (G v_rep).T ⟨j, by omega⟩ := by
      intro j
      induction j with
      | zero => intro _; exact hv0
      | succ j ih => intro hj; exact (G v_rep).T_mono j (by omega) (ih (by omega))
    exact hmono t (le_refl _)⟩
  have hφ_rep_v0 : φ_rep v₀ = v_rep := by simp [φ_rep, embOf, v₀]
  let T : Fin (t + 1) → Finset (Fin r) := fun i =>
    Finset.univ.filter (fun x : Fin r => birthOf v_rep ⟨x.val, lt_of_lt_of_le x.isLt (hrK v_rep)⟩ ≤ i)
  have hT_img_rep : ∀ i : Fin (t + 1), (T i).image φ_rep = (G v_rep).T i := by
    intro i
    ext y
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem_T_iff_birth v_rep x i).2 hx
    · intro hy
      have hmono_t : (G v_rep).T i ⊆ (G v_rep).T ⟨t, Nat.lt_succ_self t⟩ :=
        filtration_mono_le (G v_rep).T_mono (Nat.lt_succ_iff.1 i.isLt)
      refine ⟨(eqvOf v_rep).symm ⟨y, hmono_t hy⟩, ?_, by simp [φ_rep, embOf]⟩
      exact (hmem_T_iff_birth v_rep _ i).1 (by simpa [φ_rep, embOf] using hy)
  -- Verify canonical properties of `(J, v₀, T)` by transferring from `G v_rep` via `φ_rep`.
  have hT0 : T ⟨0, Nat.zero_lt_succ t⟩ = {v₀} := by
    ext x
    rw [Finset.mem_singleton]
    have hiff : x ∈ T ⟨0, Nat.zero_lt_succ t⟩ ↔ φ_rep x ∈ (T ⟨0, Nat.zero_lt_succ t⟩).image φ_rep :=
      (mem_image_iff_of_inj hφ_rep_inj).symm
    rw [hiff, hT_img_rep, (G v_rep).T_zero, Finset.mem_singleton, ← hφ_rep_v0]
    exact hφ_rep_inj.eq_iff
  have hTt : T ⟨t, Nat.lt_succ_self t⟩ = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    have hiff : x ∈ T ⟨t, Nat.lt_succ_self t⟩ ↔ φ_rep x ∈ (T ⟨t, Nat.lt_succ_self t⟩).image φ_rep :=
      (mem_image_iff_of_inj hφ_rep_inj).symm
    rw [hiff, hT_img_rep, ← hφ_rep_img]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hTmono : ∀ i (hi : i < t), T ⟨i, by omega⟩ ⊆ T ⟨i + 1, by omega⟩ := by
    intro i hi x hx
    have h1 : φ_rep x ∈ (G v_rep).T ⟨i, by omega⟩ := by
      rw [← hT_img_rep]; exact Finset.mem_image_of_mem _ hx
    have h2 : φ_rep x ∈ (T ⟨i + 1, by omega⟩).image φ_rep := by
      rw [hT_img_rep]; exact (G v_rep).T_mono i hi h1
    exact (mem_image_iff_of_inj hφ_rep_inj).1 h2
  have hTnbhd : ∀ i (hi : i < t), closedNbhd J (T ⟨i, by omega⟩) ⊆ T ⟨i + 1, by omega⟩ := by
    intro i hi x hx
    rcases mem_closedNbhdOf.1 hx with hxT | ⟨e, heJ, hxe, a, haT, hae⟩
    · exact hTmono i hi hxT
    · have heH : e.image φ_rep ∈ H.edges := by
        have hmem : e.image φ_rep ∈ inducedEdges H ((G v_rep).T ⟨t, Nat.lt_succ_self t⟩) := by
          rw [← hJ_img]; exact Finset.mem_image_of_mem _ heJ
        exact (mem_inducedEdges.1 hmem).1
      have ha_img : φ_rep a ∈ (G v_rep).T ⟨i, by omega⟩ := by
        rw [← hT_img_rep]; exact Finset.mem_image_of_mem _ haT
      have hx_nbhd : φ_rep x ∈ closedNbhd H ((G v_rep).T ⟨i, by omega⟩) :=
        mem_closedNbhdOf.2 (Or.inr ⟨e.image φ_rep, heH, Finset.mem_image_of_mem _ hxe,
          φ_rep a, ha_img, Finset.mem_image_of_mem _ hae⟩)
      have hx_next : φ_rep x ∈ (T ⟨i + 1, by omega⟩).image φ_rep := by
        rw [hT_img_rep]; exact (G v_rep).T_nbhd i hi hx_nbhd
      exact (mem_image_iff_of_inj hφ_rep_inj).1 hx_next
  have hJ_legal : IsLegal n ε' p₁ J.edges := by
    intro F hFJ hFne
    let F' := F.image (Finset.image φ_rep)
    have hF'sub : F' ⊆ H.edges := by
      intro e' he'
      rcases Finset.mem_image.1 he' with ⟨e, heF, rfl⟩
      have hmem : e.image φ_rep ∈ inducedEdges H ((G v_rep).T ⟨t, Nat.lt_succ_self t⟩) := by
        rw [← hJ_img]; exact Finset.mem_image_of_mem _ (hFJ heF)
      exact (mem_inducedEdges.1 hmem).1
    have hF'ne : F'.Nonempty := hFne.image _
    have hF'card : F'.card = F.card :=
      Finset.card_image_of_injective F (Finset.image_injective hφ_rep_inj)
    have hVeq : edgeVerts F' = (edgeVerts F).image φ_rep := by
      ext y
      simp only [F', mem_edgeVerts, Finset.mem_image]
      constructor
      · rintro ⟨e', ⟨e, heF, rfl⟩, hye'⟩
        rcases Finset.mem_image.1 hye' with ⟨x, hxe, rfl⟩
        exact ⟨x, ⟨e, heF, hxe⟩, rfl⟩
      · rintro ⟨x, ⟨e, heF, hxe⟩, rfl⟩
        exact ⟨e.image φ_rep, ⟨e, heF, rfl⟩, Finset.mem_image_of_mem _ hxe⟩
    have hVcard : (edgeVerts F').card = (edgeVerts F).card := by
      rw [hVeq, Finset.card_image_of_injective _ hφ_rep_inj]
    have hleg := hH.2 F' hF'sub hF'ne
    rwa [hF'card, hVcard] at hleg
  have hT_noHard : ∀ i : Fin (t + 1), NoHardExt n ε' p₁ J.edges (T i) := by
    intro i F ⟨hFJ, hFne, hFnot, hFreach⟩
    let F' := F.image (Finset.image φ_rep)
    have hF'sub : F' ⊆ H.edges := by
      intro e' he'
      rcases Finset.mem_image.1 he' with ⟨e, heF, rfl⟩
      have hmem : e.image φ_rep ∈ inducedEdges H ((G v_rep).T ⟨t, Nat.lt_succ_self t⟩) := by
        rw [← hJ_img]; exact Finset.mem_image_of_mem _ (hFJ heF)
      exact (mem_inducedEdges.1 hmem).1
    have hF'not : ∀ e' ∈ F', ¬ e' ⊆ (G v_rep).T i := by
      intro e' he' hsub
      rcases Finset.mem_image.1 he' with ⟨e, heF, rfl⟩
      rw [← hT_img_rep] at hsub
      exact hFnot e heF (fun x hxe => (mem_image_iff_of_inj hφ_rep_inj).1
        (hsub (Finset.mem_image_of_mem _ hxe)))
    have hVeq : edgeVerts F' = (edgeVerts F).image φ_rep := by
      ext y
      simp only [F', mem_edgeVerts, Finset.mem_image]
      constructor
      · rintro ⟨e', ⟨e, heF, rfl⟩, hye'⟩
        rcases Finset.mem_image.1 hye' with ⟨x, hxe, rfl⟩
        exact ⟨x, ⟨e, heF, hxe⟩, rfl⟩
      · rintro ⟨x, ⟨e, heF, hxe⟩, rfl⟩
        exact ⟨e.image φ_rep, ⟨e, heF, rfl⟩, Finset.mem_image_of_mem _ hxe⟩
    have hF'reach : ∀ y ∈ edgeVerts F', ∃ r' ∈ (G v_rep).T i, TwoSecReach F' r' y := by
      intro y hy
      rw [hVeq] at hy
      rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
      rcases hFreach x hx with ⟨u, hu, hux⟩
      exact ⟨φ_rep u, hT_img_rep i ▸ Finset.mem_image_of_mem _ hu, twoSecReach_image φ_rep hux⟩
    have heasy := (G v_rep).T_noHard i F' ⟨hF'sub, hFne.image _, hF'not, hF'reach⟩
    unfold IsEasyExt at heasy ⊢
    have hF'card : F'.card = F.card :=
      Finset.card_image_of_injective F (Finset.image_injective hφ_rep_inj)
    have hsdiff_eq : (edgeVerts F') \ (G v_rep).T i = ((edgeVerts F) \ T i).image φ_rep := by
      rw [hVeq, ← hT_img_rep, image_sdiff_of_inj hφ_rep_inj]
    have hsdiff_card : ((edgeVerts F') \ (G v_rep).T i).card = ((edgeVerts F) \ T i).card := by
      rw [hsdiff_eq, Finset.card_image_of_injective _ hφ_rep_inj]
    rwa [hF'card, hsdiff_card] at heasy
  have hT_conn : ∀ i : Fin (t + 1), TwoSecConn J.edges (T i) := by
    intro i u hu v hv
    have hu' : φ_rep u ∈ (G v_rep).T i := hT_img_rep i ▸ Finset.mem_image_of_mem _ hu
    have hv' : φ_rep v ∈ (G v_rep).T i := hT_img_rep i ▸ Finset.mem_image_of_mem _ hv
    have hreach := (G v_rep).T_conn i (φ_rep u) hu' (φ_rep v) hv'
    have hind_eq : H.edges.filter (fun e => e ⊆ (G v_rep).T i) =
        (J.edges.filter (fun e => e ⊆ T i)).image (Finset.image φ_rep) := by
      ext e'
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨he'H, he'sub⟩
        have hTi_sub_t : (G v_rep).T i ⊆ (G v_rep).T ⟨t, Nat.lt_succ_self t⟩ := by
          rw [← hT_img_rep i, ← hT_img_rep ⟨t, Nat.lt_succ_self t⟩, hTt]
          exact Finset.image_subset_image (Finset.subset_univ _)
        have he'_ind : e' ∈ inducedEdges H ((G v_rep).T ⟨t, Nat.lt_succ_self t⟩) :=
          mem_inducedEdges.2 ⟨he'H, he'sub.trans hTi_sub_t⟩
        rw [← hJ_img] at he'_ind
        rcases Finset.mem_image.1 he'_ind with ⟨e, heJ, rfl⟩
        refine ⟨e, ⟨heJ, fun x hxe => ?_⟩, rfl⟩
        have hx' : φ_rep x ∈ (T i).image φ_rep := hT_img_rep i ▸ he'sub (Finset.mem_image_of_mem _ hxe)
        exact (mem_image_iff_of_inj hφ_rep_inj).1 hx'
      · rintro ⟨e, ⟨heJ, hesub⟩, rfl⟩
        have he'_ind : e.image φ_rep ∈ inducedEdges H ((G v_rep).T ⟨t, Nat.lt_succ_self t⟩) := by
          rw [← hJ_img]; exact Finset.mem_image_of_mem _ heJ
        refine ⟨(mem_inducedEdges.1 he'_ind).1, ?_⟩
        rw [← hT_img_rep i]
        exact Finset.image_subset_image hesub
    rw [hind_eq] at hreach
    exact twoSecReach_preimage hφ_rep_inj hreach
  rcases exists_stabilization_index J v₀ T hT0 hTt hTmono hTnbhd hT_conn with
    ⟨t_star, ht_star, hstab_after, hstab_before⟩
  -- Step 5: Greedy ball packing on `Rstar` at radius `D + 2 * K`.
  rcases exists_greedy_ball_packing (by omega) hΔ H hH.1 (D + 2 * K) Rstar with
    ⟨A, hA_sub, hA_sep, hA_card⟩
  have hm_le_A : m ≤ A.card := by
    have hn_le_nat : n ≤ A.card * (paramNgad k Δ ε' * (k * Δ) ^ (D + 2 * K)) := by
      calc n ≤ paramNgad k Δ ε' * Rstar.card := hRstar_card
        _ ≤ paramNgad k Δ ε' * (A.card * (k * Δ) ^ (D + 2 * K)) := Nat.mul_le_mul_left _ hA_card
        _ = A.card * (paramNgad k Δ ε' * (k * Δ) ^ (D + 2 * K)) := by ring
    have hn_le_R : (n : ℝ) ≤
        (A.card : ℝ) * ((paramNgad k Δ ε' : ℝ) * (((k * Δ : ℕ) : ℝ) ^ (D + 2 * K))) := by
      exact_mod_cast hn_le_nat
    have hNg_le_ω : (paramNgad k Δ ε' : ℝ) * (((k * Δ : ℕ) : ℝ) ^ (D + 2 * K)) ≤ (n : ℝ) ^ ε' :=
      paramOmega0_ge_Ngad_ball.trans (omega_ge_paramOmega0 hε0 hn)
    have hn_le_Aω : (n : ℝ) ≤ (A.card : ℝ) * (n : ℝ) ^ ε' :=
      hn_le_R.trans (mul_le_mul_of_nonneg_left hNg_le_ω (by positivity))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hω_pos : (0 : ℝ) < (n : ℝ) ^ ε' := Real.rpow_pos_of_pos hn_pos ε'
    have hinv_le : (n : ℝ) ^ (-ε') * (n : ℝ) ≤ (A.card : ℝ) := by
      rw [Real.rpow_neg hn_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hn_le_Aω (inv_nonneg.2 hω_pos.le)
      calc ((n : ℝ) ^ ε')⁻¹ * (n : ℝ)
          ≤ ((n : ℝ) ^ ε')⁻¹ * ((A.card : ℝ) * (n : ℝ) ^ ε') := hmul
        _ = (A.card : ℝ) * (((n : ℝ) ^ ε')⁻¹ * (n : ℝ) ^ ε') := by ring
        _ = (A.card : ℝ) := by rw [inv_mul_cancel₀ hω_pos.ne', mul_one]
    exact Nat.ceil_le.2 hinv_le
  -- Step 6: Extract `m` vertices from `A` and construct `τ : Fin m → (Fin r → Fin n)`.
  let eqvA : Fin A.card ≃ { u : Fin n // u ∈ A } := A.equivFin.symm
  let pick : Fin m → Fin n := fun a => (eqvA ⟨a.val, lt_of_lt_of_le a.isLt hm_le_A⟩).val
  have hpick_mem_A : ∀ a : Fin m, pick a ∈ A := fun a => (eqvA _).property
  have hpick_inj : Function.Injective pick := by
    intro a b hab
    have hsub : (⟨a.val, lt_of_lt_of_le a.isLt hm_le_A⟩ : Fin A.card) =
        ⟨b.val, lt_of_lt_of_le b.isLt hm_le_A⟩ := eqvA.injective (Subtype.ext hab)
    exact Fin.ext (by simpa using congrArg Fin.val hsub)
  have hpick_enc : ∀ a : Fin m, encode (pick a) = encode v_rep := by
    intro a
    have hmem : pick a ∈ Rstar := hA_sub (hpick_mem_A a)
    exact (Finset.mem_filter.1 hmem).2.trans hc_rep.symm
  have hpick_r : ∀ a : Fin m, rOf (pick a) = r := by
    intro a
    have h1 := congrArg (fun p : CodeType => p.1.val) (hpick_enc a)
    simpa [encode, r] using h1
  have hpick_birth : ∀ a : Fin m, birthOf (pick a) = birthOf v_rep := by
    intro a
    have h1 := congrArg (fun p : CodeType => p.2.1) (hpick_enc a)
    simpa [encode] using h1
  let τ : Fin m → (Fin r → Fin n) := fun a x =>
    embOf (pick a) (Fin.cast (hpick_r a).symm x)
  have hτ_inj : ∀ a : Fin m, Function.Injective (τ a) := by
    intro a x y hxy
    have h1 := hemb_inj (pick a) hxy
    exact Fin.cast_injective _ h1
  have hτ_img : ∀ a : Fin m, Finset.univ.image (τ a) = (G (pick a)).T ⟨t, Nat.lt_succ_self t⟩ := by
    intro a
    rw [← hemb_img (pick a)]
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, τ]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨Fin.cast (hpick_r a).symm x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨Fin.cast (hpick_r a) x, by simp⟩
  have hτ_T_img : ∀ (a : Fin m) (i : Fin (t + 1)), (T i).image (τ a) = (G (pick a)).T i := by
    intro a i
    ext y
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, τ]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hbx : birthOf (pick a) ⟨(Fin.cast (hpick_r a).symm x).val,
          lt_of_lt_of_le (Fin.cast (hpick_r a).symm x).isLt (hrK (pick a))⟩ ≤ i := by
        simpa [hpick_birth a] using hx
      exact (hmem_T_iff_birth (pick a) (Fin.cast (hpick_r a).symm x) i).2 hbx
    · intro hy
      have hmono_t : (G (pick a)).T i ⊆ (G (pick a)).T ⟨t, Nat.lt_succ_self t⟩ :=
        filtration_mono_le (G (pick a)).T_mono (Nat.lt_succ_iff.1 i.isLt)
      let x₀ : Fin (rOf (pick a)) := (eqvOf (pick a)).symm ⟨y, hmono_t hy⟩
      refine ⟨Fin.cast (hpick_r a) x₀, ?_, ?_⟩
      · have hbx := (hmem_T_iff_birth (pick a) x₀ i).1 (by simpa [embOf, x₀] using hy)
        simpa [hpick_birth a] using hbx
      · simp [embOf, x₀]
  have hτ_edges : ∀ a : Fin m,
      inducedEdges H (Finset.univ.image (τ a)) = J.edges.image (Finset.image (τ a)) := by
    intro a
    rw [hτ_img a, ← hedges_img (pick a)]
    have hE_eq : (edgesOf (pick a)).image (Finset.image (Fin.castLE (hrK (pick a)))) =
        (edgesOf v_rep).image (Finset.image (Fin.castLE (hrK v_rep))) := by
      have h1 := congrArg (fun p : CodeType => p.2.2) (hpick_enc a)
      simpa [encode] using h1
    have hcast_eq : edgesOf (pick a) = (edgesOf v_rep).image (Finset.image (Fin.cast (hpick_r a).symm)) := by
      have hinj : Function.Injective (Finset.image (Fin.castLE (hrK (pick a)))) :=
        Finset.image_injective (Fin.castLE_injective (hrK (pick a)))
      apply Finset.image_injective hinj
      have hfun : Finset.image (Fin.castLE (hrK v_rep)) =
          Finset.image (Fin.castLE (hrK (pick a))) ∘ Finset.image (Fin.cast (hpick_r a).symm) := by
        funext e
        rw [Function.comp_apply, Finset.image_image]
        ext x
        simp only [Finset.mem_image, Function.comp_apply]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, Fin.ext rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, Fin.ext rfl⟩
      rw [hE_eq, hfun, ← Finset.image_image]
    have hfun2 : Finset.image (embOf (pick a)) ∘ Finset.image (Fin.cast (hpick_r a).symm) =
        Finset.image (τ a) := by
      funext e
      rw [Function.comp_apply, Finset.image_image]
      rfl
    rw [hcast_eq, ← hfun2, ← Finset.image_image]
  refine ⟨r, hr1 v_rep, hrK v_rep, J, v₀, T, t_star, ht_star,
    hJ_legal, hT0, hTt, hTmono, hTnbhd, hT_noHard, hstab_after, hstab_before,
    τ, hτ_inj, ?_, hτ_edges, ?_, ?_⟩
  · intro a
    rw [hτ_img a]
    exact (G (pick a)).T_noHard ⟨t, Nat.lt_succ_self t⟩
  · intro a
    rw [hτ_img a, hτ_T_img a ⟨t - 1, by omega⟩]
    have hsub : (G (pick a)).T ⟨t - 1, by omega⟩ ⊆ (G (pick a)).T ⟨t, Nat.lt_succ_self t⟩ := by
      have h := (G (pick a)).T_mono (t - 1) (by omega)
      convert h using 2
      ext; simp; omega
    have hnb : closedNbhd H ((G (pick a)).T ⟨t - 1, by omega⟩) ⊆
        (G (pick a)).T ⟨t, Nat.lt_succ_self t⟩ := by
      have h := (G (pick a)).T_nbhd (t - 1) (by omega)
      convert h using 2
      ext; simp; omega
    exact (filtration_interior_subset H hsub hnb).1
  · intro a b hab
    rw [hτ_img a, hτ_img b]
    intro x hx y hy r₀ hr₀ hd
    have hp_ne : pick a ≠ pick b := fun h => hab (hpick_inj h)
    have hp_not_ball : pick b ∉ closedBall H (pick a) (D + 2 * K) :=
      hA_sep (pick a) (hpick_mem_A a) (pick b) (hpick_mem_A b) hp_ne
    have hpa_mem : pick a ∈ (G (pick a)).T ⟨t, Nat.lt_succ_self t⟩ := by
      have h0 : pick a ∈ (G (pick a)).T ⟨0, Nat.zero_lt_succ t⟩ := by
        rw [(G (pick a)).T_zero]; exact Finset.mem_singleton_self _
      have hmono : ∀ j : ℕ, (hj : j ≤ t) → pick a ∈ (G (pick a)).T ⟨j, by omega⟩ := by
        intro j
        induction j with
        | zero => intro _; exact h0
        | succ j ih => intro hj; exact (G (pick a)).T_mono j (by omega) (ih (by omega))
      exact hmono t (le_refl _)
    have hpb_mem : pick b ∈ (G (pick b)).T ⟨t, Nat.lt_succ_self t⟩ := by
      have h0 : pick b ∈ (G (pick b)).T ⟨0, Nat.zero_lt_succ t⟩ := by
        rw [(G (pick b)).T_zero]; exact Finset.mem_singleton_self _
      have hmono : ∀ j : ℕ, (hj : j ≤ t) → pick b ∈ (G (pick b)).T ⟨j, by omega⟩ := by
        intro j
        induction j with
        | zero => intro _; exact h0
        | succ j ih => intro hj; exact (G (pick b)).T_mono j (by omega) (ih (by omega))
      exact hmono t (le_refl _)
    have hd1 : TwoSecDistLE H.edges K (pick a) x :=
      twoSecDistLE_of_twoSecConn ((G (pick a)).T_conn ⟨t, Nat.lt_succ_self t⟩)
        (G (pick a)).T_card_le hpa_mem hx
    have hd2 : TwoSecDistLE H.edges K y (pick b) :=
      twoSecDistLE_of_twoSecConn ((G (pick b)).T_conn ⟨t, Nat.lt_succ_self t⟩)
        (G (pick b)).T_card_le hy hpb_mem
    have hdtot : TwoSecDistLE H.edges (D + 2 * K) (pick a) (pick b) :=
      twoSecDistLE_mono (by omega : K + r₀ + K ≤ D + 2 * K)
        (twoSecDistLE_trans (twoSecDistLE_trans hd1 hd) hd2)
    exact hp_not_ball (Finset.mem_filter.2 ⟨Finset.mem_univ _, hdtot⟩)

end HypergraphSpanning1DensityUniversality
