module

public import Defs
public import PreEmbedDefs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

/-!
# CoverBound: Deterministic Rooted `k`-Graph Cover-Weight Lower Bound (Section 4.2, Lemma B)

Formalizes the uncoloured deterministic cover-weight lower bound (Lemma B):
- Heavy cover root set `X = { v : w_{q/2}(𝒞_v) ≥ 1 }` satisfies `|X| < δ n`.
- Pre-embedding `IsPreEmbedGood` supplies `(K, D)`-suitable `W` and `φ₀` with `X ⊆ φ₀(W_bullet)`.
- Rooted spanning-tree embedding count `≤ (Δ (k - 1)!)^t n^u` (and `n^{u - 1}` when pinned).
- Bridging weight bound `ω^{|B|} n^{u_W(B)} ≤ n^{\tilde{v}(B)} q^{|B|}` using distance shells.
- LLL weight sums `< 1/4` at every `z ∈ U` and `w ∈ V`, contradicting Lemma 4.1(2).
-/

@[expose] public section

namespace HypergraphSpanning1DensityUniversality

open scoped BigOperators Classical

/-! ## Section 1: Elementary Arithmetic and Parameter Bounds -/

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s ∪ t, f a ≤ (∑ a ∈ s, f a) + ∑ a ∈ t, f a := by
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun a _ _ => hf a)

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)

private lemma prod_le_prod_nonneg {α : Type*} [DecidableEq α]
    {s : Finset α} {f g : α → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hfgs : ∀ x ∈ s, f x ≤ g x := fun x hx => hfg x (Finset.mem_insert_of_mem hx)
    have hprod_nonneg : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg hfs
    exact mul_le_mul hga (ih hfs hfgs) hprod_nonneg (hfa.trans hga)

private lemma nat_mul_half_pow_le {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) * (1 / 2 : ℝ) ^ t ≤ 1 / 2 := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hstep : ((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1) ≤ (m : ℝ) * (1 / 2 : ℝ) ^ m := by
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
      nlinarith
    exact hstep.trans ih

private lemma geom_sum_Icc_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ s ∈ Finset.Icc 1 M, r ^ s ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  rw [le_div_iff₀ h1r]
  have hid : (∑ s ∈ Finset.Icc 1 M, r ^ s) * (1 - r) =
      if 1 ≤ M then r - r ^ (M + 1) else 0 := by
    induction M with
    | zero => simp
    | succ m ih =>
      by_cases hm : 1 ≤ m
      · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hIcc, Finset.sum_insert hnotmem, add_mul, ih, ite_eq_left hm,
          ite_eq_left (by omega : 1 ≤ m + 1), pow_succ (a := r) (n := m + 1)]
        ring
      · have hm0 : m = 0 := by omega
        subst hm0
        simp [pow_two]
        ring
  rw [hid]
  split_ifs
  · have : 0 ≤ r ^ (M + 1) := pow_nonneg hr0 _
    linarith
  · exact hr0

private lemma paramK_div_omega_le_half {k Δ n : ℕ} {ε' : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n) :
    (paramK k Δ ε' : ℝ) / ((n : ℝ) ^ ε') ≤ 1 / 2 := by
  set ω : ℝ := (n : ℝ) ^ ε'
  have hω_pos : 0 < ω := lt_of_lt_of_le (by norm_num) (omega_ge_two hε0 hε1 hn)
  rw [div_le_iff₀ hω_pos]
  have h64 : 64 * (paramS ε' : ℝ) ^ 2 * (paramK k Δ ε' : ℝ) ^ 4 ≤ ω :=
    paramOmega0_ge_64s2K4.trans (omega_ge_paramOmega0 hε0 hn)
  have hK2 : (2 : ℝ) ≤ (paramK k Δ ε' : ℝ) := by exact_mod_cast paramK_ge_two hk hΔ hε0 hε1
  have hs1 : (1 : ℝ) ≤ (paramS ε' : ℝ) := by exact_mod_cast paramS_pos hε0 hε1
  have hK4 : (paramK k Δ ε' : ℝ) ≤ (paramK k Δ ε' : ℝ) ^ 4 := by
    have : (paramK k Δ ε' : ℝ) ^ 1 ≤ (paramK k Δ ε' : ℝ) ^ 4 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    simpa using this
  have hs2 : (1 : ℝ) ≤ (paramS ε' : ℝ) ^ 2 := by nlinarith
  nlinarith

private lemma rho_bounds {k Δ n : ℕ} {ε' : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n) :
    let ω := (n : ℝ) ^ ε'
    let ρ₁ := 2 * (Δ : ℝ) * ((k - 1).factorial : ℝ) * (11 : ℝ) ^ k / ω
    let ρ₂ := 4 * (k : ℝ) * (Δ : ℝ) * ρ₁
    ρ₁ ≤ 1 / 128 ∧ ρ₂ ≤ 1 / 16 := by
  intro ω ρ₁ ρ₂
  have hω_pos : 0 < ω := lt_of_lt_of_le (by norm_num) (omega_ge_two hε0 hε1 hn)
  have h1000 : 1000 * (paramS ε' : ℝ) * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 * (paramK k Δ ε' : ℝ) ^ 2 *
      (11 : ℝ) ^ (2 * k) * (k.factorial : ℝ) ≤ ω :=
    paramOmega0_ge_1000fac.trans (omega_ge_paramOmega0 hε0 hn)
  have hs1 : (1 : ℝ) ≤ (paramS ε' : ℝ) := by exact_mod_cast paramS_pos hε0 hε1
  have hK1 : (1 : ℝ) ≤ (paramK k Δ ε' : ℝ) := by
    have := paramK_ge_two hk hΔ hε0 hε1; exact_mod_cast (by omega : 1 ≤ paramK k Δ ε')
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have h11 : (11 : ℝ) ^ k ≤ (11 : ℝ) ^ (2 * k) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hfac_eq : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
    have hnat : k * (k - 1).factorial = k.factorial := Nat.mul_factorial_pred (by omega)
    exact_mod_cast hnat
  have hfac_le : ((k - 1).factorial : ℝ) ≤ (k.factorial : ℝ) := by
    have : (k - 1).factorial ≤ k.factorial := Nat.factorial_le (by omega)
    exact_mod_cast this
  have hbase : 1000 * (Δ : ℝ) ^ 2 * (11 : ℝ) ^ k * (k.factorial : ℝ) ≤ ω := by
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hK2 : (1 : ℝ) ≤ (paramK k Δ ε' : ℝ) ^ 2 := by nlinarith
    have hsk : (1 : ℝ) ≤ (paramS ε' : ℝ) * (k : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hs1 hk2
    have hskK : (1 : ℝ) ≤ (paramS ε' : ℝ) * (k : ℝ) ^ 2 * (paramK k Δ ε' : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hsk hK2
    have hmul : 1000 * (Δ : ℝ) ^ 2 * (11 : ℝ) ^ k * (k.factorial : ℝ) ≤
        1000 * (paramS ε' : ℝ) * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 * (paramK k Δ ε' : ℝ) ^ 2 *
          (11 : ℝ) ^ (2 * k) * (k.factorial : ℝ) := by
      have hpos : 0 ≤ 1000 * (Δ : ℝ) ^ 2 * (k.factorial : ℝ) := by positivity
      calc 1000 * (Δ : ℝ) ^ 2 * (11 : ℝ) ^ k * (k.factorial : ℝ)
          = (1000 * (Δ : ℝ) ^ 2 * (k.factorial : ℝ)) * (1 * (11 : ℝ) ^ k) := by ring
        _ ≤ (1000 * (Δ : ℝ) ^ 2 * (k.factorial : ℝ)) *
              (((paramS ε' : ℝ) * (k : ℝ) ^ 2 * (paramK k Δ ε' : ℝ) ^ 2) * (11 : ℝ) ^ (2 * k)) := by
            gcongr
        _ = 1000 * (paramS ε' : ℝ) * (k : ℝ) ^ 2 * (Δ : ℝ) ^ 2 * (paramK k Δ ε' : ℝ) ^ 2 *
              (11 : ℝ) ^ (2 * k) * (k.factorial : ℝ) := by ring
    exact hmul.trans h1000
  constructor
  · show 2 * (Δ : ℝ) * ((k - 1).factorial : ℝ) * (11 : ℝ) ^ k / ω ≤ 1 / 128
    rw [div_le_iff₀ hω_pos]
    have hΔ2 : (Δ : ℝ) ≤ (Δ : ℝ) ^ 2 := by nlinarith
    have h1 : (Δ : ℝ) * ((k - 1).factorial : ℝ) * (11 : ℝ) ^ k ≤
        (Δ : ℝ) ^ 2 * (11 : ℝ) ^ k * (k.factorial : ℝ) := by
      calc (Δ : ℝ) * ((k - 1).factorial : ℝ) * (11 : ℝ) ^ k
          ≤ (Δ : ℝ) ^ 2 * (k.factorial : ℝ) * (11 : ℝ) ^ k := by gcongr
        _ = (Δ : ℝ) ^ 2 * (11 : ℝ) ^ k * (k.factorial : ℝ) := by ring
    linarith
  · show 4 * (k : ℝ) * (Δ : ℝ) * (2 * (Δ : ℝ) * ((k - 1).factorial : ℝ) * (11 : ℝ) ^ k / ω) ≤
        1 / 16
    have heq : 4 * (k : ℝ) * (Δ : ℝ) *
        (2 * (Δ : ℝ) * ((k - 1).factorial : ℝ) * (11 : ℝ) ^ k / ω) =
        8 * (Δ : ℝ) ^ 2 * (11 : ℝ) ^ k * (k.factorial : ℝ) / ω := by
      rw [← hfac_eq]; ring
    rw [heq, div_le_iff₀ hω_pos]
    linarith

/-! ## Section 2: 2-Section Components and Unrooted Component Counting -/

section Components

variable {V : Type*} [DecidableEq V]

/-- The 2-section vertex component of `v` in `E`. -/
private noncomputable def compVerts (E : Finset (Finset V)) (v : V) : Finset V :=
  (edgeVerts E).filter (fun u => TwoSecReach E v u)

/-- The 2-section edge component of `v` in `E`. -/
private noncomputable def compEdges (E : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  E.filter (fun e => e ⊆ compVerts E v)

/-- The finset of 2-section edge components of `E`. -/
private noncomputable def edgeComps (E : Finset (Finset V)) : Finset (Finset (Finset V)) :=
  (edgeVerts E).image (compEdges E)

/-- The number of 2-section components of `E` disjoint from vertex set `S`. -/
private noncomputable def unrootedComps (S : Finset V) (E : Finset (Finset V)) : ℕ :=
  ((edgeComps E).filter (fun B' => Disjoint (edgeVerts B') S)).card

omit [DecidableEq V] in
private lemma twoSecReach_of_mem_edge {E : Finset (Finset V)} {e : Finset V}
    (he : e ∈ E) {u v : V} (hu : u ∈ e) (hv : v ∈ e) :
    TwoSecReach E u v :=
  Relation.ReflTransGen.single ⟨e, he, hu, hv⟩

private lemma compVerts_eq_of_reach {E : Finset (Finset V)} {u v : V}
    (h : TwoSecReach E u v) : compVerts E u = compVerts E v := by
  ext x
  simp only [compVerts, Finset.mem_filter]
  exact ⟨fun ⟨hx, hux⟩ => ⟨hx, twoSecReach_trans (twoSecReach_symm h) hux⟩,
    fun ⟨hx, hvx⟩ => ⟨hx, twoSecReach_trans h hvx⟩⟩

private lemma compEdges_eq_of_reach {E : Finset (Finset V)} {u v : V}
    (h : TwoSecReach E u v) : compEdges E u = compEdges E v := by
  simp only [compEdges, compVerts_eq_of_reach h]

private lemma mem_compVerts_self {E : Finset (Finset V)} {v : V} (hv : v ∈ edgeVerts E) :
    v ∈ compVerts E v :=
  Finset.mem_filter.2 ⟨hv, twoSecReach_refl E v⟩

private lemma mem_compEdges_iff {E : Finset (Finset V)} {v : V} {e : Finset V}
    (he : e ∈ E) (he_ne : e.Nonempty) :
    e ∈ compEdges E v ↔ ∃ u ∈ e, TwoSecReach E v u := by
  simp only [compEdges, Finset.mem_filter, he, true_and]
  constructor
  · intro hsub
    rcases he_ne with ⟨u, hue⟩
    exact ⟨u, hue, (Finset.mem_filter.1 (hsub hue)).2⟩
  · rintro ⟨u, hue, hvu⟩ x hxe
    exact Finset.mem_filter.2
      ⟨mem_edgeVerts.2 ⟨e, he, hxe⟩, twoSecReach_trans hvu (twoSecReach_of_mem_edge he hue hxe)⟩

private lemma compEdges_subset (E : Finset (Finset V)) (v : V) : compEdges E v ⊆ E :=
  Finset.filter_subset _ _

private lemma edgeVerts_compEdges {E : Finset (Finset V)} (v : V) :
    edgeVerts (compEdges E v) = compVerts E v := by
  ext u
  rw [mem_edgeVerts, compVerts, Finset.mem_filter]
  constructor
  · rintro ⟨e, he, hue⟩
    exact Finset.mem_filter.1 ((Finset.mem_filter.1 he).2 hue)
  · rintro ⟨hu, hvu⟩
    rcases mem_edgeVerts.1 hu with ⟨e, he, hue⟩
    refine ⟨e, Finset.mem_filter.2 ⟨he, fun x hxe => ?_⟩, hue⟩
    exact Finset.mem_filter.2
      ⟨mem_edgeVerts.2 ⟨e, he, hxe⟩, twoSecReach_trans hvu (twoSecReach_of_mem_edge he hue hxe)⟩

private lemma twoSecReach_compEdges_of_reach {E : Finset (Finset V)} {v u w : V}
    (hvu : TwoSecReach E v u) (huw : TwoSecReach E u w) :
    TwoSecReach (compEdges E v) u w := by
  induction huw with
  | refl => exact twoSecReach_refl _ _
  | @tail x y hux hxy ih =>
    rcases hxy with ⟨e, he, hxe, hye⟩
    have hvx : TwoSecReach E v x := twoSecReach_trans hvu hux
    have he_mem : e ∈ compEdges E v := by
      refine Finset.mem_filter.2 ⟨he, fun z hze => ?_⟩
      exact Finset.mem_filter.2
        ⟨mem_edgeVerts.2 ⟨e, he, hze⟩, twoSecReach_trans hvx (twoSecReach_of_mem_edge he hxe hze)⟩
    exact Relation.ReflTransGen.tail ih ⟨e, he_mem, hxe, hye⟩

private lemma twoSecConn_compEdges {E : Finset (Finset V)} (v : V) :
    TwoSecConn (compEdges E v) (edgeVerts (compEdges E v)) := by
  intro u hu w hw
  have hfilt : (compEdges E v).filter (fun e => e ⊆ edgeVerts (compEdges E v)) = compEdges E v := by
    refine Finset.filter_true_of_mem fun e he x hxe => mem_edgeVerts.2 ⟨e, he, hxe⟩
  rw [hfilt]
  rw [edgeVerts_compEdges] at hu hw
  have hvu : TwoSecReach E v u := (Finset.mem_filter.1 hu).2
  have hvw : TwoSecReach E v w := (Finset.mem_filter.1 hw).2
  exact twoSecReach_compEdges_of_reach hvu (twoSecReach_trans (twoSecReach_symm hvu) hvw)

private lemma compEdges_nonempty {E : Finset (Finset V)} {v : V} (hv : v ∈ edgeVerts E) :
    (compEdges E v).Nonempty := by
  rcases mem_edgeVerts.1 hv with ⟨e, he, hve⟩
  refine ⟨e, Finset.mem_filter.2 ⟨he, fun x hxe => ?_⟩⟩
  exact Finset.mem_filter.2 ⟨mem_edgeVerts.2 ⟨e, he, hxe⟩, twoSecReach_of_mem_edge he hve hxe⟩

private lemma edgeComps_disjoint_verts {E : Finset (Finset V)}
    {B₁ B₂ : Finset (Finset V)} (h1 : B₁ ∈ edgeComps E) (h2 : B₂ ∈ edgeComps E) (hne : B₁ ≠ B₂) :
    Disjoint (edgeVerts B₁) (edgeVerts B₂) := by
  rcases Finset.mem_image.1 h1 with ⟨v₁, _, rfl⟩
  rcases Finset.mem_image.1 h2 with ⟨v₂, _, rfl⟩
  rw [edgeVerts_compEdges, edgeVerts_compEdges, Finset.disjoint_left]
  intro x hx₁ hx₂
  have hr1 : TwoSecReach E v₁ x := (Finset.mem_filter.1 hx₁).2
  have hr2 : TwoSecReach E v₂ x := (Finset.mem_filter.1 hx₂).2
  exact hne (compEdges_eq_of_reach (twoSecReach_trans hr1 (twoSecReach_symm hr2)))

private lemma edgeComps_disjoint_edges {E : Finset (Finset V)}
    (hE_ne : ∀ e ∈ E, e.Nonempty)
    {B₁ B₂ : Finset (Finset V)} (h1 : B₁ ∈ edgeComps E) (h2 : B₂ ∈ edgeComps E) (hne : B₁ ≠ B₂) :
    Disjoint B₁ B₂ := by
  have hdv := edgeComps_disjoint_verts h1 h2 hne
  rw [Finset.disjoint_left]
  intro e he1 he2
  rcases Finset.mem_image.1 h1 with ⟨v₁, _, rfl⟩
  have heE : e ∈ E := compEdges_subset E v₁ he1
  rcases hE_ne e heE with ⟨x, hxe⟩
  exact Finset.disjoint_left.1 hdv (mem_edgeVerts.2 ⟨e, he1, hxe⟩) (mem_edgeVerts.2 ⟨e, he2, hxe⟩)

private lemma edgeComps_biUnion_eq {E : Finset (Finset V)} (hE_ne : ∀ e ∈ E, e.Nonempty) :
    (edgeComps E).biUnion id = E := by
  ext e
  simp only [Finset.mem_biUnion, id_eq, edgeComps, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨v, _, rfl⟩, he⟩
    exact compEdges_subset E v he
  · intro he
    rcases hE_ne e he with ⟨v, hve⟩
    refine ⟨compEdges E v, ⟨v, mem_edgeVerts.2 ⟨e, he, hve⟩, rfl⟩, ?_⟩
    exact (mem_compEdges_iff he (hE_ne e he)).2 ⟨v, hve, twoSecReach_refl E v⟩

private lemma edgeComps_biUnion_verts {E : Finset (Finset V)} :
    (edgeComps E).biUnion edgeVerts = edgeVerts E := by
  ext u
  simp only [Finset.mem_biUnion, edgeComps, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨v, _, rfl⟩, hu⟩
    exact edgeVerts_mono (compEdges_subset E v) hu
  · intro hu
    refine ⟨compEdges E u, ⟨u, hu, rfl⟩, ?_⟩
    rw [edgeVerts_compEdges]
    exact mem_compVerts_self hu

private lemma sum_card_edgeComps {E : Finset (Finset V)} (hE_ne : ∀ e ∈ E, e.Nonempty) :
    ∑ B' ∈ edgeComps E, B'.card = E.card := by
  have h := Finset.card_biUnion (s := edgeComps E) (t := id)
    (fun B₁ h1 B₂ h2 hne => edgeComps_disjoint_edges hE_ne h1 h2 hne)
  rw [edgeComps_biUnion_eq hE_ne] at h
  exact h.symm

private lemma sum_card_edgeVerts_sdiff_edgeComps {E : Finset (Finset V)} (S : Finset V) :
    ∑ B' ∈ edgeComps E, (edgeVerts B' \ S).card = (edgeVerts E \ S).card := by
  have hbi : (edgeComps E).biUnion (fun B' => edgeVerts B' \ S) = edgeVerts E \ S := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_sdiff]
    rw [← edgeComps_biUnion_verts (E := E), Finset.mem_biUnion]
    exact ⟨fun ⟨B', hB', huB', huS⟩ => ⟨⟨B', hB', huB'⟩, huS⟩,
      fun ⟨⟨B', hB', huB'⟩, huS⟩ => ⟨B', hB', huB', huS⟩⟩
  have h := Finset.card_biUnion (s := edgeComps E) (t := fun B' => edgeVerts B' \ S)
    (fun B₁ h1 B₂ h2 hne =>
      (edgeComps_disjoint_verts h1 h2 hne).mono Finset.sdiff_subset Finset.sdiff_subset)
  rw [hbi] at h
  exact h.symm

private lemma twoSecReach_image_iff {E : Finset (Finset V)} {ψ : V → V}
    (hinj : Set.InjOn ψ (edgeVerts E : Set V)) {u v : V}
    (hu : u ∈ edgeVerts E) (hv : v ∈ edgeVerts E) :
    TwoSecReach (E.image (Finset.image ψ)) (ψ u) (ψ v) ↔ TwoSecReach E u v := by
  constructor
  · intro h
    suffices ∀ x y, TwoSecReach (E.image (Finset.image ψ)) x y →
        ∀ u ∈ edgeVerts E, ∀ v ∈ edgeVerts E, ψ u = x → ψ v = y → TwoSecReach E u v by
      exact this (ψ u) (ψ v) h u hu v hv rfl rfl
    intro x y hxy
    induction hxy with
    | refl =>
      intro u hu v hv h1 h2
      rw [hinj hu hv (h1.trans h2.symm)]
      exact twoSecReach_refl E v
    | @tail a b hxa hab ih =>
      intro u hu v hv h1 h2
      rcases hab with ⟨e', he', hae', hbe'⟩
      rcases Finset.mem_image.1 he' with ⟨e, he, rfl⟩
      rcases Finset.mem_image.1 hae' with ⟨a₀, ha₀e, rfl⟩
      rcases Finset.mem_image.1 hbe' with ⟨b₀, hb₀e, hb₀eq⟩
      have ha₀ : a₀ ∈ edgeVerts E := mem_edgeVerts.2 ⟨e, he, ha₀e⟩
      have hb₀ : b₀ ∈ edgeVerts E := mem_edgeVerts.2 ⟨e, he, hb₀e⟩
      have hbv : b₀ = v := hinj hb₀ hv (hb₀eq.trans h2.symm)
      subst hbv
      exact Relation.ReflTransGen.tail (ih u hu a₀ ha₀ h1 rfl) ⟨e, he, ha₀e, hb₀e⟩
  · intro h
    clear hu hv
    induction h with
    | refl => exact twoSecReach_refl _ _
    | @tail a b hua hab ih =>
      rcases hab with ⟨e, he, hae, hbe⟩
      exact Relation.ReflTransGen.tail ih
        ⟨e.image ψ, Finset.mem_image_of_mem _ he,
          Finset.mem_image_of_mem _ hae, Finset.mem_image_of_mem _ hbe⟩

private lemma edgeVerts_image_eq {E : Finset (Finset V)} (ψ : V → V) :
    edgeVerts (E.image (Finset.image ψ)) = (edgeVerts E).image ψ := by
  ext w
  rw [mem_edgeVerts, Finset.mem_image]
  constructor
  · rintro ⟨e', he', hwe'⟩
    rcases Finset.mem_image.1 he' with ⟨e, he, rfl⟩
    rcases Finset.mem_image.1 hwe' with ⟨v, hve, rfl⟩
    exact ⟨v, mem_edgeVerts.2 ⟨e, he, hve⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rcases mem_edgeVerts.1 hv with ⟨e, he, hve⟩
    exact ⟨e.image ψ, Finset.mem_image_of_mem _ he, Finset.mem_image_of_mem _ hve⟩

private lemma compVerts_image_eq {E : Finset (Finset V)} {ψ : V → V}
    (hinj : Set.InjOn ψ (edgeVerts E : Set V)) {v : V} (hv : v ∈ edgeVerts E) :
    compVerts (E.image (Finset.image ψ)) (ψ v) = (compVerts E v).image ψ := by
  ext w
  simp only [compVerts, Finset.mem_filter, edgeVerts_image_eq, Finset.mem_image]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hreach⟩
    exact ⟨u, ⟨hu, (twoSecReach_image_iff hinj hv hu).1 hreach⟩, rfl⟩
  · rintro ⟨u, ⟨hu, hreach⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, (twoSecReach_image_iff hinj hv hu).2 hreach⟩

private lemma compEdges_image_eq {E : Finset (Finset V)} {ψ : V → V}
    (hinj : Set.InjOn ψ (edgeVerts E : Set V)) {v : V} (hv : v ∈ edgeVerts E) :
    compEdges (E.image (Finset.image ψ)) (ψ v) = (compEdges E v).image (Finset.image ψ) := by
  ext e'
  simp only [compEdges, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hsub⟩
    refine ⟨e, ⟨he, fun x hxe => ?_⟩, rfl⟩
    have hxC := hsub (Finset.mem_image_of_mem ψ hxe)
    rw [compVerts_image_eq hinj hv] at hxC
    rcases Finset.mem_image.1 hxC with ⟨y, hy, hyx⟩
    have hxE : x ∈ edgeVerts E := mem_edgeVerts.2 ⟨e, he, hxe⟩
    have hyE : y ∈ edgeVerts E := (Finset.mem_filter.1 hy).1
    rwa [hinj hyE hxE hyx] at hy
  · rintro ⟨e, ⟨he, hsub⟩, rfl⟩
    refine ⟨⟨e, he, rfl⟩, ?_⟩
    rw [compVerts_image_eq hinj hv]
    exact Finset.image_subset_image hsub

private lemma unrootedComps_eq_of_iso {B C : Finset (Finset V)} {W W' : Finset V} {ψ : V → V}
    (hinj : Set.InjOn ψ (edgeVerts B : Set V))
    (hBC : B.image (Finset.image ψ) = C)
    (hmap_in : ∀ v ∈ edgeVerts B, v ∈ W → ψ v ∈ W')
    (hmap_out : ∀ v ∈ edgeVerts B, v ∉ W → ψ v ∉ W') :
    unrootedComps W B = unrootedComps W' C := by
  unfold unrootedComps
  refine Finset.card_bij (fun B' _ => B'.image (Finset.image ψ)) ?_ ?_ ?_
  · intro B' hB'
    rcases Finset.mem_filter.1 hB' with ⟨hcomp, hdisj⟩
    rcases Finset.mem_image.1 hcomp with ⟨v, hv, rfl⟩
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · rw [← hBC, ← compEdges_image_eq hinj hv]
      exact Finset.mem_image_of_mem _ (by rw [edgeVerts_image_eq]; exact Finset.mem_image_of_mem _ hv)
    · rw [edgeVerts_image_eq, Finset.disjoint_left]
      intro w hw hw'
      rcases Finset.mem_image.1 hw with ⟨u, hu, rfl⟩
      have huB : u ∈ edgeVerts B := edgeVerts_mono (compEdges_subset B v) hu
      have huW : u ∉ W := Finset.disjoint_left.1 hdisj hu
      exact hmap_out u huB huW hw'
  · intro B₁ h1 B₂ h2 heq
    have h1sub : B₁ ⊆ B := by
      rcases Finset.mem_image.1 (Finset.mem_filter.1 h1).1 with ⟨v, _, rfl⟩
      exact compEdges_subset B v
    have h2sub : B₂ ⊆ B := by
      rcases Finset.mem_image.1 (Finset.mem_filter.1 h2).1 with ⟨v, _, rfl⟩
      exact compEdges_subset B v
    ext e
    constructor
    · intro he1
      have hmem : e.image ψ ∈ B₂.image (Finset.image ψ) := by
        rw [← heq]; exact Finset.mem_image_of_mem _ he1
      rcases Finset.mem_image.1 hmem with ⟨e₂, he₂, he2eq⟩
      have hsame : e = e₂ := by
        ext x
        constructor
        · intro hx
          have : ψ x ∈ e₂.image ψ := by rw [he2eq]; exact Finset.mem_image_of_mem _ hx
          rcases Finset.mem_image.1 this with ⟨y, hy, hyx⟩
          have := hinj (mem_edgeVerts.2 ⟨e₂, h2sub he₂, hy⟩)
            (mem_edgeVerts.2 ⟨e, h1sub he1, hx⟩) hyx
          rwa [← this]
        · intro hx
          have : ψ x ∈ e.image ψ := by rw [← he2eq]; exact Finset.mem_image_of_mem _ hx
          rcases Finset.mem_image.1 this with ⟨y, hy, hyx⟩
          have := hinj (mem_edgeVerts.2 ⟨e, h1sub he1, hy⟩)
            (mem_edgeVerts.2 ⟨e₂, h2sub he₂, hx⟩) hyx
          rwa [← this]
      rwa [hsame]
    · intro he2
      have hmem : e.image ψ ∈ B₁.image (Finset.image ψ) := by
        rw [heq]; exact Finset.mem_image_of_mem _ he2
      rcases Finset.mem_image.1 hmem with ⟨e₁, he₁, he1eq⟩
      have hsame : e = e₁ := by
        ext x
        constructor
        · intro hx
          have : ψ x ∈ e₁.image ψ := by rw [he1eq]; exact Finset.mem_image_of_mem _ hx
          rcases Finset.mem_image.1 this with ⟨y, hy, hyx⟩
          have := hinj (mem_edgeVerts.2 ⟨e₁, h1sub he₁, hy⟩)
            (mem_edgeVerts.2 ⟨e, h2sub he2, hx⟩) hyx
          rwa [← this]
        · intro hx
          have : ψ x ∈ e.image ψ := by rw [← he1eq]; exact Finset.mem_image_of_mem _ hx
          rcases Finset.mem_image.1 this with ⟨y, hy, hyx⟩
          have := hinj (mem_edgeVerts.2 ⟨e, h2sub he2, hy⟩)
            (mem_edgeVerts.2 ⟨e₁, h1sub he₁, hx⟩) hyx
          rwa [← this]
      rwa [hsame]
  · intro C' hC'
    rcases Finset.mem_filter.1 hC' with ⟨hcomp, hdisj⟩
    rcases Finset.mem_image.1 hcomp with ⟨w, hw, rfl⟩
    rw [← hBC, edgeVerts_image_eq] at hw
    rcases Finset.mem_image.1 hw with ⟨v, hv, rfl⟩
    refine ⟨compEdges B v, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hv, ?_⟩, ?_⟩
    · rw [Finset.disjoint_left]
      intro u hu huW
      have huB : u ∈ edgeVerts B := edgeVerts_mono (compEdges_subset B v) hu
      have hwu : ψ u ∈ edgeVerts (compEdges C (ψ v)) := by
        rw [← hBC, compEdges_image_eq hinj hv, edgeVerts_image_eq]
        exact Finset.mem_image_of_mem _ hu
      exact Finset.disjoint_left.1 hdisj hwu (hmap_in u huB huW)
    · rw [← hBC, compEdges_image_eq hinj hv]

end Components

/-! ## Section 3: Sublemma A — Rooted Spanning-Tree Embedding Count -/

section RootedCount

/-- Maps supported on a single `k`-edge `e'` sending `a ∈ e'` to `x₀` and `e'` into `H.edges`. -/
private noncomputable def singleEdgeMaps {k n : ℕ} (H : UniformHypergraph k (Fin n))
    (e' : Finset (Fin n)) (a x₀ : Fin n) (hn0 : 0 < n) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun f : Fin n → Fin n =>
    (∀ u, u ∉ e' → f u = ⟨0, hn0⟩) ∧
    Set.InjOn f (e' : Set (Fin n)) ∧
    f a = x₀ ∧
    e'.image f ∈ H.edges

private lemma card_singleEdgeMaps_le {k n Δ : ℕ}
    (H : UniformHypergraph k (Fin n)) (hΔ : maxDegree H ≤ Δ)
    (e' : Finset (Fin n)) (he' : e'.card = k) (a : Fin n) (ha : a ∈ e')
    (x₀ : Fin n) (hn0 : 0 < n) :
    (singleEdgeMaps H e' a x₀ hn0).card ≤ Δ * (k - 1).factorial := by
  let incEdges := H.edges.filter (fun e => x₀ ∈ e)
  have hpart : singleEdgeMaps H e' a x₀ hn0 =
      incEdges.biUnion (fun e => (singleEdgeMaps H e' a x₀ hn0).filter (fun f => e'.image f = e)) := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_filter, incEdges]
    constructor
    · intro hf
      rcases (Finset.mem_filter.1 hf).2 with ⟨_, _, hfa, himg⟩
      refine ⟨e'.image f, ⟨himg, ?_⟩, hf, rfl⟩
      rw [← hfa]
      exact Finset.mem_image_of_mem f ha
    · rintro ⟨_, _, hf, _⟩
      exact hf
  rw [hpart]
  calc (incEdges.biUnion fun e =>
          (singleEdgeMaps H e' a x₀ hn0).filter (fun f => e'.image f = e)).card
      ≤ ∑ e ∈ incEdges, ((singleEdgeMaps H e' a x₀ hn0).filter (fun f => e'.image f = e)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ incEdges, (k - 1).factorial := by
        refine Finset.sum_le_sum fun e he => ?_
        rcases Finset.mem_filter.1 he with ⟨heH, hx₀e⟩
        have hcard1 : (e'.erase a).card = k - 1 := by rw [Finset.card_erase_of_mem ha, he']
        have hcard2 : (e.erase x₀).card = k - 1 := by
          rw [Finset.card_erase_of_mem hx₀e, H.edge_card e heH]
        let A := { u : Fin n // u ∈ e'.erase a }
        let B := { v : Fin n // v ∈ e.erase x₀ }
        have hcardAB : Fintype.card A = Fintype.card B := by
          simp only [A, B, Fintype.card_coe, hcard1, hcard2]
        let eAB : A ≃ B := Fintype.equivOfCardEq hcardAB
        have hcard_equiv : Fintype.card (A ≃ B) = (k - 1).factorial := by
          rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl A) eAB.symm), Fintype.card_perm]
          simp only [A, Fintype.card_coe, hcard1]
        let S := (singleEdgeMaps H e' a x₀ hn0).filter (fun f => e'.image f = e)
        have hle : S.card ≤ Fintype.card (A ≃ B) := by
          have hinj_to : ∃ φ : S → (A ≃ B), Function.Injective φ := by
            refine ⟨fun ⟨f, hf⟩ => ?_, ?_⟩
            · have hf1 := (Finset.mem_filter.1 hf).1
              have hf2 : e'.image f = e := (Finset.mem_filter.1 hf).2
              rcases (Finset.mem_filter.1 hf1).2 with ⟨_, hfinj, hfa, _⟩
              have hmaps : ∀ u : A, f u.1 ∈ e.erase x₀ := by
                intro u
                rcases Finset.mem_erase.1 u.2 with ⟨hne, hue'⟩
                refine Finset.mem_erase.2 ⟨?_, ?_⟩
                · intro hfx
                  exact hne (hfinj hue' ha (hfx.trans hfa.symm))
                · rw [← hf2]; exact Finset.mem_image_of_mem f hue'
              have hfinjA : Function.Injective (fun u : A => (⟨f u.1, hmaps u⟩ : B)) := by
                intro u₁ u₂ heq
                have hval : f u₁.1 = f u₂.1 := congrArg Subtype.val heq
                exact Subtype.ext (hfinj (Finset.mem_erase.1 u₁.2).2 (Finset.mem_erase.1 u₂.2).2 hval)
              exact Equiv.ofBijective (fun u : A => (⟨f u.1, hmaps u⟩ : B))
                ((Fintype.bijective_iff_injective_and_card _).2 ⟨hfinjA, hcardAB⟩)
            · intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
              apply Subtype.ext
              funext u
              rcases (Finset.mem_filter.1 (Finset.mem_filter.1 hf₁).1).2 with ⟨hzero1, _, hfa1, _⟩
              rcases (Finset.mem_filter.1 (Finset.mem_filter.1 hf₂).1).2 with ⟨hzero2, _, hfa2, _⟩
              by_cases hu : u ∈ e'
              · by_cases hua : u = a
                · subst hua; exact hfa1.trans hfa2.symm
                · have huA : u ∈ e'.erase a := Finset.mem_erase.2 ⟨hua, hu⟩
                  have hval := congrArg (fun g : A ≃ B => (g ⟨u, huA⟩).1) heq
                  simpa using hval
              · exact (hzero1 u hu).trans (hzero2 u hu).symm
          rcases hinj_to with ⟨φ, hφ⟩
          simpa using Fintype.card_le_of_injective φ hφ
        linarith
    _ = incEdges.card * (k - 1).factorial := by simp
    _ ≤ Δ * (k - 1).factorial :=
        Nat.mul_le_mul_right _ ((vertexDegree_le_maxDegree H x₀).trans hΔ)

/-- Valid embeddings `η : edgeVerts C' → Fin n` into `H` agreeing with `r₀` on `R`. -/
private noncomputable def rootedMaps {k n : ℕ} (H : UniformHypergraph k (Fin n))
    (C' : Finset (Finset (Fin n))) (R : Finset (Fin n)) (r₀ : Fin n → Fin n) (hn0 : 0 < n) :
    Finset (Fin n → Fin n) :=
  Finset.univ.filter fun η : Fin n → Fin n =>
    (∀ u, u ∉ edgeVerts C' → η u = ⟨0, hn0⟩) ∧
    Set.InjOn η (edgeVerts C' : Set (Fin n)) ∧
    (∀ e ∈ C', e.image η ∈ H.edges) ∧
    (∀ w ∈ edgeVerts C' ∩ R, η w = r₀ w)

private lemma twoSecReach_erase_or_hit' {V : Type*} [DecidableEq V]
    {C' : Finset (Finset V)} {e' : Finset V} {R : Finset V} {v r : V}
    (hr : r ∈ R) (hreach : TwoSecReach C' v r) :
    ∃ r' ∈ R ∪ e', TwoSecReach (C'.erase e') v r' := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨r, Finset.mem_union_left _ hr, twoSecReach_refl _ _⟩
  | @head a b hab hbr ih =>
    rcases hab with ⟨e, he, hae, hbe⟩
    by_cases hee' : e = e'
    · subst hee'
      exact ⟨a, Finset.mem_union_right _ hae, twoSecReach_refl _ _⟩
    · rcases ih with ⟨r', hr', hbr'⟩
      exact ⟨r', hr', Relation.ReflTransGen.head ⟨e, Finset.mem_erase.2 ⟨hee', he⟩, hae, hbe⟩ hbr'⟩

private lemma card_rootedMaps_le {k n Δ : ℕ}
    (hk : 1 ≤ k) (H : UniformHypergraph k (Fin n)) (hΔ : maxDegree H ≤ Δ) (hn0 : 0 < n) :
    ∀ (m : ℕ) (C' : Finset (Finset (Fin n))) (R : Finset (Fin n)) (r₀ : Fin n → Fin n),
      C'.card = m →
      (∀ e ∈ C', e.card = k) →
      (∀ v ∈ edgeVerts C', ∃ r ∈ R, TwoSecReach C' v r) →
      (rootedMaps H C' R r₀ hn0).card ≤ (Δ * (k - 1).factorial) ^ m := by
  intro m
  induction m with
  | zero =>
    intro C' R r₀ hcard _ _
    have hC0 : C' = ∅ := Finset.card_eq_zero.1 hcard
    subst hC0
    have hsub : rootedMaps H ∅ R r₀ hn0 ⊆ {fun _ => ⟨0, hn0⟩} := by
      intro η hη
      rw [Finset.mem_singleton]
      funext u
      exact (Finset.mem_filter.1 hη).2.1 u (by simp [edgeVerts])
    calc (rootedMaps H ∅ R r₀ hn0).card
        ≤ ({fun _ => ⟨0, hn0⟩} : Finset (Fin n → Fin n)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ = (Δ * (k - 1).factorial) ^ 0 := (pow_zero _).symm
  | succ m ih =>
    intro C' R r₀ hcard hkC hreach
    have hCne : C'.Nonempty := Finset.card_pos.1 (by omega)
    -- Pick any edge `e' ∈ C'` intersecting `R`
    have hex_e' : ∃ e' ∈ C', ∃ a ∈ e', a ∈ R := by
      rcases hCne with ⟨e₀, he₀⟩
      have he₀_ne : e₀.Nonempty := Finset.card_pos.1 (by rw [hkC e₀ he₀]; omega)
      rcases he₀_ne with ⟨v₀, hv₀⟩
      rcases hreach v₀ (mem_edgeVerts.2 ⟨e₀, he₀, hv₀⟩) with ⟨r, hrR, hv₀r⟩
      by_cases hre : r ∈ edgeVerts C'
      · rcases mem_edgeVerts.1 hre with ⟨e', he', hre'⟩
        exact ⟨e', he', r, hre', hrR⟩
      · -- `v₀ ∈ edgeVerts C'` and `r ∉ edgeVerts C'` with `TwoSecReach C' v₀ r` is impossible
        exfalso
        cases hv₀r with
        | refl => exact hre (mem_edgeVerts.2 ⟨e₀, he₀, hv₀⟩)
        | tail _ hstep =>
          rcases hstep with ⟨e, he, _, hre'⟩
          exact hre (mem_edgeVerts.2 ⟨e, he, hre'⟩)
    rcases hex_e' with ⟨e', he', a, hae', haR⟩
    let C'' := C'.erase e'
    let R' := R ∪ e'
    have hC''_card : C''.card = m := by rw [Finset.card_erase_of_mem he', hcard]; omega
    have hC''_k : ∀ e ∈ C'', e.card = k := fun e he => hkC e (Finset.mem_erase.1 he).2
    have hC''_reach : ∀ v ∈ edgeVerts C'', ∃ r' ∈ R', TwoSecReach C'' v r' := by
      intro v hv
      have hvC' : v ∈ edgeVerts C' := edgeVerts_mono (Finset.erase_subset e' C') hv
      rcases hreach v hvC' with ⟨r, hrR, hvr⟩
      exact twoSecReach_erase_or_hit' hrR hvr
    have hverts_eq : edgeVerts C' = e' ∪ edgeVerts C'' := by
      ext u
      simp only [mem_edgeVerts, Finset.mem_union, C'', Finset.mem_erase]
      constructor
      · rintro ⟨e, he, hue⟩
        by_cases hee' : e = e'
        · subst hee'; exact Or.inl hue
        · exact Or.inr ⟨e, ⟨hee', he⟩, hue⟩
      · rintro (hue' | ⟨e, ⟨_, he⟩, hue⟩)
        · exact ⟨e', he', hue'⟩
        · exact ⟨e, he, hue⟩
    let F_e := singleEdgeMaps H e' a (r₀ a) hn0
    let extR : (Fin n → Fin n) → (Fin n → Fin n) := fun f u => if u ∈ e' then f u else r₀ u
    let S_all := F_e.biUnion fun f =>
      (rootedMaps H C'' R' (extR f) hn0).image (fun η'' u => if u ∈ e' then f u else η'' u)
    have hsub : rootedMaps H C' R r₀ hn0 ⊆ S_all := by
      intro η hη
      rcases (Finset.mem_filter.1 hη).2 with ⟨hzero, hinj, hedges, hpin⟩
      let f : Fin n → Fin n := fun u => if u ∈ e' then η u else ⟨0, hn0⟩
      let η'' : Fin n → Fin n := fun u => if u ∈ edgeVerts C'' then η u else ⟨0, hn0⟩
      have hf_mem : f ∈ F_e := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
        · intro u hu; simp [f, hu]
        · intro u₁ hu₁ u₂ hu₂ heq
          have hu₁' : u₁ ∈ e' := hu₁
          have hu₂' : u₂ ∈ e' := hu₂
          simp only [f, ite_eq_left hu₁', ite_eq_left hu₂'] at heq
          exact hinj (mem_edgeVerts.2 ⟨e', he', hu₁'⟩) (mem_edgeVerts.2 ⟨e', he', hu₂'⟩) heq
        · simp only [f, ite_eq_left hae']
          exact hpin a (Finset.mem_inter.2 ⟨mem_edgeVerts.2 ⟨e', he', hae'⟩, haR⟩)
        · have himg : e'.image f = e'.image η :=
            Finset.image_congr fun u hu => by simp only [f, ite_eq_left (Finset.mem_coe.1 hu)]
          rw [himg]
          exact hedges e' he'
      have hη''_mem : η'' ∈ rootedMaps H C'' R' (extR f) hn0 := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
        · intro u hu; simp [η'', hu]
        · intro u₁ hu₁ u₂ hu₂ heq
          have hu₁' : u₁ ∈ edgeVerts C'' := hu₁
          have hu₂' : u₂ ∈ edgeVerts C'' := hu₂
          simp only [η'', ite_eq_left hu₁', ite_eq_left hu₂'] at heq
          exact hinj (edgeVerts_mono (Finset.erase_subset e' C') hu₁')
            (edgeVerts_mono (Finset.erase_subset e' C') hu₂') heq
        · intro e he
          have himg : e.image η'' = e.image η :=
            Finset.image_congr fun u hu => by
              simp only [η'', ite_eq_left (mem_edgeVerts.2 ⟨e, he, Finset.mem_coe.1 hu⟩)]
          rw [himg]
          exact hedges e (Finset.mem_erase.1 he).2
        · intro w hw
          rcases Finset.mem_inter.1 hw with ⟨hwC'', hwR'⟩
          simp only [η'', ite_eq_left hwC'', extR]
          by_cases hwe' : w ∈ e'
          · simp [f, hwe']
          · simp only [ite_eq_right hwe']
            have hwR : w ∈ R := (Finset.mem_union.1 hwR').resolve_right hwe'
            exact hpin w (Finset.mem_inter.2
              ⟨edgeVerts_mono (Finset.erase_subset e' C') hwC'', hwR⟩)
      refine Finset.mem_biUnion.2 ⟨f, hf_mem, Finset.mem_image.2 ⟨η'', hη''_mem, ?_⟩⟩
      funext u
      by_cases hue' : u ∈ e'
      · simp [f, hue']
      · simp only [ite_eq_right hue', η'']
        by_cases huC'' : u ∈ edgeVerts C''
        · simp [huC'']
        · simp only [ite_eq_right huC'']
          exact (hzero u (by rw [hverts_eq, Finset.mem_union]; tauto)).symm
    calc (rootedMaps H C' R r₀ hn0).card
        ≤ S_all.card := Finset.card_le_card hsub
      _ ≤ ∑ f ∈ F_e, ((rootedMaps H C'' R' (extR f) hn0).image
            (fun η'' u => if u ∈ e' then f u else η'' u)).card := Finset.card_biUnion_le
      _ ≤ ∑ f ∈ F_e, (rootedMaps H C'' R' (extR f) hn0).card :=
          Finset.sum_le_sum fun f _ => Finset.card_image_le
      _ ≤ ∑ _f ∈ F_e, (Δ * (k - 1).factorial) ^ m :=
          Finset.sum_le_sum fun f _ => ih C'' R' (extR f) hC''_card hC''_k hC''_reach
      _ = F_e.card * (Δ * (k - 1).factorial) ^ m := by simp
      _ ≤ (Δ * (k - 1).factorial) * (Δ * (k - 1).factorial) ^ m :=
          Nat.mul_le_mul_right _ (card_singleEdgeMaps_le H hΔ e' (hkC e' he') a hae' (r₀ a) hn0)
      _ = (Δ * (k - 1).factorial) ^ (m + 1) := (pow_succ' _ _).symm

/-- Generalized count when `C` has `R_base` pre-pinned and `R_free` free representatives so that
every vertex of `C` reaches `R_base ∪ R_free`. -/
private lemma card_rootedMaps_with_free_le {k n Δ : ℕ}
    (hk : 1 ≤ k) (H : UniformHypergraph k (Fin n)) (hΔ : maxDegree H ≤ Δ) (hn0 : 0 < n)
    (C : Finset (Finset (Fin n))) (hkC : ∀ e ∈ C, e.card = k)
    (R_base R_free : Finset (Fin n)) (r₀ : Fin n → Fin n)
    (hreach : ∀ v ∈ edgeVerts C, ∃ r ∈ R_base ∪ R_free, TwoSecReach C v r) :
    (rootedMaps H C R_base r₀ hn0).card ≤ (Δ * (k - 1).factorial) ^ C.card * n ^ R_free.card := by
  let extMap : (R_free → Fin n) → (Fin n → Fin n) :=
    fun g u => if h : u ∈ R_free then g ⟨u, h⟩ else r₀ u
  let allMaps := (Finset.univ : Finset (R_free → Fin n)).biUnion fun g =>
    rootedMaps H C (R_base ∪ R_free) (extMap g) hn0
  have hsub : rootedMaps H C R_base r₀ hn0 ⊆ allMaps := by
    intro η hη
    rcases (Finset.mem_filter.1 hη).2 with ⟨hzero, hinj, hedges, hpin⟩
    let g : R_free → Fin n := fun x => if x.1 ∈ R_base then r₀ x.1 else η x.1
    refine Finset.mem_biUnion.2 ⟨g, Finset.mem_univ g, ?_⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ η, hzero, hinj, hedges, ?_⟩
    intro w hw
    rcases Finset.mem_inter.1 hw with ⟨hwC, hwU⟩
    by_cases hwF : w ∈ R_free
    · simp only [extMap, dite_eq_left hwF, g]
      by_cases hwB : w ∈ R_base
      · simp only [ite_eq_left hwB]
        exact hpin w (Finset.mem_inter.2 ⟨hwC, hwB⟩)
      · simp [hwB]
    · simp only [extMap, dite_eq_right hwF]
      have hwB : w ∈ R_base := (Finset.mem_union.1 hwU).resolve_right hwF
      exact hpin w (Finset.mem_inter.2 ⟨hwC, hwB⟩)
  calc (rootedMaps H C R_base r₀ hn0).card
      ≤ allMaps.card := Finset.card_le_card hsub
    _ ≤ ∑ g : R_free → Fin n, (rootedMaps H C (R_base ∪ R_free) (extMap g) hn0).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _g : R_free → Fin n, (Δ * (k - 1).factorial) ^ C.card :=
        Finset.sum_le_sum fun g _ =>
          card_rootedMaps_le hk H hΔ hn0 C.card C (R_base ∪ R_free) (extMap g) rfl hkC hreach
    _ = Fintype.card (R_free → Fin n) * (Δ * (k - 1).factorial) ^ C.card := by simp
    _ = (Δ * (k - 1).factorial) ^ C.card * n ^ R_free.card := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, mul_comm]

end RootedCount

/-! ## Section 4: Sublemma B — Bridging Weight Bound -/

section BridgingBound

private lemma twoSecDistLE_mono_edges {V : Type*} [DecidableEq V]
    {E₁ E₂ : Finset (Finset V)} (h : E₁ ⊆ E₂) {r : ℕ} {u v : V}
    (hd : TwoSecDistLE E₁ r u v) : TwoSecDistLE E₂ r u v := by
  induction r generalizing v with
  | zero => exact hd
  | succ r ih =>
    rcases hd with hd | ⟨w, huw, hwv⟩
    · exact Or.inl (ih hd)
    · exact Or.inr ⟨w, ih huw, twoSecAdj_mono h hwv⟩

private lemma twoSecReach_cross_edge {V : Type*} [DecidableEq V]
    {E : Finset (Finset V)} {S : Finset V} {a b : V}
    (hreach : TwoSecReach E a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ e ∈ E, (∃ u ∈ e, u ∈ S) ∧ (∃ v ∈ e, v ∉ S) := by
  induction hreach with
  | refl => exact (hb ha).elim
  | @tail x y hax hxy ih =>
    by_cases hx : x ∈ S
    · rcases hxy with ⟨e, he, hxe, hye⟩
      exact ⟨e, he, ⟨x, hxe, hx⟩, ⟨y, hye, hb⟩⟩
    · exact ih hx

private lemma component_bridging_card_le {k n L : ℕ}
    (H : UniformHypergraph k (Fin n))
    (parts : Finset (Finset (Fin n)))
    (hdist : ∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → DistAtLeast H (2 * L + 1) P Q)
    (B : Finset (Finset (Fin n))) (hB_sub : B ⊆ H.edges)
    (hB_conn : TwoSecConn B (edgeVerts B))
    (partsB : Finset (Finset (Fin n)))
    (hpartsB_sub : partsB ⊆ parts)
    (hpartsB_meet : ∀ P ∈ partsB, (edgeVerts B ∩ P).Nonempty)
    (hpartsB_card : 2 ≤ partsB.card) :
    partsB.card * L ≤ B.card := by
  let shell : Finset (Fin n) → ℕ → Finset (Finset (Fin n)) := fun P j =>
    B.filter fun e =>
      (∃ u ∈ e, ∃ p ∈ P, TwoSecDistLE B j p u) ∧
      (∃ v ∈ e, ∀ p ∈ P, ¬ TwoSecDistLE B j p v)
  have hshell_ne : ∀ P ∈ partsB, ∀ j ∈ Finset.range L, (shell P j).Nonempty := by
    intro P hP j hj
    have hjL : j < L := Finset.mem_range.1 hj
    rcases hpartsB_meet P hP with ⟨p₀, hp₀⟩
    rcases Finset.mem_inter.1 hp₀ with ⟨hp₀B, hp₀P⟩
    have hexQ : ∃ Q ∈ partsB, Q ≠ P := by
      have hne : (partsB.erase P).Nonempty :=
        Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hP]; omega)
      rcases hne with ⟨Q, hQ⟩
      exact ⟨Q, (Finset.mem_erase.1 hQ).2, (Finset.mem_erase.1 hQ).1⟩
    rcases hexQ with ⟨Q, hQ, hQP⟩
    rcases hpartsB_meet Q hQ with ⟨q₀, hq₀⟩
    rcases Finset.mem_inter.1 hq₀ with ⟨hq₀B, hq₀Q⟩
    let S_j := (edgeVerts B).filter (fun v => ∃ p ∈ P, TwoSecDistLE B j p v)
    have hp₀S : p₀ ∈ S_j := Finset.mem_filter.2 ⟨hp₀B, p₀, hp₀P, twoSecDistLE_refl B j p₀⟩
    have hq₀S : q₀ ∉ S_j := by
      intro hmem
      rcases (Finset.mem_filter.1 hmem).2 with ⟨p, hpP, hdpq⟩
      exact hdist P (hpartsB_sub hP) Q (hpartsB_sub hQ) hQP.symm p hpP q₀ hq₀Q j
        (by omega) (twoSecDistLE_mono_edges hB_sub hdpq)
    have hfiltB : B.filter (fun e => e ⊆ edgeVerts B) = B :=
      Finset.filter_true_of_mem fun e he x hxe => mem_edgeVerts.2 ⟨e, he, hxe⟩
    have hreach : TwoSecReach B p₀ q₀ := by
      have := hB_conn p₀ hp₀B q₀ hq₀B
      rwa [hfiltB] at this
    rcases twoSecReach_cross_edge hreach hp₀S hq₀S with ⟨e, heB, ⟨u, hue, huS⟩, ⟨v, hve, hvS⟩⟩
    refine ⟨e, Finset.mem_filter.2 ⟨heB, ⟨u, hue, (Finset.mem_filter.1 huS).2⟩, ⟨v, hve, ?_⟩⟩⟩
    intro p hpP hdpv
    exact hvS (Finset.mem_filter.2 ⟨mem_edgeVerts.2 ⟨e, heB, hve⟩, p, hpP, hdpv⟩)
  have hshell_disj : ∀ a ∈ partsB ×ˢ Finset.range L, ∀ b ∈ partsB ×ˢ Finset.range L,
      a ≠ b → Disjoint (shell a.1 a.2) (shell b.1 b.2) := by
    intro ⟨P₁, j₁⟩ h1 ⟨P₂, j₂⟩ h2 hne
    rcases Finset.mem_product.1 h1 with ⟨hP₁, hj₁⟩
    rcases Finset.mem_product.1 h2 with ⟨hP₂, hj₂⟩
    have hj₁L : j₁ < L := Finset.mem_range.1 hj₁
    have hj₂L : j₂ < L := Finset.mem_range.1 hj₂
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases (Finset.mem_filter.1 he1).2 with ⟨⟨u₁, hu₁e, p₁, hp₁P, hd1⟩, ⟨v₁, hv₁e, hnd1⟩⟩
    rcases (Finset.mem_filter.1 he2).2 with ⟨⟨u₂, hu₂e, p₂, hp₂P, hd2⟩, ⟨v₂, hv₂e, hnd2⟩⟩
    have heB : e ∈ B := (Finset.mem_filter.1 he1).1
    by_cases hP : P₁ = P₂
    · subst hP
      have hjne : j₁ ≠ j₂ := fun hj => hne (by rw [hj])
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · have hstep : TwoSecDistLE B (j₁ + 1) p₁ v₂ :=
          Or.inr ⟨u₁, hd1, ⟨e, heB, hu₁e, hv₂e⟩⟩
        exact hnd2 p₁ hp₁P (twoSecDistLE_mono (by omega) hstep)
      · have hstep : TwoSecDistLE B (j₂ + 1) p₂ v₁ :=
          Or.inr ⟨u₂, hd2, ⟨e, heB, hu₂e, hv₁e⟩⟩
        exact hnd1 p₂ hp₂P (twoSecDistLE_mono (by omega) hstep)
    · have h1u : TwoSecDistLE B (j₁ + 1) p₁ u₂ :=
        Or.inr ⟨u₁, hd1, ⟨e, heB, hu₁e, hu₂e⟩⟩
      have h12 : TwoSecDistLE B (j₁ + 1 + j₂) p₁ p₂ :=
        twoSecDistLE_trans h1u (twoSecDistLE_symm hd2)
      exact hdist P₁ (hpartsB_sub hP₁) P₂ (hpartsB_sub hP₂) hP p₁ hp₁P p₂ hp₂P
        (j₁ + 1 + j₂) (by omega) (twoSecDistLE_mono_edges hB_sub h12)
  have hbi_sub : (partsB ×ˢ Finset.range L).biUnion (fun x => shell x.1 x.2) ⊆ B := by
    intro e he
    rcases Finset.mem_biUnion.1 he with ⟨_, _, he'⟩
    exact (Finset.mem_filter.1 he').1
  calc partsB.card * L
      = (partsB ×ˢ Finset.range L).card := by rw [Finset.card_product, Finset.card_range]
    _ = ∑ _x ∈ partsB ×ˢ Finset.range L, 1 := by simp
    _ ≤ ∑ x ∈ partsB ×ˢ Finset.range L, (shell x.1 x.2).card :=
        Finset.sum_le_sum fun x hx =>
          Finset.card_pos.2 (hshell_ne x.1 (Finset.mem_product.1 hx).1 x.2 (Finset.mem_product.1 hx).2)
    _ = ((partsB ×ˢ Finset.range L).biUnion (fun x => shell x.1 x.2)).card :=
        (Finset.card_biUnion hshell_disj).symm
    _ ≤ B.card := Finset.card_le_card hbi_sub

private lemma bridging_weight_component {k n Δ : ℕ} {ε' p₁ : ℝ}
    (_hk : 3 ≤ k) (_hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n) (hp0 : 0 < p₁)
    (H : UniformHypergraph k (Fin n)) (hH : InFamilyH k n Δ ε' p₁ H)
    (parts : Finset (Finset (Fin n)))
    (hparts : ∀ P ∈ parts, 1 ≤ P.card ∧ P.card ≤ paramK k Δ ε' ∧ NoHardExt n ε' p₁ H.edges P)
    (hdist : ∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → DistAtLeast H (paramD k Δ ε') P Q)
    (B : Finset (Finset (Fin n))) (hB_sub : B ⊆ H.edges) (hB_ne : B.Nonempty)
    (hB_notW : ∀ e ∈ B, ¬ e ⊆ parts.biUnion id)
    (hB_conn : TwoSecConn B (edgeVerts B)) :
    let W := parts.biUnion id
    let ω := (n : ℝ) ^ ε'
    let q := p₁ / ω ^ 6
    ω ^ B.card * (n : ℝ) ^ (if Disjoint (edgeVerts B) W then 1 else 0) ≤
      (n : ℝ) ^ (edgeVerts B \ W).card * q ^ B.card := by
  intro W ω q
  have hn24 : 24 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hω_ge2 : (2 : ℝ) ≤ ω := omega_ge_two hε0 hε1 hn
  have hω_pos : 0 < ω := by linarith
  have hω_ge1 : (1 : ℝ) ≤ ω := by linarith
  have hq_mul : q ^ B.card * (ω ^ 6) ^ B.card = p₁ ^ B.card := by
    rw [← mul_pow, div_mul_cancel₀ _ (pow_ne_zero 6 hω_pos.ne')]
  have hω6 : (ω ^ 6) ^ B.card = ω ^ (6 * B.card) := by rw [← pow_mul]
  let partsB := parts.filter (fun P => (edgeVerts B ∩ P).Nonempty)
  have hdisj_iff : Disjoint (edgeVerts B) W ↔ partsB = ∅ := by
    rw [Finset.disjoint_left, Finset.eq_empty_iff_forall_notMem]
    simp only [partsB, Finset.mem_filter, Finset.Nonempty, Finset.mem_inter, W, Finset.mem_biUnion,
      id_eq]
    constructor
    · intro h P ⟨hP, ⟨x, hxB, hxP⟩⟩
      exact h hxB ⟨P, hP, hxP⟩
    · intro h x hxB ⟨P, hP, hxP⟩
      exact h P ⟨hP, x, hxB, hxP⟩
  by_cases h0 : partsB.card = 0
  · have hpe : partsB = ∅ := Finset.card_eq_zero.1 h0
    have hdisj : Disjoint (edgeVerts B) W := hdisj_iff.2 hpe
    rw [ite_eq_left hdisj, pow_one, Finset.sdiff_eq_self_of_disjoint hdisj]
    have hleg := hH.2 B hB_sub hB_ne
    have hmul : (ω ^ B.card * (n : ℝ)) * ω ^ (6 * B.card) ≤
        ((n : ℝ) ^ (edgeVerts B).card * q ^ B.card) * ω ^ (6 * B.card) := by
      have hrhs : ((n : ℝ) ^ (edgeVerts B).card * q ^ B.card) * ω ^ (6 * B.card) =
          (n : ℝ) ^ (edgeVerts B).card * p₁ ^ B.card := by
        rw [mul_assoc, ← hω6, hq_mul]
      rw [hrhs]
      calc (ω ^ B.card * (n : ℝ)) * ω ^ (6 * B.card)
          = ω ^ (7 * B.card) * (n : ℝ) := by
              rw [mul_right_comm, ← pow_add]; congr 2; omega
        _ ≤ ω ^ (8 * B.card) * (n : ℝ) := by
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hω_ge1 (by omega)) hn_pos.le
        _ ≤ (n : ℝ) ^ (edgeVerts B).card * p₁ ^ B.card := hleg
    exact le_of_mul_le_mul_right hmul (pow_pos hω_pos _)
  · have hndisj : ¬ Disjoint (edgeVerts B) W := fun hd => h0 (by rw [hdisj_iff.1 hd]; simp)
    rw [ite_eq_right hndisj, pow_zero, mul_one]
    by_cases h1 : partsB.card = 1
    · rcases Finset.card_eq_one.1 h1 with ⟨P, hPeq⟩
      have hPmem : P ∈ partsB := by rw [hPeq]; exact Finset.mem_singleton_self P
      rcases Finset.mem_filter.1 hPmem with ⟨hPparts, hPmeet⟩
      have hsdiff_eq : edgeVerts B \ W = edgeVerts B \ P := by
        ext x
        simp only [Finset.mem_sdiff, W, Finset.mem_biUnion, id_eq]
        constructor
        · rintro ⟨hxB, hxW⟩
          exact ⟨hxB, fun hxP => hxW ⟨P, hPparts, hxP⟩⟩
        · rintro ⟨hxB, hxP⟩
          refine ⟨hxB, fun ⟨Q, hQparts, hxQ⟩ => ?_⟩
          have hQmem : Q ∈ partsB := Finset.mem_filter.2 ⟨hQparts, ⟨x, Finset.mem_inter.2 ⟨hxB, hxQ⟩⟩⟩
          rw [hPeq, Finset.mem_singleton] at hQmem
          exact hxP (hQmem ▸ hxQ)
      rw [hsdiff_eq]
      have hext : IsExtension H.edges P B := by
        refine ⟨hB_sub, hB_ne, fun e he heP => hB_notW e he (heP.trans (Finset.subset_biUnion_of_mem id hPparts)), ?_⟩
        intro v hv
        rcases hPmeet with ⟨r, hr⟩
        rcases Finset.mem_inter.1 hr with ⟨hrB, hrP⟩
        have hfiltB : B.filter (fun e => e ⊆ edgeVerts B) = B :=
          Finset.filter_true_of_mem fun e he x hxe => mem_edgeVerts.2 ⟨e, he, hxe⟩
        have hr_reach := hB_conn r hrB v hv
        rw [hfiltB] at hr_reach
        exact ⟨r, hrP, hr_reach⟩
      have heasy : ω ^ (7 * B.card) ≤ (n : ℝ) ^ (edgeVerts B \ P).card * p₁ ^ B.card :=
        (hparts P hPparts).2.2 B hext
      have hmul : ω ^ B.card * ω ^ (6 * B.card) ≤
          ((n : ℝ) ^ (edgeVerts B \ P).card * q ^ B.card) * ω ^ (6 * B.card) := by
        rw [← pow_add, mul_assoc, ← hω6, hq_mul]
        have : B.card + 6 * B.card = 7 * B.card := by omega
        rw [this]
        exact heasy
      exact le_of_mul_le_mul_right hmul (pow_pos hω_pos _)
    · have hge2 : 2 ≤ partsB.card := by omega
      let L := Nat.ceil ((2 * (paramK k Δ ε' : ℝ)) / ε')
      have hB_ge : partsB.card * L ≤ B.card :=
        component_bridging_card_le H parts hdist B hB_sub hB_conn partsB
          (Finset.filter_subset _ _) (fun P hP => (Finset.mem_filter.1 hP).2) hge2
      have hK_le : (edgeVerts B ∩ W).card ≤ paramK k Δ ε' * partsB.card := by
        have hsub : edgeVerts B ∩ W ⊆ partsB.biUnion id := by
          intro x hx
          rcases Finset.mem_inter.1 hx with ⟨hxB, hxW⟩
          rcases Finset.mem_biUnion.1 hxW with ⟨P, hPparts, hxP⟩
          exact Finset.mem_biUnion.2
            ⟨P, Finset.mem_filter.2 ⟨hPparts, ⟨x, Finset.mem_inter.2 ⟨hxB, hxP⟩⟩⟩, hxP⟩
        calc (edgeVerts B ∩ W).card
            ≤ (partsB.biUnion id).card := Finset.card_le_card hsub
          _ ≤ ∑ P ∈ partsB, P.card := Finset.card_biUnion_le
          _ ≤ ∑ _P ∈ partsB, paramK k Δ ε' :=
              Finset.sum_le_sum fun P hP => (hparts P (Finset.mem_filter.1 hP).1).2.1
          _ = partsB.card * paramK k Δ ε' := by simp
          _ = paramK k Δ ε' * partsB.card := Nat.mul_comm _ _
      have hverts_le : (edgeVerts B).card ≤ (edgeVerts B \ W).card + paramK k Δ ε' * partsB.card := by
        have hadd := Finset.card_sdiff_add_card_inter (edgeVerts B) W
        omega
      have hpow_absorb : (n : ℝ) ^ (paramK k Δ ε' * partsB.card) ≤ ω ^ B.card := by
        have hL_ge : (2 * (paramK k Δ ε' : ℝ)) / ε' ≤ (L : ℝ) := Nat.le_ceil _
        have hexp : ((paramK k Δ ε' * partsB.card : ℕ) : ℝ) ≤ ε' * (B.card : ℝ) := by
          have hB_ge' : (partsB.card : ℝ) * (L : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB_ge
          have hmul : (2 * (paramK k Δ ε' : ℝ)) ≤ ε' * (L : ℝ) := by
            have := (div_le_iff₀ hε0).1 hL_ge
            linarith
          have hK0 : (0 : ℝ) ≤ (paramK k Δ ε' : ℝ) := by positivity
          have hp0' : (0 : ℝ) ≤ (partsB.card : ℝ) := by positivity
          push_cast
          nlinarith
        calc (n : ℝ) ^ (paramK k Δ ε' * partsB.card)
            = (n : ℝ) ^ ((paramK k Δ ε' * partsB.card : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (n : ℝ) ^ (ε' * (B.card : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp
          _ = ((n : ℝ) ^ ε') ^ (B.card : ℝ) := Real.rpow_mul hn_pos.le _ _
          _ = ω ^ B.card := Real.rpow_natCast _ _
      have hleg := hH.2 B hB_sub hB_ne
      have hmul : ω ^ B.card * ω ^ (7 * B.card) ≤
          ((n : ℝ) ^ (edgeVerts B \ W).card * q ^ B.card) * ω ^ (7 * B.card) := by
        calc ω ^ B.card * ω ^ (7 * B.card)
            = ω ^ (8 * B.card) * 1 := by rw [← pow_add, mul_one]; congr 1; omega
          _ ≤ ω ^ (8 * B.card) * (n : ℝ) := by gcongr
          _ ≤ (n : ℝ) ^ (edgeVerts B).card * p₁ ^ B.card := hleg
          _ ≤ (n : ℝ) ^ ((edgeVerts B \ W).card + paramK k Δ ε' * partsB.card) * p₁ ^ B.card := by
              gcongr
          _ = (n : ℝ) ^ (edgeVerts B \ W).card * (n : ℝ) ^ (paramK k Δ ε' * partsB.card) *
                p₁ ^ B.card := by rw [pow_add]
          _ ≤ (n : ℝ) ^ (edgeVerts B \ W).card * ω ^ B.card * p₁ ^ B.card := by
              gcongr
          _ = ((n : ℝ) ^ (edgeVerts B \ W).card * q ^ B.card) * ω ^ (7 * B.card) := by
              rw [← hq_mul, hω6]
              have h7 : ω ^ (7 * B.card) = ω ^ B.card * ω ^ (6 * B.card) := by
                rw [← pow_add]; congr 1; omega
              rw [h7]; ring
      exact le_of_mul_le_mul_right hmul (pow_pos hω_pos _)

private lemma bridging_weight_bound {k n Δ : ℕ} {ε' p₁ : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n) (hp0 : 0 < p₁)
    (H : UniformHypergraph k (Fin n)) (hH : InFamilyH k n Δ ε' p₁ H)
    (parts : Finset (Finset (Fin n)))
    (hparts : ∀ P ∈ parts, 1 ≤ P.card ∧ P.card ≤ paramK k Δ ε' ∧ NoHardExt n ε' p₁ H.edges P)
    (hdist : ∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → DistAtLeast H (paramD k Δ ε') P Q)
    (B : Finset (Finset (Fin n))) (hB_sub : B ⊆ H.edges)
    (hB_notW : ∀ e ∈ B, ¬ e ⊆ parts.biUnion id) :
    let W := parts.biUnion id
    let ω := (n : ℝ) ^ ε'
    let q := p₁ / ω ^ 6
    ω ^ B.card * (n : ℝ) ^ (unrootedComps W B) ≤
      (n : ℝ) ^ (edgeVerts B \ W).card * q ^ B.card := by
  intro W ω q
  have hB_ne_edge : ∀ e ∈ B, e.Nonempty := fun e he =>
    Finset.card_pos.1 (by rw [H.edge_card e (hB_sub he)]; omega)
  have hsum_e : ∑ B' ∈ edgeComps B, B'.card = B.card := sum_card_edgeComps hB_ne_edge
  have hsum_v : ∑ B' ∈ edgeComps B, (edgeVerts B' \ W).card = (edgeVerts B \ W).card :=
    sum_card_edgeVerts_sdiff_edgeComps W
  have hsum_u : ∑ B' ∈ edgeComps B, (if Disjoint (edgeVerts B') W then 1 else 0) =
      unrootedComps W B := by
    unfold unrootedComps
    rw [Finset.card_filter]
  have hω_pos : 0 < ω := lt_of_lt_of_le (by norm_num) (omega_ge_two hε0 hε1 hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 24 ≤ n := le_trans (le_max_left _ _) hn; positivity
  rw [← hsum_e, ← hsum_u, ← hsum_v, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  have hcomp_le : ∀ B' ∈ edgeComps B,
      ω ^ B'.card * (n : ℝ) ^ (if Disjoint (edgeVerts B') W then 1 else 0) ≤
        (n : ℝ) ^ (edgeVerts B' \ W).card * q ^ B'.card := by
    intro B' hB'
    rcases Finset.mem_image.1 hB' with ⟨v, hv, rfl⟩
    exact bridging_weight_component hk hΔ hε0 hε1 hn hp0 H hH parts hparts hdist
      (compEdges B v) ((compEdges_subset B v).trans hB_sub) (compEdges_nonempty hv)
      (fun e he => hB_notW e (compEdges_subset B v he)) (twoSecConn_compEdges v)
  exact prod_le_prod_nonneg
    (fun B' _ => mul_nonneg (pow_nonneg hω_pos.le _) (pow_nonneg hn_pos.le _))
    hcomp_le

end BridgingBound

/-! ## Section 5: Cover Events, Vertex Sums, and Proof of Lemma B -/

section CoverEvents

/-- Predicate defining a cover bad-event triple `(B, C, ψ) ∈ 𝒯_cov`. -/
private def IsCovEvent {k n : ℕ} (H : UniformHypergraph k (Fin n))
    (W V : Finset (Fin n)) (φ₀ : Fin n → Fin n) (𝒞 : Finset (Finset (Finset (Fin n))))
    (hn0 : 0 < n)
    (p : Finset (Finset (Fin n)) × Finset (Finset (Fin n)) × (Fin n → Fin n)) : Prop :=
  let (B, C, ψ) := p
  B ⊆ H.edges ∧ B.Nonempty ∧ (∀ e ∈ B, ¬ e ⊆ W) ∧
  C ∈ 𝒞 ∧ (∀ e ∈ C, ¬ e ⊆ W.image φ₀) ∧
  Set.InjOn ψ (edgeVerts B : Set (Fin n)) ∧
  B.image (Finset.image ψ) = C ∧
  (∀ v ∈ edgeVerts B ∩ W, ψ v = φ₀ v) ∧
  (∀ v ∈ edgeVerts B \ W, ψ v ∈ V) ∧
  (∀ v, v ∉ edgeVerts B → ψ v = ⟨0, hn0⟩)

private lemma covEvent_card_eq {k n : ℕ} {H : UniformHypergraph k (Fin n)}
    {W V : Finset (Fin n)} {φ₀ : Fin n → Fin n} {𝒞 : Finset (Finset (Finset (Fin n)))}
    {hn0 : 0 < n} {p : Finset (Finset (Fin n)) × Finset (Finset (Fin n)) × (Fin n → Fin n)}
    (hp : IsCovEvent H W V φ₀ 𝒞 hn0 p) :
    p.1.card = p.2.1.card := by
  rcases p with ⟨B, C, ψ⟩
  rcases hp with ⟨_, _, _, _, _, hinj, hBC, _, _, _⟩
  rw [← hBC, Finset.card_image_of_injOn]
  intro e₁ he₁ e₂ he₂ heq
  ext x
  constructor
  · intro hx
    have : ψ x ∈ e₂.image ψ := by rw [← heq]; exact Finset.mem_image_of_mem ψ hx
    rcases Finset.mem_image.1 this with ⟨y, hy, hyx⟩
    have := hinj (mem_edgeVerts.2 ⟨e₂, he₂, hy⟩) (mem_edgeVerts.2 ⟨e₁, he₁, hx⟩) hyx
    rwa [← this]
  · intro hx
    have : ψ x ∈ e₁.image ψ := by rw [heq]; exact Finset.mem_image_of_mem ψ hx
    rcases Finset.mem_image.1 this with ⟨y, hy, hyx⟩
    have := hinj (mem_edgeVerts.2 ⟨e₁, he₁, hy⟩) (mem_edgeVerts.2 ⟨e₂, he₂, hx⟩) hyx
    rwa [← this]

private lemma covEvent_invMap_mem_rootedMaps {k n : ℕ} {H : UniformHypergraph k (Fin n)}
    {W V : Finset (Fin n)} {φ₀ : Fin n → Fin n} {𝒞 : Finset (Finset (Finset (Fin n)))}
    {hn0 : 0 < n} (hφ₀_inj : Set.InjOn φ₀ (W : Set (Fin n)))
    (hdisj_VW : Disjoint V (W.image φ₀))
    {C : Finset (Finset (Fin n))}
    (p : { p // IsCovEvent H W V φ₀ 𝒞 hn0 p }) (hpC : p.1.2.1 = C) :
    let B := p.1.1
    let ψ := p.1.2.2
    let φ₀_inv : Fin n → Fin n := fun w =>
      if h : ∃ v ∈ W, φ₀ v = w then Classical.choose h else ⟨0, hn0⟩
    let η : Fin n → Fin n := fun w =>
      if h : ∃ v ∈ edgeVerts B, ψ v = w then Classical.choose h else ⟨0, hn0⟩
    η ∈ rootedMaps H C (W.image φ₀) φ₀_inv hn0 ∧
    (∀ v ∈ edgeVerts B, η (ψ v) = v) ∧
    (∀ w ∈ edgeVerts C, ψ (η w) = w) ∧
    C.image (Finset.image η) = B := by
  rcases p with ⟨⟨B, C', ψ⟩, hB_sub, _, _, _, _, hinj, hBC, hW, hV, _⟩
  dsimp only at hpC
  cases hpC
  intro B' ψ' φ₀_inv η
  have hB'eq : B' = B := rfl
  have hψ'eq : ψ' = ψ := rfl
  have hvertsC : edgeVerts C = (edgeVerts B).image ψ := by
    rw [← hBC, edgeVerts_image_eq]
  have hηψ : ∀ v ∈ edgeVerts B, η (ψ v) = v := by
    intro v hv
    have hex : ∃ u ∈ edgeVerts B, ψ u = ψ v := ⟨v, hv, rfl⟩
    change (if h : ∃ u ∈ edgeVerts B, ψ u = ψ v then Classical.choose h else ⟨0, hn0⟩) = v
    rw [dite_eq_left hex]
    exact hinj (Classical.choose_spec hex).1 hv (Classical.choose_spec hex).2
  have hψη : ∀ w ∈ edgeVerts C, ψ (η w) = w := by
    intro w hw
    rw [hvertsC] at hw
    rcases Finset.mem_image.1 hw with ⟨v, hv, rfl⟩
    rw [hηψ v hv]
  have hη_memB : ∀ w ∈ edgeVerts C, η w ∈ edgeVerts B := by
    intro w hw
    rw [hvertsC] at hw
    rcases Finset.mem_image.1 hw with ⟨v, hv, rfl⟩
    rwa [hηψ v hv]
  have hCB : C.image (Finset.image η) = B := by
    rw [← hBC]
    ext e
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨e₁, he₁, rfl⟩, rfl⟩
      have heq : (e₁.image ψ).image η = e₁ := by
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rwa [hηψ y (mem_edgeVerts.2 ⟨e₁, he₁, hy⟩)]
        · intro hx
          exact ⟨ψ x, ⟨x, hx, rfl⟩, hηψ x (mem_edgeVerts.2 ⟨e₁, he₁, hx⟩)⟩
      rwa [heq]
    · intro he
      refine ⟨e.image ψ, ⟨e, he, rfl⟩, ?_⟩
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rwa [hηψ y (mem_edgeVerts.2 ⟨e, he, hy⟩)]
      · intro hx
        exact ⟨ψ x, ⟨x, hx, rfl⟩, hηψ x (mem_edgeVerts.2 ⟨e, he, hx⟩)⟩
  refine ⟨?_, hηψ, hψη, hCB⟩
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hnex : ¬ ∃ v ∈ edgeVerts B, ψ v = w := by
      rintro ⟨v, hv, rfl⟩
      exact hw (hvertsC ▸ Finset.mem_image_of_mem ψ hv)
    change (if h : ∃ v ∈ edgeVerts B, ψ v = w then Classical.choose h else ⟨0, hn0⟩) = ⟨0, hn0⟩
    rw [dite_eq_right hnex]
  · intro w₁ hw₁ w₂ hw₂ heq
    rw [← hψη w₁ hw₁, ← hψη w₂ hw₂, heq]
  · intro e' he'
    have : e'.image η ∈ B := hCB ▸ Finset.mem_image_of_mem _ he'
    exact hB_sub this
  · intro w hw
    rcases Finset.mem_inter.1 hw with ⟨hwC, hwW⟩
    have hvB : η w ∈ edgeVerts B := hη_memB w hwC
    have hvW : η w ∈ W := by
      by_contra hnotW
      have hψV : ψ (η w) ∈ V := hV (η w) (Finset.mem_sdiff.2 ⟨hvB, hnotW⟩)
      rw [hψη w hwC] at hψV
      exact Finset.disjoint_left.1 hdisj_VW hψV hwW
    have hφeq : φ₀ (η w) = w := by
      rw [← hW (η w) (Finset.mem_inter.2 ⟨hvB, hvW⟩), hψη w hwC]
    have hex : ∃ v ∈ W, φ₀ v = w := ⟨η w, hvW, hφeq⟩
    simp only [φ₀_inv, dite_eq_left hex]
    exact hφ₀_inj hvW (Classical.choose_spec hex).1 (hφeq.trans (Classical.choose_spec hex).2.symm)

private lemma card_covEvents_fixed_C_le {k n Δ : ℕ}
    (hk : 3 ≤ k) (H : UniformHypergraph k (Fin n)) (hΔ : maxDegree H ≤ Δ) (hn0 : 0 < n)
    (W V : Finset (Fin n)) (φ₀ : Fin n → Fin n) (hφ₀_inj : Set.InjOn φ₀ (W : Set (Fin n)))
    (hdisj_VW : Disjoint V (W.image φ₀))
    (𝒞 : Finset (Finset (Finset (Fin n))))
    (C : Finset (Finset (Fin n))) (hkC : ∀ e ∈ C, e.card = k) :
    ((Finset.univ.filter fun τ : { p // IsCovEvent H W V φ₀ 𝒞 hn0 p } => τ.1.2.1 = C).card : ℝ) ≤
      ((Δ * (k - 1).factorial : ℕ) : ℝ) ^ C.card *
        (n : ℝ) ^ (unrootedComps (W.image φ₀) C) := by
  let φ₀_inv : Fin n → Fin n := fun w =>
    if h : ∃ v ∈ W, φ₀ v = w then Classical.choose h else ⟨0, hn0⟩
  let toη : { p // IsCovEvent H W V φ₀ 𝒞 hn0 p } → (Fin n → Fin n) := fun τ w =>
    if h : ∃ v ∈ edgeVerts τ.1.1, τ.1.2.2 v = w then Classical.choose h else ⟨0, hn0⟩
  have hmaps : Set.MapsTo toη
      ((Finset.univ.filter fun τ : { p // IsCovEvent H W V φ₀ 𝒞 hn0 p } => τ.1.2.1 = C) : Set _)
      (rootedMaps H C (W.image φ₀) φ₀_inv hn0 : Set _) := by
    intro τ hτ
    have hτC : τ.1.2.1 = C := (Finset.mem_filter.1 hτ).2
    exact (covEvent_invMap_mem_rootedMaps hφ₀_inj hdisj_VW τ hτC).1
  have hinj : Set.InjOn toη
      ((Finset.univ.filter fun τ : { p // IsCovEvent H W V φ₀ 𝒞 hn0 p } => τ.1.2.1 = C) : Set _) := by
    intro τ₁ hτ₁ τ₂ hτ₂ heq
    have hC₁ : τ₁.1.2.1 = C := (Finset.mem_filter.1 hτ₁).2
    have hC₂ : τ₂.1.2.1 = C := (Finset.mem_filter.1 hτ₂).2
    have hm₁ := covEvent_invMap_mem_rootedMaps hφ₀_inj hdisj_VW τ₁ hC₁
    have hm₂ := covEvent_invMap_mem_rootedMaps hφ₀_inj hdisj_VW τ₂ hC₂
    have hBeq : τ₁.1.1 = τ₂.1.1 := by
      rw [← hm₁.2.2.2, ← hm₂.2.2.2]
      exact congrArg (fun f => C.image (Finset.image f)) heq
    have hψeq : τ₁.1.2.2 = τ₂.1.2.2 := by
      funext v
      by_cases hv : v ∈ edgeVerts τ₁.1.1
      · have hw : τ₁.1.2.2 v ∈ edgeVerts C := by
          rw [← hC₁, ← τ₁.2.2.2.2.2.2.2.1, edgeVerts_image_eq]
          exact Finset.mem_image_of_mem _ hv
        have h1 : toη τ₁ (τ₁.1.2.2 v) = v := hm₁.2.1 v hv
        have h2 : toη τ₂ (τ₁.1.2.2 v) = v := by rw [← heq]; exact h1
        have h3 : τ₂.1.2.2 (toη τ₂ (τ₁.1.2.2 v)) = τ₁.1.2.2 v := hm₂.2.2.1 (τ₁.1.2.2 v) hw
        rw [h2] at h3
        exact h3.symm
      · have hv2 : v ∉ edgeVerts τ₂.1.1 := by rwa [← hBeq]
        exact (τ₁.2.2.2.2.2.2.2.2.2.2 v hv).trans (τ₂.2.2.2.2.2.2.2.2.2.2 v hv2).symm
    apply Subtype.ext
    exact Prod.ext hBeq (Prod.ext (hC₁.trans hC₂.symm) hψeq)
  have hcard1 : (Finset.univ.filter fun τ : { p // IsCovEvent H W V φ₀ 𝒞 hn0 p } => τ.1.2.1 = C).card ≤
      (rootedMaps H C (W.image φ₀) φ₀_inv hn0).card :=
    Finset.card_le_card_of_injOn toη hmaps hinj
  let unrootC := (edgeComps C).filter (fun D => Disjoint (edgeVerts D) (W.image φ₀))
  let rep : Finset (Finset (Fin n)) → Fin n := fun D =>
    if h : (edgeVerts D).Nonempty then (edgeVerts D).min' h else ⟨0, hn0⟩
  let R_free := unrootC.image rep
  have hR_card : R_free.card ≤ unrootedComps (W.image φ₀) C := Finset.card_image_le
  have hreach : ∀ v ∈ edgeVerts C, ∃ r ∈ (W.image φ₀) ∪ R_free, TwoSecReach C v r := by
    intro v hv
    by_cases hd : Disjoint (edgeVerts (compEdges C v)) (W.image φ₀)
    · have hmem : compEdges C v ∈ unrootC :=
        Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hv, hd⟩
      have hne : (edgeVerts (compEdges C v)).Nonempty :=
        ⟨v, by rw [edgeVerts_compEdges]; exact mem_compVerts_self hv⟩
      have hrep_mem : rep (compEdges C v) ∈ edgeVerts (compEdges C v) := by
        simp only [rep, dite_eq_left hne]; exact Finset.min'_mem _ hne
      rw [edgeVerts_compEdges] at hrep_mem
      exact ⟨rep (compEdges C v), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem),
        (Finset.mem_filter.1 hrep_mem).2⟩
    · rw [Finset.not_disjoint_iff] at hd
      rcases hd with ⟨r, hr1, hr2⟩
      rw [edgeVerts_compEdges] at hr1
      exact ⟨r, Finset.mem_union_left _ hr2, (Finset.mem_filter.1 hr1).2⟩
  have hcard2 : (rootedMaps H C (W.image φ₀) φ₀_inv hn0).card ≤
      (Δ * (k - 1).factorial) ^ C.card * n ^ unrootedComps (W.image φ₀) C :=
    (card_rootedMaps_with_free_le (by omega) H hΔ hn0 C hkC (W.image φ₀) R_free φ₀_inv hreach).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn0 hR_card))
  have hnat : (Finset.univ.filter fun τ : { p // IsCovEvent H W V φ₀ 𝒞 hn0 p } => τ.1.2.1 = C).card ≤
      (Δ * (k - 1).factorial) ^ C.card * n ^ unrootedComps (W.image φ₀) C :=
    hcard1.trans hcard2
  exact_mod_cast hnat

private lemma card_covEvents_fixed_C_pinned_le {k n Δ : ℕ}
    (hk : 3 ≤ k) (H : UniformHypergraph k (Fin n)) (hΔ : maxDegree H ≤ Δ) (hn0 : 0 < n)
    (W V : Finset (Fin n)) (φ₀ : Fin n → Fin n) (hφ₀_inj : Set.InjOn φ₀ (W : Set (Fin n)))
    (hdisj_VW : Disjoint V (W.image φ₀))
    (𝒞 : Finset (Finset (Finset (Fin n))))
    (C : Finset (Finset (Fin n))) (hkC : ∀ e ∈ C, e.card = k)
    (z w : Fin n) (hw : w ∈ edgeVerts C) (hw_unroot : Disjoint (compVerts C w) (W.image φ₀)) :
    ((Finset.univ.filter fun τ : { p // IsCovEvent H W V φ₀ 𝒞 hn0 p } =>
        τ.1.2.1 = C ∧ z ∈ edgeVerts τ.1.1 \ W ∧ τ.1.2.2 z = w).card : ℝ) ≤
      ((Δ * (k - 1).factorial : ℕ) : ℝ) ^ C.card *
        (n : ℝ) ^ (unrootedComps (W.image φ₀) C - 1) := by
  let φ₀_inv : Fin n → Fin n := fun x =>
    if h : ∃ v ∈ W, φ₀ v = x then Classical.choose h else ⟨0, hn0⟩
  let r₀ : Fin n → Fin n := fun x => if x = w then z else φ₀_inv x
  let toη : { p // IsCovEvent H W V φ₀ 𝒞 hn0 p } → (Fin n → Fin n) := fun τ x =>
    if h : ∃ v ∈ edgeVerts τ.1.1, τ.1.2.2 v = x then Classical.choose h else ⟨0, hn0⟩
  have hw_notW : w ∉ W.image φ₀ :=
    Finset.disjoint_left.1 hw_unroot (mem_compVerts_self hw)
  have hmaps : Set.MapsTo toη
      ((Finset.univ.filter fun τ : { p // IsCovEvent H W V φ₀ 𝒞 hn0 p } =>
          τ.1.2.1 = C ∧ z ∈ edgeVerts τ.1.1 \ W ∧ τ.1.2.2 z = w) : Set _)
      (rootedMaps H C (insert w (W.image φ₀)) r₀ hn0 : Set _) := by
    intro τ hτ
    rcases (Finset.mem_filter.1 hτ).2 with ⟨hτC, hz_dom, hψz⟩
    have hm := covEvent_invMap_mem_rootedMaps hφ₀_inj hdisj_VW τ hτC
    rcases (Finset.mem_filter.1 hm.1).2 with ⟨hzero, hinj, hedges, hpinW⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hzero, hinj, hedges, ?_⟩
    intro x hx
    rcases Finset.mem_inter.1 hx with ⟨hxC, hxR⟩
    by_cases hxw : x = w
    · subst hxw
      simp only [r₀, ite_eq_left rfl]
      rw [← hψz]
      exact hm.2.1 z (Finset.mem_sdiff.1 hz_dom).1
    · simp only [r₀, ite_eq_right hxw]
      have hxW : x ∈ W.image φ₀ := (Finset.mem_insert.1 hxR).resolve_left hxw
      exact hpinW x (Finset.mem_inter.2 ⟨hxC, hxW⟩)
  have hinj : Set.InjOn toη
      ((Finset.univ.filter fun τ : { p // IsCovEvent H W V φ₀ 𝒞 hn0 p } =>
          τ.1.2.1 = C ∧ z ∈ edgeVerts τ.1.1 \ W ∧ τ.1.2.2 z = w) : Set _) := by
    intro τ₁ hτ₁ τ₂ hτ₂ heq
    have hC₁ : τ₁.1.2.1 = C := (Finset.mem_filter.1 hτ₁).2.1
    have hC₂ : τ₂.1.2.1 = C := (Finset.mem_filter.1 hτ₂).2.1
    have hm₁ := covEvent_invMap_mem_rootedMaps hφ₀_inj hdisj_VW τ₁ hC₁
    have hm₂ := covEvent_invMap_mem_rootedMaps hφ₀_inj hdisj_VW τ₂ hC₂
    have hBeq : τ₁.1.1 = τ₂.1.1 := by
      rw [← hm₁.2.2.2, ← hm₂.2.2.2]
      exact congrArg (fun f => C.image (Finset.image f)) heq
    have hψeq : τ₁.1.2.2 = τ₂.1.2.2 := by
      funext v
      by_cases hv : v ∈ edgeVerts τ₁.1.1
      · have hwc : τ₁.1.2.2 v ∈ edgeVerts C := by
          rw [← hC₁, ← τ₁.2.2.2.2.2.2.2.1, edgeVerts_image_eq]
          exact Finset.mem_image_of_mem _ hv
        have h1 : toη τ₁ (τ₁.1.2.2 v) = v := hm₁.2.1 v hv
        have h2 : toη τ₂ (τ₁.1.2.2 v) = v := by rw [← heq]; exact h1
        have h3 : τ₂.1.2.2 (toη τ₂ (τ₁.1.2.2 v)) = τ₁.1.2.2 v := hm₂.2.2.1 (τ₁.1.2.2 v) hwc
        rw [h2] at h3
        exact h3.symm
      · have hv2 : v ∉ edgeVerts τ₂.1.1 := by rwa [← hBeq]
        exact (τ₁.2.2.2.2.2.2.2.2.2.2 v hv).trans (τ₂.2.2.2.2.2.2.2.2.2.2 v hv2).symm
    apply Subtype.ext
    exact Prod.ext hBeq (Prod.ext (hC₁.trans hC₂.symm) hψeq)
  have hcard1 : (Finset.univ.filter fun τ : { p // IsCovEvent H W V φ₀ 𝒞 hn0 p } =>
        τ.1.2.1 = C ∧ z ∈ edgeVerts τ.1.1 \ W ∧ τ.1.2.2 z = w).card ≤
      (rootedMaps H C (insert w (W.image φ₀)) r₀ hn0).card :=
    Finset.card_le_card_of_injOn toη hmaps hinj
  let unrootC := (edgeComps C).filter (fun D => Disjoint (edgeVerts D) (W.image φ₀))
  let D_w := compEdges C w
  have hDw_mem : D_w ∈ unrootC :=
    Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hw, by rw [edgeVerts_compEdges]; exact hw_unroot⟩
  let rep : Finset (Finset (Fin n)) → Fin n := fun D =>
    if h : (edgeVerts D).Nonempty then (edgeVerts D).min' h else ⟨0, hn0⟩
  let R_free := (unrootC.erase D_w).image rep
  have hR_card : R_free.card ≤ unrootedComps (W.image φ₀) C - 1 := by
    calc R_free.card ≤ (unrootC.erase D_w).card := Finset.card_image_le
      _ = unrootC.card - 1 := Finset.card_erase_of_mem hDw_mem
  have hreach : ∀ v ∈ edgeVerts C, ∃ r ∈ insert w (W.image φ₀) ∪ R_free, TwoSecReach C v r := by
    intro v hv
    by_cases hDw : compEdges C v = D_w
    · have hv_mem : v ∈ compVerts C w := by
        have : v ∈ edgeVerts (compEdges C v) := by
          rw [edgeVerts_compEdges]; exact mem_compVerts_self hv
        rw [hDw, edgeVerts_compEdges] at this
        exact this
      exact ⟨w, Finset.mem_union_left _ (Finset.mem_insert_self _ _),
        twoSecReach_symm (Finset.mem_filter.1 hv_mem).2⟩
    · by_cases hd : Disjoint (edgeVerts (compEdges C v)) (W.image φ₀)
      · have hmem : compEdges C v ∈ unrootC.erase D_w :=
          Finset.mem_erase.2 ⟨hDw, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hv, hd⟩⟩
        have hne : (edgeVerts (compEdges C v)).Nonempty :=
          ⟨v, by rw [edgeVerts_compEdges]; exact mem_compVerts_self hv⟩
        have hrep_mem : rep (compEdges C v) ∈ edgeVerts (compEdges C v) := by
          simp only [rep, dite_eq_left hne]; exact Finset.min'_mem _ hne
        rw [edgeVerts_compEdges] at hrep_mem
        exact ⟨rep (compEdges C v), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem),
          (Finset.mem_filter.1 hrep_mem).2⟩
      · rw [Finset.not_disjoint_iff] at hd
        rcases hd with ⟨r, hr1, hr2⟩
        rw [edgeVerts_compEdges] at hr1
        exact ⟨r, Finset.mem_union_left _ (Finset.mem_insert_of_mem hr2),
          (Finset.mem_filter.1 hr1).2⟩
  have hcard2 : (rootedMaps H C (insert w (W.image φ₀)) r₀ hn0).card ≤
      (Δ * (k - 1).factorial) ^ C.card * n ^ (unrootedComps (W.image φ₀) C - 1) :=
    (card_rootedMaps_with_free_le (by omega) H hΔ hn0 C hkC (insert w (W.image φ₀)) R_free r₀ hreach).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn0 hR_card))
  have hnat := hcard1.trans hcard2
  exact_mod_cast hnat

end CoverEvents

/-- Lemma B (Deterministic Rooted `k`-Graph Cover-Weight Lower Bound):
if `G₁` is pre-embedding good for `H ∈ ℋ_n^(k)(Δ, ε', p₁)` and `H` does not yet embed into `G₁`,
then `τ_q(ℱ_H(G₁)) ≥ (2 / k) δ n` at `q = p₁ / ω^6`. -/
theorem lemmaB_cover_weight_lower_bound
    (hLLL : InjectionLLLAvoidSpec)
    (hConn : ConnectedRootedCountSpec)
    (hFall : ∀ {n' ν : ℕ}, 1 ≤ n' → ν ≤ n' →
      ((n' - ν).factorial : ℝ) / (n'.factorial : ℝ) ≤ (Real.exp 1 / (n' : ℝ)) ^ ν)
    {k n Δ : ℕ} {ε' p₁ : ℝ}
    (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hε0 : 0 < ε') (hε1 : ε' ≤ 1 / 20)
    (hn : paramN0 k Δ ε' ≤ n) (hp0 : 0 < p₁) (hp1 : p₁ < 1)
    (H : UniformHypergraph k (Fin n)) (hH : InFamilyH k n Δ ε' p₁ H)
    (G₁ : Finset (Finset (Fin n)))
    (hG₁_sub : G₁ ⊆ completeEdgesFinset k n)
    (hGood : IsPreEmbedGood k n (paramK k Δ ε') (paramD k Δ ε') ε' p₁
      ((n : ℝ) ^ (-ε') * (n : ℝ)) H G₁)
    (hnot : ¬ HasSpanningCopy H (G₁ : Set (Finset (Fin n)))) :
    (2 / (k : ℝ)) * ((n : ℝ) ^ (-ε') * (n : ℝ)) ≤
      minCoverWeight (completeEdgesFinset k n) (fragmentHypergraphH H G₁)
        (p₁ / ((n : ℝ) ^ ε') ^ 6) := by
  set ω : ℝ := (n : ℝ) ^ ε'
  set q : ℝ := p₁ / ω ^ 6
  set δ : ℝ := (n : ℝ) ^ (-ε')
  set K : ℕ := paramK k Δ ε'
  set D : ℕ := paramD k Δ ε'
  have hn24 : 24 ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hω_ge2 : (2 : ℝ) ≤ ω := omega_ge_two hε0 hε1 hn
  have hω_pos : 0 < ω := by linarith
  have hq_pos : 0 < q := div_pos hp0 (pow_pos hω_pos 6)
  have hδ_eq : δ = 1 / ω := by
    simp only [δ, ω, Real.rpow_neg hn_pos.le, one_div]
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hδ_le1 : δ ≤ 1 := by
    rw [hδ_eq, div_le_one hω_pos]; linarith
  -- Verify `fragmentHypergraphH H G₁` is a hypergraph on `completeEdgesFinset k n`
  have hFrag_hyp : IsHypergraphOn (completeEdgesFinset k n) (fragmentHypergraphH H G₁) := by
    intro E hE
    rcases Finset.mem_image.1 hE with ⟨σ, _, rfl⟩
    constructor
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      apply hnot
      exact ⟨σ, fun e he => hne (Finset.mem_image_of_mem _ he)⟩
    · intro e' he'
      rcases Finset.mem_image.1 (Finset.mem_sdiff.1 he').1 with ⟨e, heH, rfl⟩
      rw [mem_completeEdgesFinset, Finset.card_image_of_injective _ σ.injective]
      exact H.edge_card e heH
  -- Proof by contradiction
  by_contra hlt
  push Not at hlt
  rcases exists_minCoverWeight q hFrag_hyp with ⟨𝒞, h𝒞_hyp, h𝒞_cov, h𝒞_eq⟩
  have h𝒞_wt : coverWeight q 𝒞 < (2 / (k : ℝ)) * (δ * (n : ℝ)) := by rwa [h𝒞_eq]
  -- Step 1: Heavy root set `X`
  let 𝒞_v : Fin n → Finset (Finset (Finset (Fin n))) :=
    fun v => 𝒞.filter (fun C => v ∈ edgeVerts C)
  let X : Finset (Fin n) :=
    Finset.univ.filter (fun v => 1 ≤ coverWeight (q / 2) (𝒞_v v))
  have hX_lt : (X.card : ℝ) < δ * (n : ℝ) := by
    have h1 : (X.card : ℝ) ≤ ∑ v : Fin n, coverWeight (q / 2) (𝒞_v v) := by
      calc (X.card : ℝ)
          = ∑ _v ∈ X, (1 : ℝ) := by simp
        _ ≤ ∑ v ∈ X, coverWeight (q / 2) (𝒞_v v) :=
            Finset.sum_le_sum fun v hv => (Finset.mem_filter.1 hv).2
        _ ≤ ∑ v : Fin n, coverWeight (q / 2) (𝒞_v v) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X)
              (fun v _ _ => coverWeight_nonneg (by positivity) _)
    have h2 : ∑ v : Fin n, coverWeight (q / 2) (𝒞_v v) =
        ∑ C ∈ 𝒞, ((edgeVerts C).card : ℝ) * (q / 2) ^ C.card := by
      calc ∑ v : Fin n, coverWeight (q / 2) (𝒞_v v)
          = ∑ v : Fin n, ∑ C ∈ 𝒞, if v ∈ edgeVerts C then (q / 2) ^ C.card else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              simp [coverWeight, 𝒞_v, Finset.sum_filter]
        _ = ∑ C ∈ 𝒞, ∑ v : Fin n, if v ∈ edgeVerts C then (q / 2) ^ C.card else 0 :=
              Finset.sum_comm
        _ = ∑ C ∈ 𝒞, ((edgeVerts C).card : ℝ) * (q / 2) ^ C.card := by
              refine Finset.sum_congr rfl fun C _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have hfilt : (Finset.univ.filter fun v : Fin n => v ∈ edgeVerts C) = edgeVerts C := by
                ext v; simp
              rw [hfilt]
    have h3 : ∑ C ∈ 𝒞, ((edgeVerts C).card : ℝ) * (q / 2) ^ C.card ≤
        ((k : ℝ) / 2) * coverWeight q 𝒞 := by
      rw [coverWeight, Finset.mul_sum]
      refine Finset.sum_le_sum fun C hC => ?_
      have hC_ne : C.Nonempty := (h𝒞_hyp C hC).1
      have hC_pos : 1 ≤ C.card := Finset.card_pos.2 hC_ne
      have hC_k : ∀ e ∈ C, e.card = k := fun e he =>
        mem_completeEdgesFinset.1 ((h𝒞_hyp C hC).2 he)
      have hvC : ((edgeVerts C).card : ℝ) ≤ (k : ℝ) * (C.card : ℝ) := by
        exact_mod_cast card_edgeVerts_le hC_k
      have hhalf : (C.card : ℝ) * (1 / 2 : ℝ) ^ C.card ≤ 1 / 2 := nat_mul_half_pow_le hC_pos
      have hqpow : (q / 2) ^ C.card = (1 / 2 : ℝ) ^ C.card * q ^ C.card := by
        rw [← mul_pow]; congr 1; ring
      rw [hqpow]
      calc ((edgeVerts C).card : ℝ) * ((1 / 2 : ℝ) ^ C.card * q ^ C.card)
          ≤ ((k : ℝ) * (C.card : ℝ)) * ((1 / 2 : ℝ) ^ C.card * q ^ C.card) := by gcongr
        _ = (k : ℝ) * ((C.card : ℝ) * (1 / 2 : ℝ) ^ C.card) * q ^ C.card := by ring
        _ ≤ (k : ℝ) * (1 / 2 : ℝ) * q ^ C.card := by gcongr
        _ = (k : ℝ) / 2 * q ^ C.card := by ring
    have h4 : ((k : ℝ) / 2) * coverWeight q 𝒞 < δ * (n : ℝ) := by
      calc ((k : ℝ) / 2) * coverWeight q 𝒞
          < ((k : ℝ) / 2) * ((2 / (k : ℝ)) * (δ * (n : ℝ))) :=
            mul_lt_mul_of_pos_left h𝒞_wt (by positivity)
        _ = δ * (n : ℝ) := by field_simp
    linarith
  -- Step 2: Pre-embedding via `hGood`
  rcases hGood X hX_lt.le with ⟨W, hW_suit, hW_card, φ₀, hφ₀_inj, hφ₀_edges, hX_sub⟩
  rcases hW_suit with ⟨parts, hparts, hdist, hW_eq⟩
  let U : Finset (Fin n) := Finset.univ \ W
  let V : Finset (Fin n) := Finset.univ \ (W.image φ₀)
  let n' : ℕ := U.card
  have hW_img_card : (W.image φ₀).card = W.card := Finset.card_image_of_injOn hφ₀_inj
  have hUV_card : U.card = V.card := by
    simp only [U, V, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      hW_img_card]
  have hW_le_half : (W.card : ℝ) ≤ (n : ℝ) / 2 := by
    have hK_ω : (K : ℝ) / ω ≤ 1 / 2 := paramK_div_omega_le_half hk hΔ hε0 hε1 hn
    have hW' : (W.card : ℝ) ≤ (K : ℝ) * (X.card : ℝ) := by exact_mod_cast hW_card
    calc (W.card : ℝ) ≤ (K : ℝ) * (X.card : ℝ) := hW'
      _ ≤ (K : ℝ) * (δ * (n : ℝ)) := by gcongr
      _ = ((K : ℝ) / ω) * (n : ℝ) := by rw [hδ_eq]; ring
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) := by gcongr
      _ = (n : ℝ) / 2 := by ring
  have hn'_ge_half : (n : ℝ) / 2 ≤ (n' : ℝ) := by
    have hcardU : U.card + W.card = n := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) W
      simpa [U] using this
    have hcardU' : (n' : ℝ) + (W.card : ℝ) = (n : ℝ) := by exact_mod_cast hcardU
    linarith
  have hn'_pos : 1 ≤ n' := by
    have : (1 : ℝ) ≤ (n' : ℝ) := by
      have : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn24
      linarith
    exact_mod_cast this
  have hdisj_VW : Disjoint V (W.image φ₀) := Finset.sdiff_disjoint
  have hdisj_VX : Disjoint V X := by
    rw [Finset.disjoint_left]
    intro v hvV hvX
    have hvInt := hX_sub hvX
    have hvW : v ∈ W.image φ₀ :=
      Finset.image_subset_image (Finset.filter_subset _ _) hvInt
    exact (Finset.mem_sdiff.1 hvV).2 hvW
  have hdisj_bdX : Disjoint ((boundaryVerts H W).image φ₀) X := by
    rw [Finset.disjoint_left]
    intro v hvB hvX
    rcases Finset.mem_image.1 hvB with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.1 (hX_sub hvX) with ⟨u₂, hu₂, heq⟩
    have hu₁W : u₁ ∈ W := (Finset.mem_sdiff.1 hu₁).1
    have hu₂W : u₂ ∈ W := (Finset.mem_filter.1 hu₂).1
    have hu_eq : u₂ = u₁ := hφ₀_inj hu₂W hu₁W heq
    subst hu_eq
    exact (Finset.mem_sdiff.1 hu₁).2 hu₂
  have hnotX_lt_one : ∀ w : Fin n, w ∉ X → coverWeight (q / 2) (𝒞_v w) < 1 := by
    intro w hw
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hw
    exact hw
  -- Step 3: Cover-event index `𝒯_cov`, LLL weights `x`, and vertex sums `< 1/4`
  let ι := { p // IsCovEvent H W V φ₀ 𝒞 hn0 p }
  let dom : ι → Finset (Fin n) := fun τ => edgeVerts τ.1.1 \ W
  let val : ι → (Fin n → Fin n) := fun τ => τ.1.2.2
  have hdom_ne : ∀ τ : ι, (dom τ).Nonempty := by
    intro τ
    rcases τ.2.2.1 with ⟨e, heB⟩
    have hnotW : ¬ e ⊆ W := τ.2.2.2.1 e heB
    rw [Finset.not_subset] at hnotW
    rcases hnotW with ⟨v, hve, hvW⟩
    exact ⟨v, Finset.mem_sdiff.2 ⟨mem_edgeVerts.2 ⟨e, heB, hve⟩, hvW⟩⟩
  have hdom_sub : ∀ τ : ι, dom τ ⊆ U := fun τ v hv =>
    Finset.mem_sdiff.2 ⟨Finset.mem_univ v, (Finset.mem_sdiff.1 hv).2⟩
  have hval_inj : ∀ τ : ι, Set.InjOn (val τ) (dom τ : Set (Fin n)) := fun τ =>
    τ.2.2.2.2.2.2.1.mono (by intro v hv; exact (Finset.mem_sdiff.1 hv).1)
  have hval_sub : ∀ τ : ι, (dom τ).image (val τ) ⊆ V := by
    intro τ w hw
    rcases Finset.mem_image.1 hw with ⟨v, hv, rfl⟩
    exact τ.2.2.2.2.2.2.2.2.2.1 v hv
  let x : ι → ℝ := fun τ =>
    (2 : ℝ) ^ (dom τ).card * (((n' - (dom τ).card).factorial : ℝ) / (n'.factorial : ℝ))
  have hx0 : ∀ τ : ι, 0 ≤ x τ := fun τ => by positivity
  have hx_le_11 : ∀ τ : ι, x τ ≤ (11 / (n : ℝ)) ^ (dom τ).card := by
    intro τ
    have hν_le : (dom τ).card ≤ n' := Finset.card_le_card (hdom_sub τ)
    have hfall := hFall hn'_pos hν_le
    have h4e : 4 * Real.exp 1 ≤ 11 := by linarith [Real.exp_one_lt_d9]
    have hbase : 2 * (Real.exp 1 / (n' : ℝ)) ≤ 11 / (n : ℝ) := by
      have hn'_posR : (0 : ℝ) < (n' : ℝ) := by positivity
      calc 2 * (Real.exp 1 / (n' : ℝ))
          ≤ 2 * (Real.exp 1 / ((n : ℝ) / 2)) := by
            gcongr
        _ = (4 * Real.exp 1) / (n : ℝ) := by ring
        _ ≤ 11 / (n : ℝ) := by gcongr
    calc x τ
        ≤ (2 : ℝ) ^ (dom τ).card * (Real.exp 1 / (n' : ℝ)) ^ (dom τ).card := by
          dsimp only [x]; gcongr
      _ = (2 * (Real.exp 1 / (n' : ℝ))) ^ (dom τ).card := (mul_pow _ _ _).symm
      _ ≤ (11 / (n : ℝ)) ^ (dom τ).card := pow_le_pow_left₀ (by positivity) hbase _
  have hx_lt_half : ∀ τ : ι, x τ < 1 / 2 := by
    intro τ
    have hν1 : 1 ≤ (dom τ).card := Finset.card_pos.2 (hdom_ne τ)
    have h11_lt : 11 / (n : ℝ) < 1 / 2 := by
      have : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn24
      rw [div_lt_div_iff₀ hn_pos (by norm_num)]; linarith
    calc x τ ≤ (11 / (n : ℝ)) ^ (dom τ).card := hx_le_11 τ
      _ ≤ (11 / (n : ℝ)) ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) hν1
      _ = 11 / (n : ℝ) := pow_one _
      _ < 1 / 2 := h11_lt
  -- Key per-event weight bound from Sublemma B
  have hx_le_bridge : ∀ τ : ι,
      x τ ≤ ((11 : ℝ) ^ k / ω) ^ τ.1.2.1.card * q ^ τ.1.2.1.card /
        (n : ℝ) ^ unrootedComps (W.image φ₀) τ.1.2.1 := by
    intro τ
    set B := τ.1.1
    set C := τ.1.2.1
    set ψ := τ.1.2.2
    have hBC_card : B.card = C.card := covEvent_card_eq τ.2
    have hu_eq : unrootedComps W B = unrootedComps (W.image φ₀) C := by
      refine unrootedComps_eq_of_iso τ.2.2.2.2.2.2.1 τ.2.2.2.2.2.2.2.1 ?_ ?_
      · intro v hvB hvW
        rw [τ.2.2.2.2.2.2.2.2.1 v (Finset.mem_inter.2 ⟨hvB, hvW⟩)]
        exact Finset.mem_image_of_mem φ₀ hvW
      · intro v hvB hvW
        have hVmem : ψ v ∈ V := τ.2.2.2.2.2.2.2.2.2.1 v (Finset.mem_sdiff.2 ⟨hvB, hvW⟩)
        exact Finset.disjoint_left.1 hdisj_VW hVmem
    have hν_le_kt : (dom τ).card ≤ k * C.card := by
      calc (dom τ).card ≤ (edgeVerts B).card := Finset.card_le_card Finset.sdiff_subset
        _ ≤ k * B.card := card_edgeVerts_le fun e he => H.edge_card e (τ.2.1 he)
        _ = k * C.card := by rw [hBC_card]
    have hbridge : ω ^ C.card * (n : ℝ) ^ unrootedComps (W.image φ₀) C ≤
        (n : ℝ) ^ (dom τ).card * q ^ C.card := by
      have hb := bridging_weight_bound hk hΔ hε0 hε1 hn hp0 H hH parts hparts hdist B τ.2.1
        (by rw [← hW_eq]; exact τ.2.2.2.1)
      dsimp only at hb
      rwa [← hW_eq, hBC_card, hu_eq] at hb
    have h11_pow : (11 : ℝ) ^ (dom τ).card ≤ ((11 : ℝ) ^ k) ^ C.card := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) hν_le_kt
    calc x τ ≤ (11 / (n : ℝ)) ^ (dom τ).card := hx_le_11 τ
      _ = (11 : ℝ) ^ (dom τ).card / (n : ℝ) ^ (dom τ).card := div_pow _ _ _
      _ ≤ ((11 : ℝ) ^ k) ^ C.card / (n : ℝ) ^ (dom τ).card := by gcongr
      _ ≤ ((11 : ℝ) ^ k / ω) ^ C.card * q ^ C.card /
            (n : ℝ) ^ unrootedComps (W.image φ₀) C := by
          rw [div_pow, div_le_div_iff₀ (pow_pos hn_pos _) (pow_pos hn_pos _)]
          have hpos_ω : 0 < ω ^ C.card := pow_pos hω_pos _
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hpos_ω]
          calc ((11 : ℝ) ^ k) ^ C.card * (n : ℝ) ^ unrootedComps (W.image φ₀) C * ω ^ C.card
              = ((11 : ℝ) ^ k) ^ C.card * (ω ^ C.card * (n : ℝ) ^ unrootedComps (W.image φ₀) C) := by
                  ring
            _ ≤ ((11 : ℝ) ^ k) ^ C.card * ((n : ℝ) ^ (dom τ).card * q ^ C.card) := by gcongr
            _ = ((11 : ℝ) ^ k) ^ C.card * q ^ C.card * (n : ℝ) ^ (dom τ).card := by ring
  -- Constants `ρ₁ ≤ 1/128`, `ρ₂ ≤ 1/16`
  set ρ₁ : ℝ := 2 * (Δ : ℝ) * ((k - 1).factorial : ℝ) * (11 : ℝ) ^ k / ω
  set ρ₂ : ℝ := 4 * (k : ℝ) * (Δ : ℝ) * ρ₁
  have hρ := rho_bounds hk hΔ hε0 hε1 hn
  have hρ₁_le : ρ₁ ≤ 1 / 128 := hρ.1
  have hρ₂_le : ρ₂ ≤ 1 / 16 := hρ.2
  have hρ₁_nonneg : 0 ≤ ρ₁ := by positivity
  have hρ₂_nonneg : 0 ≤ ρ₂ := by positivity
  -- Inner sum over fixed `C ∈ 𝒞`
  have hsum_fixed_C : ∀ C ∈ 𝒞,
      ∑ τ ∈ Finset.univ.filter (fun τ : ι => τ.1.2.1 = C), x τ ≤
        ρ₁ ^ C.card * (q / 2) ^ C.card := by
    intro C hC
    have hkC : ∀ e ∈ C, e.card = k := fun e he => mem_completeEdgesFinset.1 ((h𝒞_hyp C hC).2 he)
    have hcnt := card_covEvents_fixed_C_le hk H hH.1 hn0 W V φ₀ hφ₀_inj hdisj_VW 𝒞 C hkC
    calc ∑ τ ∈ Finset.univ.filter (fun τ : ι => τ.1.2.1 = C), x τ
        ≤ ∑ _τ ∈ Finset.univ.filter (fun τ : ι => τ.1.2.1 = C),
            (((11 : ℝ) ^ k / ω) ^ C.card * q ^ C.card /
              (n : ℝ) ^ unrootedComps (W.image φ₀) C) := by
          refine Finset.sum_le_sum fun τ hτ => ?_
          have hτC : τ.1.2.1 = C := (Finset.mem_filter.1 hτ).2
          simpa [hτC] using hx_le_bridge τ
      _ = ((Finset.univ.filter (fun τ : ι => τ.1.2.1 = C)).card : ℝ) *
            (((11 : ℝ) ^ k / ω) ^ C.card * q ^ C.card /
              (n : ℝ) ^ unrootedComps (W.image φ₀) C) := by simp
      _ ≤ (((Δ * (k - 1).factorial : ℕ) : ℝ) ^ C.card *
              (n : ℝ) ^ unrootedComps (W.image φ₀) C) *
            (((11 : ℝ) ^ k / ω) ^ C.card * q ^ C.card /
              (n : ℝ) ^ unrootedComps (W.image φ₀) C) := by gcongr
      _ = (((Δ : ℝ) * ((k - 1).factorial : ℝ) * ((11 : ℝ) ^ k / ω)) * q) ^ C.card := by
          have hnu_ne : (n : ℝ) ^ unrootedComps (W.image φ₀) C ≠ 0 := (pow_pos hn_pos _).ne'
          push_cast
          field_simp [hnu_ne]
          rw [← mul_pow, ← mul_pow]
          congr 1; ring
      _ = (ρ₁ * (q / 2)) ^ C.card := by
          congr 1; simp only [ρ₁]; ring
      _ = ρ₁ ^ C.card * (q / 2) ^ C.card := mul_pow _ _ _
  -- Vertex sum bound for `w ∈ V`
  have hsum_V : ∀ w ∈ V,
      ∑ τ ∈ Finset.univ.filter (fun τ : ι => w ∈ (dom τ).image (val τ)), x τ < 1 / 4 := by
    intro w hwV
    have hsub_bi : Finset.univ.filter (fun τ : ι => w ∈ (dom τ).image (val τ)) ⊆
        (𝒞_v w).biUnion (fun C => Finset.univ.filter (fun τ : ι => τ.1.2.1 = C)) := by
      intro τ hτ
      have hw_img : w ∈ (dom τ).image (val τ) := (Finset.mem_filter.1 hτ).2
      rcases Finset.mem_image.1 hw_img with ⟨v, hv, rfl⟩
      have hvB : v ∈ edgeVerts τ.1.1 := (Finset.mem_sdiff.1 hv).1
      have hwC : τ.1.2.2 v ∈ edgeVerts τ.1.2.1 := by
        rw [← τ.2.2.2.2.2.2.2.1, edgeVerts_image_eq]
        exact Finset.mem_image_of_mem _ hvB
      exact Finset.mem_biUnion.2 ⟨τ.1.2.1, Finset.mem_filter.2 ⟨τ.2.2.2.2.1, hwC⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    have hsum1 : ∑ τ ∈ Finset.univ.filter (fun τ : ι => w ∈ (dom τ).image (val τ)), x τ ≤
        ρ₁ * coverWeight (q / 2) (𝒞_v w) := by
      calc ∑ τ ∈ Finset.univ.filter (fun τ : ι => w ∈ (dom τ).image (val τ)), x τ
          ≤ ∑ τ ∈ (𝒞_v w).biUnion (fun C => Finset.univ.filter (fun τ : ι => τ.1.2.1 = C)), x τ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_bi (fun τ _ _ => hx0 τ)
        _ ≤ ∑ C ∈ 𝒞_v w, ∑ τ ∈ Finset.univ.filter (fun τ : ι => τ.1.2.1 = C), x τ :=
            sum_biUnion_le_of_nonneg hx0
        _ ≤ ∑ C ∈ 𝒞_v w, ρ₁ * (q / 2) ^ C.card := by
            refine Finset.sum_le_sum fun C hC => ?_
            have hC_mem : C ∈ 𝒞 := (Finset.mem_filter.1 hC).1
            have hC_pos : 1 ≤ C.card := Finset.card_pos.2 (h𝒞_hyp C hC_mem).1
            have hρpow : ρ₁ ^ C.card ≤ ρ₁ := by
              calc ρ₁ ^ C.card ≤ ρ₁ ^ 1 := pow_le_pow_of_le_one hρ₁_nonneg (by linarith) hC_pos
                _ = ρ₁ := pow_one _
            calc ∑ τ ∈ Finset.univ.filter (fun τ : ι => τ.1.2.1 = C), x τ
                ≤ ρ₁ ^ C.card * (q / 2) ^ C.card := hsum_fixed_C C hC_mem
              _ ≤ ρ₁ * (q / 2) ^ C.card := by gcongr
        _ = ρ₁ * coverWeight (q / 2) (𝒞_v w) := by rw [coverWeight, Finset.mul_sum]
    have hw_notX : w ∉ X := Finset.disjoint_left.1 hdisj_VX hwV
    have hw_cw : coverWeight (q / 2) (𝒞_v w) < 1 := hnotX_lt_one w hw_notX
    have hlt1 : ρ₁ * coverWeight (q / 2) (𝒞_v w) ≤ ρ₁ := by
      calc ρ₁ * coverWeight (q / 2) (𝒞_v w) ≤ ρ₁ * 1 := by gcongr
        _ = ρ₁ := mul_one _
    linarith
  -- Vertex sum bound for `z ∈ U`
  have hsum_U : ∀ z ∈ U,
      ∑ τ ∈ Finset.univ.filter (fun τ : ι => z ∈ dom τ), x τ < 1 / 4 := by
    intro z hzU
    let S_all := Finset.univ.filter (fun τ : ι => z ∈ dom τ)
    let S_unroot := S_all.filter (fun τ : ι => Disjoint (compVerts τ.1.1 z) W)
    let S_root := S_all.filter (fun τ : ι => ¬ Disjoint (compVerts τ.1.1 z) W)
    have hsplit : ∑ τ ∈ S_all, x τ = (∑ τ ∈ S_unroot, x τ) + (∑ τ ∈ S_root, x τ) := by
      rw [← Finset.sum_filter_add_sum_filter_not S_all (fun τ : ι => Disjoint (compVerts τ.1.1 z) W)]
    -- Case 1: `z` in an unrooted component of `τ.B`
    have hcase1 : ∑ τ ∈ S_unroot, x τ < 1 / 64 := by
      let unrootVerts : Finset (Finset (Fin n)) → Finset (Fin n) := fun C =>
        (edgeVerts C).filter (fun w => Disjoint (compVerts C w) (W.image φ₀))
      have hsub1 : S_unroot ⊆ 𝒞.biUnion (fun C => (unrootVerts C).biUnion fun w =>
          Finset.univ.filter (fun τ : ι => τ.1.2.1 = C ∧ z ∈ dom τ ∧ val τ z = w)) := by
        intro τ hτ
        rcases Finset.mem_filter.1 hτ with ⟨hτ_all, hτ_unroot⟩
        have hz_dom : z ∈ dom τ := (Finset.mem_filter.1 hτ_all).2
        have hzB : z ∈ edgeVerts τ.1.1 := (Finset.mem_sdiff.1 hz_dom).1
        have hwC : τ.1.2.2 z ∈ edgeVerts τ.1.2.1 := by
          rw [← τ.2.2.2.2.2.2.2.1, edgeVerts_image_eq]
          exact Finset.mem_image_of_mem _ hzB
        have hw_disj : Disjoint (compVerts τ.1.2.1 (τ.1.2.2 z)) (W.image φ₀) := by
          rw [← τ.2.2.2.2.2.2.2.1, compVerts_image_eq τ.2.2.2.2.2.2.1 hzB, Finset.disjoint_left]
          intro y hy hyW
          rcases Finset.mem_image.1 hy with ⟨u, hu, rfl⟩
          have huB : u ∈ edgeVerts τ.1.1 := (Finset.mem_filter.1 hu).1
          have huW : u ∉ W := Finset.disjoint_left.1 hτ_unroot hu
          have hVmem : τ.1.2.2 u ∈ V := τ.2.2.2.2.2.2.2.2.2.1 u (Finset.mem_sdiff.2 ⟨huB, huW⟩)
          exact Finset.disjoint_left.1 hdisj_VW hVmem hyW
        exact Finset.mem_biUnion.2 ⟨τ.1.2.1, τ.2.2.2.2.1, Finset.mem_biUnion.2
          ⟨τ.1.2.2 z, Finset.mem_filter.2 ⟨hwC, hw_disj⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hz_dom, rfl⟩⟩⟩
      have hle1 : ∑ τ ∈ S_unroot, x τ ≤ ((k : ℝ) * ρ₁ / (n : ℝ)) * coverWeight q 𝒞 := by
        calc ∑ τ ∈ S_unroot, x τ
            ≤ ∑ τ ∈ 𝒞.biUnion (fun C => (unrootVerts C).biUnion fun w =>
                Finset.univ.filter (fun τ : ι => τ.1.2.1 = C ∧ z ∈ dom τ ∧ val τ z = w)), x τ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun τ _ _ => hx0 τ)
          _ ≤ ∑ C ∈ 𝒞, ∑ τ ∈ (unrootVerts C).biUnion (fun w =>
                Finset.univ.filter (fun τ : ι => τ.1.2.1 = C ∧ z ∈ dom τ ∧ val τ z = w)), x τ :=
              sum_biUnion_le_of_nonneg hx0
          _ ≤ ∑ C ∈ 𝒞, ∑ w ∈ unrootVerts C,
                ∑ τ ∈ Finset.univ.filter (fun τ : ι => τ.1.2.1 = C ∧ z ∈ dom τ ∧ val τ z = w), x τ :=
              Finset.sum_le_sum fun C _ => sum_biUnion_le_of_nonneg hx0
          _ ≤ ∑ C ∈ 𝒞, ((k : ℝ) * ρ₁ / (n : ℝ)) * q ^ C.card := by
              refine Finset.sum_le_sum fun C hC => ?_
              have hkC : ∀ e ∈ C, e.card = k := fun e he =>
                mem_completeEdgesFinset.1 ((h𝒞_hyp C hC).2 he)
              have hC_pos : 1 ≤ C.card := Finset.card_pos.2 (h𝒞_hyp C hC).1
              have hinner : ∀ w ∈ unrootVerts C,
                  ∑ τ ∈ Finset.univ.filter (fun τ : ι => τ.1.2.1 = C ∧ z ∈ dom τ ∧ val τ z = w), x τ ≤
                    (ρ₁ / 2) ^ C.card * q ^ C.card / (n : ℝ) := by
                intro w hw
                rcases Finset.mem_filter.1 hw with ⟨hwC, hw_disj⟩
                have hu_pos : 1 ≤ unrootedComps (W.image φ₀) C := by
                  unfold unrootedComps
                  refine Finset.card_pos.2 ⟨compEdges C w, Finset.mem_filter.2
                    ⟨Finset.mem_image_of_mem _ hwC, by rw [edgeVerts_compEdges]; exact hw_disj⟩⟩
                have hcnt := card_covEvents_fixed_C_pinned_le hk H hH.1 hn0 W V φ₀ hφ₀_inj hdisj_VW 𝒞
                  C hkC z w hwC hw_disj
                calc ∑ τ ∈ Finset.univ.filter (fun τ : ι => τ.1.2.1 = C ∧ z ∈ dom τ ∧ val τ z = w), x τ
                    ≤ ∑ _τ ∈ Finset.univ.filter (fun τ : ι => τ.1.2.1 = C ∧ z ∈ dom τ ∧ val τ z = w),
                        (((11 : ℝ) ^ k / ω) ^ C.card * q ^ C.card /
                          (n : ℝ) ^ unrootedComps (W.image φ₀) C) := by
                      refine Finset.sum_le_sum fun τ hτ => ?_
                      have hτC : τ.1.2.1 = C := (Finset.mem_filter.1 hτ).2.1
                      simpa [hτC] using hx_le_bridge τ
                  _ = ((Finset.univ.filter (fun τ : ι => τ.1.2.1 = C ∧ z ∈ dom τ ∧ val τ z = w)).card : ℝ) *
                        (((11 : ℝ) ^ k / ω) ^ C.card * q ^ C.card /
                          (n : ℝ) ^ unrootedComps (W.image φ₀) C) := by simp
                  _ ≤ (((Δ * (k - 1).factorial : ℕ) : ℝ) ^ C.card *
                          (n : ℝ) ^ (unrootedComps (W.image φ₀) C - 1)) *
                        (((11 : ℝ) ^ k / ω) ^ C.card * q ^ C.card /
                          (n : ℝ) ^ unrootedComps (W.image φ₀) C) := by gcongr
                  _ = (ρ₁ / 2) ^ C.card * q ^ C.card / (n : ℝ) := by
                      have hnpow : (n : ℝ) ^ unrootedComps (W.image φ₀) C =
                          (n : ℝ) ^ (unrootedComps (W.image φ₀) C - 1) * (n : ℝ) := by
                        rw [← pow_succ, Nat.sub_add_cancel hu_pos]
                      rw [hnpow]
                      have hne1 : (n : ℝ) ^ (unrootedComps (W.image φ₀) C - 1) ≠ 0 :=
                        (pow_pos hn_pos _).ne'
                      have hne2 : (n : ℝ) ≠ 0 := hn_pos.ne'
                      have hρhalf : ρ₁ / 2 =
                          ((Δ * (k - 1).factorial : ℕ) : ℝ) * ((11 : ℝ) ^ k / ω) := by
                        push_cast; simp only [ρ₁]; ring
                      rw [hρhalf, mul_pow]
                      field_simp [hne1, hne2]
              have hcard_unroot : ((unrootVerts C).card : ℝ) ≤ (k : ℝ) * (C.card : ℝ) := by
                have h1 : (unrootVerts C).card ≤ (edgeVerts C).card :=
                  Finset.card_le_card (Finset.filter_subset _ _)
                exact_mod_cast h1.trans (card_edgeVerts_le hkC)
              calc ∑ w ∈ unrootVerts C,
                      ∑ τ ∈ Finset.univ.filter (fun τ : ι => τ.1.2.1 = C ∧ z ∈ dom τ ∧ val τ z = w), x τ
                  ≤ ∑ _w ∈ unrootVerts C, ((ρ₁ / 2) ^ C.card * q ^ C.card / (n : ℝ)) :=
                    Finset.sum_le_sum hinner
                _ = ((unrootVerts C).card : ℝ) * ((ρ₁ / 2) ^ C.card * q ^ C.card / (n : ℝ)) := by simp
                _ ≤ ((k : ℝ) * (C.card : ℝ)) * ((ρ₁ / 2) ^ C.card * q ^ C.card / (n : ℝ)) := by gcongr
                _ = ((k : ℝ) / (n : ℝ)) * ((C.card : ℝ) * (1 / 2 : ℝ) ^ C.card) *
                      ρ₁ ^ C.card * q ^ C.card := by
                    have hdiv : (ρ₁ / 2) ^ C.card = ρ₁ ^ C.card * (1 / 2 : ℝ) ^ C.card := by
                      rw [← mul_pow]; congr 1; ring
                    rw [hdiv]; ring
                _ ≤ ((k : ℝ) / (n : ℝ)) * (1 / 2 : ℝ) * ρ₁ * q ^ C.card := by
                    have hhalf : (C.card : ℝ) * (1 / 2 : ℝ) ^ C.card ≤ 1 / 2 :=
                      nat_mul_half_pow_le hC_pos
                    have hρpow : ρ₁ ^ C.card ≤ ρ₁ := by
                      calc ρ₁ ^ C.card ≤ ρ₁ ^ 1 :=
                            pow_le_pow_of_le_one hρ₁_nonneg (by linarith) hC_pos
                        _ = ρ₁ := pow_one _
                    gcongr
                _ ≤ ((k : ℝ) * ρ₁ / (n : ℝ)) * q ^ C.card := by
                    have hpos_term : 0 ≤ (k : ℝ) * ρ₁ / (n : ℝ) * q ^ C.card := by positivity
                    have heq_half : ((k : ℝ) / (n : ℝ)) * (1 / 2 : ℝ) * ρ₁ * q ^ C.card =
                        (1 / 2 : ℝ) * (((k : ℝ) * ρ₁ / (n : ℝ)) * q ^ C.card) := by ring
                    linarith
          _ = ((k : ℝ) * ρ₁ / (n : ℝ)) * coverWeight q 𝒞 := by rw [coverWeight, Finset.mul_sum]
      calc ∑ τ ∈ S_unroot, x τ
          ≤ ((k : ℝ) * ρ₁ / (n : ℝ)) * coverWeight q 𝒞 := hle1
        _ < ((k : ℝ) * ρ₁ / (n : ℝ)) * ((2 / (k : ℝ)) * (δ * (n : ℝ))) := by
            by_cases hρpos : 0 < ρ₁
            · exact mul_lt_mul_of_pos_left h𝒞_wt (by positivity)
            · exfalso
              have hρpos' : 0 < ρ₁ := by
                simp only [ρ₁]
                have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by
                  exact_mod_cast Nat.factorial_pos (k - 1)
                positivity
              exact hρpos hρpos'
        _ = 2 * ρ₁ * δ := by field_simp
        _ ≤ 2 * (1 / 128) * 1 := by gcongr
        _ = 1 / 64 := by norm_num
    -- Case 2: `z` in a rooted component `B₁` meeting `W`
    have hcase2 : ∑ τ ∈ S_root, x τ ≤ 1 / 15 := by
      let rootedCompsAt : ℕ → Finset (Finset (Finset (Fin n))) := fun s =>
        H.edges.powerset.filter fun B₁ =>
          B₁.card = s ∧ z ∈ edgeVerts B₁ ∧ TwoSecConn B₁ (edgeVerts B₁) ∧
            (edgeVerts B₁ ∩ W).Nonempty ∧ ∀ e ∈ B₁, ¬ e ⊆ W
      let minRoot : Finset (Finset (Fin n)) → Fin n := fun B₁ =>
        if h : (edgeVerts B₁ ∩ W).Nonempty then (edgeVerts B₁ ∩ W).min' h else ⟨0, hn0⟩
      let targetC : ℕ → Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))) := fun s B₁ =>
        (𝒞_v (φ₀ (minRoot B₁))).filter (fun C => s ≤ C.card)
      have hsub2 : S_root ⊆ (Finset.Icc 1 H.edges.card).biUnion fun s =>
          (rootedCompsAt s).biUnion fun B₁ =>
            (targetC s B₁).biUnion fun C =>
              Finset.univ.filter (fun τ : ι => τ.1.2.1 = C) := by
        intro τ hτ
        rcases Finset.mem_filter.1 hτ with ⟨hτ_all, hτ_root⟩
        have hz_dom : z ∈ dom τ := (Finset.mem_filter.1 hτ_all).2
        have hzB : z ∈ edgeVerts τ.1.1 := (Finset.mem_sdiff.1 hz_dom).1
        let B₁ := compEdges τ.1.1 z
        have hB₁_sub : B₁ ⊆ τ.1.1 := compEdges_subset τ.1.1 z
        have hB₁_H : B₁ ⊆ H.edges := hB₁_sub.trans τ.2.1
        have hB₁_ne : B₁.Nonempty := compEdges_nonempty hzB
        have hB₁_s : B₁.card ∈ Finset.Icc 1 H.edges.card :=
          Finset.mem_Icc.2 ⟨Finset.card_pos.2 hB₁_ne, Finset.card_le_card hB₁_H⟩
        have hB₁_meet : (edgeVerts B₁ ∩ W).Nonempty := by
          rw [edgeVerts_compEdges]
          exact Finset.not_disjoint_iff.1 hτ_root |> fun ⟨v, hv1, hv2⟩ =>
            ⟨v, Finset.mem_inter.2 ⟨hv1, hv2⟩⟩
        have hB₁_mem : B₁ ∈ rootedCompsAt B₁.card := by
          refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hB₁_H, rfl, ?_, twoSecConn_compEdges z,
            hB₁_meet, fun e he => τ.2.2.2.1 e (hB₁_sub he)⟩
          rw [edgeVerts_compEdges]
          exact mem_compVerts_self hzB
        have hv₀_mem : minRoot B₁ ∈ edgeVerts B₁ ∩ W := by
          simp only [minRoot, dite_eq_left hB₁_meet]
          exact Finset.min'_mem _ hB₁_meet
        have hv₀B : minRoot B₁ ∈ edgeVerts τ.1.1 :=
          edgeVerts_mono hB₁_sub (Finset.mem_inter.1 hv₀_mem).1
        have hv₀W : minRoot B₁ ∈ W := (Finset.mem_inter.1 hv₀_mem).2
        have hw₀C : φ₀ (minRoot B₁) ∈ edgeVerts τ.1.2.1 := by
          rw [← τ.2.2.2.2.2.2.2.2.1 (minRoot B₁) (Finset.mem_inter.2 ⟨hv₀B, hv₀W⟩),
            ← τ.2.2.2.2.2.2.2.1, edgeVerts_image_eq]
          exact Finset.mem_image_of_mem _ hv₀B
        have hs_le_C : B₁.card ≤ τ.1.2.1.card := by
          rw [← covEvent_card_eq τ.2]
          exact Finset.card_le_card hB₁_sub
        refine Finset.mem_biUnion.2 ⟨B₁.card, hB₁_s, Finset.mem_biUnion.2 ⟨B₁, hB₁_mem,
          Finset.mem_biUnion.2 ⟨τ.1.2.1, Finset.mem_filter.2
            ⟨Finset.mem_filter.2 ⟨τ.2.2.2.2.1, hw₀C⟩, hs_le_C⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩
      have hle2 : ∑ τ ∈ S_root, x τ ≤ ∑ s ∈ Finset.Icc 1 H.edges.card, ρ₂ ^ s := by
        calc ∑ τ ∈ S_root, x τ
            ≤ ∑ τ ∈ (Finset.Icc 1 H.edges.card).biUnion (fun s =>
                (rootedCompsAt s).biUnion fun B₁ =>
                  (targetC s B₁).biUnion fun C =>
                    Finset.univ.filter (fun τ : ι => τ.1.2.1 = C)), x τ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun τ _ _ => hx0 τ)
          _ ≤ ∑ s ∈ Finset.Icc 1 H.edges.card,
                ∑ B₁ ∈ rootedCompsAt s,
                  ∑ C ∈ targetC s B₁,
                    ∑ τ ∈ Finset.univ.filter (fun τ : ι => τ.1.2.1 = C), x τ := by
              refine (sum_biUnion_le_of_nonneg hx0).trans ?_
              refine Finset.sum_le_sum fun s _ => ?_
              refine (sum_biUnion_le_of_nonneg hx0).trans ?_
              exact Finset.sum_le_sum fun B₁ _ => sum_biUnion_le_of_nonneg hx0
          _ ≤ ∑ s ∈ Finset.Icc 1 H.edges.card, ∑ _B₁ ∈ rootedCompsAt s, ρ₁ ^ s := by
              refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun B₁ hB₁ => ?_
              rcases (Finset.mem_filter.1 hB₁).2 with ⟨_, _, _, hmeet, hnotW⟩
              have hB₁_sub : B₁ ⊆ H.edges := Finset.mem_powerset.1 (Finset.mem_filter.1 hB₁).1
              have hv₀_mem : minRoot B₁ ∈ edgeVerts B₁ ∩ W := by
                simp only [minRoot, dite_eq_left hmeet]
                exact Finset.min'_mem _ hmeet
              have hv₀_bd : minRoot B₁ ∈ boundaryVerts H W := by
                refine Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hv₀_mem).2, fun hint => ?_⟩
                rcases mem_edgeVerts.1 (Finset.mem_inter.1 hv₀_mem).1 with ⟨e, heB₁, hv₀e⟩
                exact hnotW e heB₁ ((mem_interiorVerts.1 hint).2 e (hB₁_sub heB₁) hv₀e)
              have hw₀_notX : φ₀ (minRoot B₁) ∉ X :=
                Finset.disjoint_left.1 hdisj_bdX (Finset.mem_image_of_mem φ₀ hv₀_bd)
              have hcw_lt : coverWeight (q / 2) (𝒞_v (φ₀ (minRoot B₁))) < 1 :=
                hnotX_lt_one _ hw₀_notX
              calc ∑ C ∈ targetC s B₁, ∑ τ ∈ Finset.univ.filter (fun τ : ι => τ.1.2.1 = C), x τ
                  ≤ ∑ C ∈ targetC s B₁, ρ₁ ^ s * (q / 2) ^ C.card := by
                    refine Finset.sum_le_sum fun C hC => ?_
                    rcases Finset.mem_filter.1 hC with ⟨hCw, hsC⟩
                    have hC_mem : C ∈ 𝒞 := (Finset.mem_filter.1 hCw).1
                    have hρpow : ρ₁ ^ C.card ≤ ρ₁ ^ s :=
                      pow_le_pow_of_le_one hρ₁_nonneg (by linarith) hsC
                    calc ∑ τ ∈ Finset.univ.filter (fun τ : ι => τ.1.2.1 = C), x τ
                        ≤ ρ₁ ^ C.card * (q / 2) ^ C.card := hsum_fixed_C C hC_mem
                      _ ≤ ρ₁ ^ s * (q / 2) ^ C.card := by gcongr
                _ = ρ₁ ^ s * coverWeight (q / 2) (targetC s B₁) := by
                    rw [coverWeight, Finset.mul_sum]
                _ ≤ ρ₁ ^ s * coverWeight (q / 2) (𝒞_v (φ₀ (minRoot B₁))) := by
                    gcongr
                    exact coverWeight_mono (by positivity) (Finset.filter_subset _ _)
                _ ≤ ρ₁ ^ s * 1 := by gcongr
                _ = ρ₁ ^ s := mul_one _
          _ ≤ ∑ s ∈ Finset.Icc 1 H.edges.card, ρ₂ ^ s := by
              refine Finset.sum_le_sum fun s hs => ?_
              have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
              have hsub_conn : rootedCompsAt s ⊆ H.edges.powerset.filter fun B₁ =>
                  B₁.card = s ∧ z ∈ edgeVerts B₁ ∧ TwoSecConn B₁ (edgeVerts B₁) := by
                intro B₁ hB₁
                rcases Finset.mem_filter.1 hB₁ with ⟨hp, h1, h2, h3, _, _⟩
                exact Finset.mem_filter.2 ⟨hp, h1, h2, h3⟩
              have hcnt_conn : ((rootedCompsAt s).card : ℝ) ≤ ((4 * k * Δ : ℕ) : ℝ) ^ s :=
                (Nat.cast_le.2 (Finset.card_le_card hsub_conn)).trans
                  (hConn hk hΔ H hH.1 z s hs1)
              calc ∑ _B₁ ∈ rootedCompsAt s, ρ₁ ^ s
                  = ((rootedCompsAt s).card : ℝ) * ρ₁ ^ s := by simp
                _ ≤ ((4 * k * Δ : ℕ) : ℝ) ^ s * ρ₁ ^ s := by gcongr
                _ = ρ₂ ^ s := by push_cast; rw [← mul_pow]
      calc ∑ τ ∈ S_root, x τ
          ≤ ∑ s ∈ Finset.Icc 1 H.edges.card, ρ₂ ^ s := hle2
        _ ≤ ρ₂ / (1 - ρ₂) := geom_sum_Icc_le hρ₂_nonneg (by linarith) H.edges.card
        _ ≤ (1 / 16 : ℝ) / (1 - 1 / 16) := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        _ = 1 / 15 := by norm_num
    linarith
  -- Step 4: Verify LLL condition and apply `hLLL`
  have hlll_cond : ∀ i : ι,
      ((U.card - (dom i).card).factorial : ℝ) / (U.card.factorial : ℝ) ≤
        x i * (4 : ℝ) ^ (-(∑ j ∈ Finset.univ.filter (fun j : ι =>
          j ≠ i ∧ ((dom i ∩ dom j).Nonempty ∨
            ((dom i).image (val i) ∩ (dom j).image (val j)).Nonempty)), x j)) := by
    intro i
    set Γ_i := Finset.univ.filter (fun j : ι =>
      j ≠ i ∧ ((dom i ∩ dom j).Nonempty ∨
        ((dom i).image (val i) ∩ (dom j).image (val j)).Nonempty))
    set S_i : ℝ := ∑ j ∈ Γ_i, x j
    have hΓ_sub : Γ_i ⊆
        ((dom i).biUnion fun z => Finset.univ.filter (fun j : ι => z ∈ dom j)) ∪
        (((dom i).image (val i)).biUnion fun w =>
          Finset.univ.filter (fun j : ι => w ∈ (dom j).image (val j))) := by
      intro j hj
      rcases (Finset.mem_filter.1 hj).2.2 with ⟨z, hz⟩ | ⟨w, hw⟩
      · rcases Finset.mem_inter.1 hz with ⟨hzi, hzj⟩
        exact Finset.mem_union_left _
          (Finset.mem_biUnion.2 ⟨z, hzi, Finset.mem_filter.2 ⟨Finset.mem_univ _, hzj⟩⟩)
      · rcases Finset.mem_inter.1 hw with ⟨hwi, hwj⟩
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨w, hwi, Finset.mem_filter.2 ⟨Finset.mem_univ _, hwj⟩⟩)
    have hS_le : S_i ≤ ((dom i).card : ℝ) / 2 := by
      have h1 : S_i ≤
          (∑ z ∈ dom i, ∑ j ∈ Finset.univ.filter (fun j : ι => z ∈ dom j), x j) +
          (∑ w ∈ (dom i).image (val i),
            ∑ j ∈ Finset.univ.filter (fun j : ι => w ∈ (dom j).image (val j)), x j) := by
        calc S_i
            ≤ ∑ j ∈ ((dom i).biUnion fun z => Finset.univ.filter (fun j : ι => z ∈ dom j)) ∪
                (((dom i).image (val i)).biUnion fun w =>
                  Finset.univ.filter (fun j : ι => w ∈ (dom j).image (val j))), x j :=
              Finset.sum_le_sum_of_subset_of_nonneg hΓ_sub (fun j _ _ => hx0 j)
          _ ≤ (∑ j ∈ (dom i).biUnion (fun z => Finset.univ.filter (fun j : ι => z ∈ dom j)), x j) +
              (∑ j ∈ ((dom i).image (val i)).biUnion (fun w =>
                Finset.univ.filter (fun j : ι => w ∈ (dom j).image (val j))), x j) :=
              sum_union_le_of_nonneg hx0
          _ ≤ _ := add_le_add (sum_biUnion_le_of_nonneg hx0)
              (sum_biUnion_le_of_nonneg hx0)
      have h2 : ∑ z ∈ dom i, ∑ j ∈ Finset.univ.filter (fun j : ι => z ∈ dom j), x j ≤
          ((dom i).card : ℝ) * (1 / 4) := by
        calc _ ≤ ∑ _z ∈ dom i, (1 / 4 : ℝ) :=
              Finset.sum_le_sum fun z hz => (hsum_U z (hdom_sub i hz)).le
          _ = ((dom i).card : ℝ) * (1 / 4) := by simp
      have h3 : ∑ w ∈ (dom i).image (val i),
            ∑ j ∈ Finset.univ.filter (fun j : ι => w ∈ (dom j).image (val j)), x j ≤
          ((dom i).card : ℝ) * (1 / 4) := by
        have himg_le : (((dom i).image (val i)).card : ℝ) ≤ ((dom i).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
        calc _ ≤ ∑ _w ∈ (dom i).image (val i), (1 / 4 : ℝ) :=
              Finset.sum_le_sum fun w hw => (hsum_V w (hval_sub i hw)).le
          _ = (((dom i).image (val i)).card : ℝ) * (1 / 4) := by simp
          _ ≤ ((dom i).card : ℝ) * (1 / 4) := by gcongr
      linarith
    have h4pow : (4 : ℝ) ^ S_i ≤ (2 : ℝ) ^ (dom i).card := by
      have h2eq : (2 : ℝ) ^ (dom i).card = (4 : ℝ) ^ (((dom i).card : ℝ) / 2) := by
        have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [← Real.rpow_natCast (2 : ℝ) (dom i).card, ← h4half, ← Real.rpow_mul (by norm_num)]
        ring_nf
      rw [h2eq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hS_le
    have h1_le : 1 ≤ (2 : ℝ) ^ (dom i).card * (4 : ℝ) ^ (-S_i) := by
      rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos (by norm_num) _)]
      exact h4pow
    have hprob_nonneg : 0 ≤ ((U.card - (dom i).card).factorial : ℝ) / (U.card.factorial : ℝ) := by
      positivity
    calc ((U.card - (dom i).card).factorial : ℝ) / (U.card.factorial : ℝ)
        = 1 * (((U.card - (dom i).card).factorial : ℝ) / (U.card.factorial : ℝ)) := (one_mul _).symm
      _ ≤ ((2 : ℝ) ^ (dom i).card * (4 : ℝ) ^ (-S_i)) *
            (((U.card - (dom i).card).factorial : ℝ) / (U.card.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right h1_le hprob_nonneg
      _ = x i * (4 : ℝ) ^ (-S_i) := by simp only [x, n']; ring
  -- Apply `hLLL` to get an avoiding bijection `φ_tilde : U ≃ V`
  rcases hLLL hUV_card hn'_pos dom val hdom_ne hdom_sub hval_inj hval_sub x hx0 hx_lt_half hlll_cond
    with ⟨φ_tilde, hφ_avoid⟩
  -- Extend `φ₀` and `φ_tilde` to `σ : Equiv.Perm (Fin n)`
  let σ_fun : Fin n → Fin n := fun u =>
    if h : u ∈ W then φ₀ u else (φ_tilde ⟨u, Finset.mem_sdiff.2 ⟨Finset.mem_univ u, h⟩⟩).1
  have hσ_inj : Function.Injective σ_fun := by
    intro u₁ u₂ heq
    by_cases h1 : u₁ ∈ W <;> by_cases h2 : u₂ ∈ W
    · simp only [σ_fun, dite_eq_left h1, dite_eq_left h2] at heq
      exact hφ₀_inj h1 h2 heq
    · simp only [σ_fun, dite_eq_left h1, dite_eq_right h2] at heq
      exfalso
      have hVmem := (φ_tilde ⟨u₂, Finset.mem_sdiff.2 ⟨Finset.mem_univ u₂, h2⟩⟩).2
      rw [← heq] at hVmem
      exact Finset.disjoint_left.1 hdisj_VW hVmem (Finset.mem_image_of_mem φ₀ h1)
    · simp only [σ_fun, dite_eq_right h1, dite_eq_left h2] at heq
      exfalso
      have hVmem := (φ_tilde ⟨u₁, Finset.mem_sdiff.2 ⟨Finset.mem_univ u₁, h1⟩⟩).2
      rw [heq] at hVmem
      exact Finset.disjoint_left.1 hdisj_VW hVmem (Finset.mem_image_of_mem φ₀ h2)
    · simp only [σ_fun, dite_eq_right h1, dite_eq_right h2] at heq
      have hsub : φ_tilde ⟨u₁, Finset.mem_sdiff.2 ⟨Finset.mem_univ u₁, h1⟩⟩ =
          φ_tilde ⟨u₂, Finset.mem_sdiff.2 ⟨Finset.mem_univ u₂, h2⟩⟩ := Subtype.ext heq
      exact congrArg Subtype.val (φ_tilde.injective hsub)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.1 hσ_inj)
  have hσ_W : ∀ u ∈ W, σ u = φ₀ u := fun u hu => by simp [σ, σ_fun, hu]
  have hσ_U : ∀ u (hu : u ∈ U), σ u = (φ_tilde ⟨u, hu⟩).1 := fun u hu => by
    have huW : u ∉ W := (Finset.mem_sdiff.1 hu).2
    simp [σ, σ_fun, huW]
  -- Contradict `h𝒞_cov` on `E := (H.edges.image (Finset.image σ)) \ G₁`
  have hE_mem : (H.edges.image (Finset.image σ)) \ G₁ ∈ fragmentHypergraphH H G₁ :=
    Finset.mem_image.2 ⟨σ, Finset.mem_univ σ, rfl⟩
  rcases h𝒞_cov _ hE_mem with ⟨C, hC_mem, hC_ne, hC_sub⟩
  let B : Finset (Finset (Fin n)) := H.edges.filter (fun e => e.image σ ∈ C)
  have hB_sub : B ⊆ H.edges := Finset.filter_subset _ _
  have hB_img : B.image (Finset.image σ) = C := by
    ext e'
    simp only [Finset.mem_image, B, Finset.mem_filter]
    constructor
    · rintro ⟨e, ⟨_, heC⟩, rfl⟩; exact heC
    · intro he'C
      have he'E := hC_sub he'C
      rcases Finset.mem_image.1 (Finset.mem_sdiff.1 he'E).1 with ⟨e, heH, rfl⟩
      exact ⟨e, ⟨heH, he'C⟩, rfl⟩
  have hB_ne : B.Nonempty := by
    rcases hC_ne with ⟨e', he'C⟩
    rw [← hB_img] at he'C
    rcases Finset.mem_image.1 he'C with ⟨e, heB, _⟩
    exact ⟨e, heB⟩
  have hB_notW : ∀ e ∈ B, ¬ e ⊆ W := by
    intro e heB heW
    rcases Finset.mem_filter.1 heB with ⟨heH, heσC⟩
    have heσ_notG1 : e.image σ ∉ G₁ := (Finset.mem_sdiff.1 (hC_sub heσC)).2
    have he_eq : e.image σ = e.image φ₀ :=
      Finset.image_congr fun u hu => hσ_W u (heW (Finset.mem_coe.1 hu))
    rw [he_eq] at heσ_notG1
    exact heσ_notG1 (hφ₀_edges e (mem_inducedEdges.2 ⟨heH, heW⟩))
  have hC_notW : ∀ e' ∈ C, ¬ e' ⊆ W.image φ₀ := by
    intro e' he'C he'W
    rw [← hB_img] at he'C
    rcases Finset.mem_image.1 he'C with ⟨e, heB, rfl⟩
    apply hB_notW e heB
    intro u hue
    by_contra huW
    have huU : u ∈ U := Finset.mem_sdiff.2 ⟨Finset.mem_univ u, huW⟩
    have hVmem : σ u ∈ V := by rw [hσ_U u huU]; exact (φ_tilde ⟨u, huU⟩).2
    exact Finset.disjoint_left.1 hdisj_VW hVmem (he'W (Finset.mem_image_of_mem σ hue))
  let ψ : Fin n → Fin n := fun v => if v ∈ edgeVerts B then σ v else ⟨0, hn0⟩
  have hτ_ok : IsCovEvent H W V φ₀ 𝒞 hn0 (B, C, ψ) := by
    refine ⟨hB_sub, hB_ne, hB_notW, hC_mem, hC_notW, ?_, ?_, ?_, ?_, ?_⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have hu₁' : u₁ ∈ edgeVerts B := hu₁
      have hu₂' : u₂ ∈ edgeVerts B := hu₂
      simp only [ψ, ite_eq_left hu₁', ite_eq_left hu₂'] at heq
      exact σ.injective heq
    · rw [← hB_img]
      refine Finset.image_congr fun e he => ?_
      refine Finset.image_congr fun v hv => ?_
      simp only [ψ, ite_eq_left (mem_edgeVerts.2 ⟨e, Finset.mem_coe.1 he, Finset.mem_coe.1 hv⟩)]
    · intro v hv
      rcases Finset.mem_inter.1 hv with ⟨hvB, hvW⟩
      simp only [ψ, ite_eq_left hvB]
      exact hσ_W v hvW
    · intro v hv
      rcases Finset.mem_sdiff.1 hv with ⟨hvB, hvW⟩
      have hvU : v ∈ U := Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hvW⟩
      simp only [ψ, ite_eq_left hvB, hσ_U v hvU]
      exact (φ_tilde ⟨v, hvU⟩).2
    · intro v hv
      simp [ψ, hv]
  rcases hφ_avoid ⟨(B, C, ψ), hτ_ok⟩ with ⟨u, hu_dom, hu_ne⟩
  have huB : u.1 ∈ edgeVerts B := (Finset.mem_sdiff.1 hu_dom).1
  apply hu_ne
  simp only [val, ψ, ite_eq_left huB, hσ_U u.1 u.2]

end HypergraphSpanning1DensityUniversality
