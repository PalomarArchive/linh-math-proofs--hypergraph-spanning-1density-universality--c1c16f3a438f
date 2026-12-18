module

public import BackwardInd
public import ParkPham

/-!
# MainCover: $\delta$-Free Polylogarithmic and Linear-$r$ Hypergraph Cover-Probability Inequality

Formalizes Theorem 1.1 (Section 4):
- Step 1: Active-vertex reduction (`activeVerts`), $|V_{\mathrm{act}}| \in \{0, 1\}$, rank capping
  $r_{\mathrm{eff}} = \min(r, N)$, antichain reduction (`minFamily`), and the $p \ge 30 r q$
  linear-$r$ branch via `smallEdge_spec2`.
- Step 2: 1D $u$-MVT selection of $\rho_0 \in (0, 2/3)$ with
  $B_{\rho_0}(\mathcal{F}) \le \frac{10}{9} \frac{M_p(\mathcal{F})}{-\ln(1 - p)}$ and
  $\rho_0 / q > p / (10 q)$.
- Step 3: Three exhaustive cases combining `smallEdge_spec1`, `parkPham_smallProb_bound`, and
  `backward_induction_at_zero`.
-/

@[expose] public section

namespace HypergraphSpanning1DensityUniversality

open scoped BigOperators

section MainCoverTheorem

variable {α : Type*} [DecidableEq α]

/-! ## Elementary Numeric, Log, and Exponential Bounds -/

private lemma exp_one_lt_272 : Real.exp 1 < (2.72 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

private lemma log_three_lt_two : Real.log 3 < 2 := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : (3 : ℝ) < Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  calc Real.log 3 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) hexp2
    _ = 2 := Real.log_exp 2

private lemma log_3000_ge_eight : (8 : ℝ) ≤ Real.log 3000 := by
  have hexp1 : Real.exp 1 < (2.72 : ℝ) := exp_one_lt_272
  have hexp8 : Real.exp 8 < (3000 : ℝ) := by
    have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h8]
    have hpow : (Real.exp 1) ^ 8 < (2.72 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.72 : ℝ) ^ 8 < 3000 by norm_num]
  have hle : Real.log (Real.exp 8) ≤ Real.log 3000 :=
    Real.log_le_log (Real.exp_pos 8) hexp8.le
  simpa [Real.log_exp] using hle

private lemma log_six_gt : (7 / 4 : ℝ) < Real.log 6 := by
  have hexp1 : Real.exp 1 < (2.72 : ℝ) := exp_one_lt_272
  have h7 : Real.exp 7 < (6 : ℝ) ^ 4 := by
    have h : Real.exp 7 = (Real.exp 1) ^ 7 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    have hpow : (Real.exp 1) ^ 7 < (2.72 : ℝ) ^ 7 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.72 : ℝ) ^ 7 < (6 : ℝ) ^ 4 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos 7) h7
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_91_gt : (9 / 2 : ℝ) < Real.log 91 := by
  have hexp1 : Real.exp 1 < (2.72 : ℝ) := exp_one_lt_272
  have h9 : Real.exp 9 < (91 : ℝ) ^ 2 := by
    have h : Real.exp 9 = (Real.exp 1) ^ 9 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    have hpow : (Real.exp 1) ^ 9 < (2.72 : ℝ) ^ 9 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.72 : ℝ) ^ 9 < (91 : ℝ) ^ 2 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos 9) h9
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_1201_gt : (7 : ℝ) < Real.log 1201 := by
  have hexp1 : Real.exp 1 < (2.72 : ℝ) := exp_one_lt_272
  have h7 : Real.exp 7 < (1201 : ℝ) := by
    have h : Real.exp 7 = (Real.exp 1) ^ 7 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    have hpow : (Real.exp 1) ^ 7 < (2.72 : ℝ) ^ 7 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.72 : ℝ) ^ 7 < 1201 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos 7) h7
  rwa [Real.log_exp] at hlog

/-- For $2 \le N < 3000$ and $1 \le r_{\mathrm{eff}} \le N$,
$r_{\mathrm{eff}} \le \frac{100}{9} (\ln N)^2 \ln(e r_{\mathrm{eff}})$. -/
private lemma small_N_log_ineq {N r_eff : ℕ}
    (hN2 : 2 ≤ N) (hN3000 : N < 3000) (hr1 : 1 ≤ r_eff) (hrN : r_eff ≤ N) :
    (r_eff : ℝ) ≤
      (100 / 9 : ℝ) * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.exp 1 * (r_eff : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r_eff : ℝ) := by positivity
  have hlog_er : Real.log (Real.exp 1 * (r_eff : ℝ)) = 1 + Real.log (r_eff : ℝ) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hr_pos.ne', Real.log_exp]
  rw [hlog_er]
  have hlog_r_nonneg : 0 ≤ Real.log (r_eff : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hr1)
  by_cases h5 : r_eff ≤ 5
  · have hlog2 : (0.693 : ℝ) ≤ Real.log (N : ℝ) := by
      have h1 : Real.log 2 ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
      linarith [Real.log_two_gt_d9]
    have hsq : (0.693 : ℝ) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have hr_le : (r_eff : ℝ) ≤ 5 := by exact_mod_cast h5
    nlinarith
  · by_cases h90 : r_eff ≤ 90
    · have h6 : (6 : ℝ) ≤ (r_eff : ℝ) := by exact_mod_cast (show 6 ≤ r_eff by omega)
      have h6N : (6 : ℝ) ≤ (N : ℝ) := le_trans h6 (by exact_mod_cast hrN)
      have hlogr : (7 / 4 : ℝ) ≤ Real.log (r_eff : ℝ) :=
        le_trans log_six_gt.le (Real.log_le_log (by norm_num) h6)
      have hlogN : (7 / 4 : ℝ) ≤ Real.log (N : ℝ) :=
        le_trans log_six_gt.le (Real.log_le_log (by norm_num) h6N)
      have hsq : (7 / 4 : ℝ) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
      have hr_le : (r_eff : ℝ) ≤ 90 := by exact_mod_cast h90
      nlinarith
    · by_cases h1200 : r_eff ≤ 1200
      · have h91 : (91 : ℝ) ≤ (r_eff : ℝ) := by exact_mod_cast (show 91 ≤ r_eff by omega)
        have h91N : (91 : ℝ) ≤ (N : ℝ) := le_trans h91 (by exact_mod_cast hrN)
        have hlogr : (9 / 2 : ℝ) ≤ Real.log (r_eff : ℝ) :=
          le_trans log_91_gt.le (Real.log_le_log (by norm_num) h91)
        have hlogN : (9 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
          le_trans log_91_gt.le (Real.log_le_log (by norm_num) h91N)
        have hsq : (9 / 2 : ℝ) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
        have hr_le : (r_eff : ℝ) ≤ 1200 := by exact_mod_cast h1200
        nlinarith
      · have h1201 : (1201 : ℝ) ≤ (r_eff : ℝ) := by exact_mod_cast (show 1201 ≤ r_eff by omega)
        have h1201N : (1201 : ℝ) ≤ (N : ℝ) := le_trans h1201 (by exact_mod_cast hrN)
        have hlogr : (7 : ℝ) ≤ Real.log (r_eff : ℝ) :=
          le_trans log_1201_gt.le (Real.log_le_log (by norm_num) h1201)
        have hlogN : (7 : ℝ) ≤ Real.log (N : ℝ) :=
          le_trans log_1201_gt.le (Real.log_le_log (by norm_num) h1201N)
        have hsq : (7 : ℝ) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
        have hr_le : (r_eff : ℝ) ≤ 3000 := by exact_mod_cast (le_trans hrN hN3000.le)
        nlinarith

/-- For $0 \le x \le 1/50$, $e^x - 1 \le \frac{50}{49} x$ (convexity of $\exp$ on $[0, 1/50]$). -/
private lemma exp_sub_one_le_of_le_inv50 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 50) :
    Real.exp x - 1 ≤ (50 / 49 : ℝ) * x := by
  have hexp_inv : (49 / 50 : ℝ) ≤ Real.exp (-(1 / 50 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 50 : ℝ))]
  have hexp_bound : Real.exp (1 / 50 : ℝ) ≤ 50 / 49 := by
    rw [Real.exp_neg] at hexp_inv
    have hpos : 0 < Real.exp (1 / 50 : ℝ) := Real.exp_pos _
    have hmul : (49 / 50 : ℝ) * Real.exp (1 / 50 : ℝ) ≤ 1 := by
      calc (49 / 50 : ℝ) * Real.exp (1 / 50 : ℝ)
          ≤ (Real.exp (1 / 50 : ℝ))⁻¹ * Real.exp (1 / 50 : ℝ) := by gcongr
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / 50 : ℝ))
    (show (0 : ℝ) ≤ 1 - 50 * x by linarith) (show (0 : ℝ) ≤ 50 * x by linarith)
    (by ring)
  have hlin : (1 - 50 * x) • (0 : ℝ) + (50 * x) • (1 / 50 : ℝ) = x := by
    simp only [smul_eq_mul]; ring
  rw [hlin] at hconv
  simp only [smul_eq_mul, Real.exp_zero, mul_one] at hconv
  nlinarith

/-- For $N \ge 3000$, $(\ln N)^2 \exp\bigl(-\frac{175}{18} (\ln N)^2\bigr) \le 10^{-6}$. -/
private lemma tail_exp_bound {N : ℕ} (hN : 3000 ≤ N) :
    (Real.log (N : ℝ)) ^ 2 * Real.exp (-(175 / 18 : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤ 1 / 1000000 := by
  have hlogN : (8 : ℝ) ≤ Real.log (N : ℝ) :=
    le_trans log_3000_ge_eight (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  set x : ℝ := (Real.log (N : ℝ)) ^ 2
  have hx : 64 ≤ x := by nlinarith
  set y : ℝ := (175 / 72 : ℝ) * x
  have hy_ge : 2 * x ≤ y := by dsimp [y]; linarith
  have hy_le_exp : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h4y : (175 / 18 : ℝ) * x = (4 : ℕ) * y := by
    dsimp [y]; norm_num; ring
  have hexp_ge : 1000000 * x ≤ Real.exp ((175 / 18 : ℝ) * x) := by
    rw [h4y, Real.exp_nat_mul]
    have hpow1 : (2 * x) ^ 4 ≤ y ^ 4 :=
      pow_le_pow_left₀ (by linarith) hy_ge 4
    have hpow2 : y ^ 4 ≤ (Real.exp y) ^ 4 :=
      pow_le_pow_left₀ (by linarith) hy_le_exp 4
    have h16 : 1000000 * x ≤ (2 * x) ^ 4 := by
      have hx2 : 64 ^ 2 ≤ x ^ 2 := by nlinarith
      have hx3 : 64 ^ 3 ≤ x ^ 3 := by nlinarith
      nlinarith
    linarith
  have hneg : -(175 / 18 : ℝ) * x = -((175 / 18 : ℝ) * x) := by ring
  rw [hneg, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-! ## Step 1 Helper: Singleton Active Vertex Case ($|V_{\mathrm{act}}| = 1$) -/

private lemma polylog_case_card_one
    {V₀ : Finset α} {ℱ : Finset (Finset α)} (hℱ : IsHypergraphOn V₀ ℱ)
    (hcard : (activeVerts ℱ).card = 1)
    {q p : ℝ} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) :
    (2 * (- Real.log (1 - p)) / (3 * q)) * minCoverWeight V₀ ℱ q ≤ negLogIndep V₀ ℱ p := by
  rcases Finset.card_eq_one.1 hcard with ⟨v₀, hv₀⟩
  have hℱ_eq : ℱ = {{v₀}} := by
    ext E
    simp only [Finset.mem_singleton]
    constructor
    · intro hE
      have hne := (hℱ E hE).1
      have hsub : E ⊆ {v₀} := by
        rw [← hv₀]; exact (isHypergraphOn_activeVerts hℱ E hE).2
      rcases Finset.subset_singleton_iff.1 hsub with rfl | rfl
      · exact absurd hne (by simp)
      · rfl
    · rintro rfl
      have hv_mem : v₀ ∈ activeVerts ℱ := by rw [hv₀]; simp
      rcases Finset.mem_biUnion.1 hv_mem with ⟨E, hE, hvE⟩
      have hsub : E ⊆ {v₀} := by
        rw [← hv₀]; exact (isHypergraphOn_activeVerts hℱ E hE).2
      rcases Finset.subset_singleton_iff.1 hsub with rfl | rfl
      · simp at hvE
      · exact hE
  have hmcw_eq : minCoverWeight V₀ ℱ q = minCoverWeight {v₀} {{v₀}} q := by
    rw [← minCoverWeight_ground_eq (activeVerts_subset hℱ) (isHypergraphOn_activeVerts hℱ) hq.le,
      hv₀, hℱ_eq]
  have hmcw_le : minCoverWeight {v₀} {{v₀}} q ≤ q := by
    have hhyp : IsHypergraphOn ({v₀} : Finset α) {{v₀}} := by
      intro E hE
      rw [Finset.mem_singleton.1 hE]
      exact ⟨Finset.singleton_nonempty v₀, Finset.Subset.refl _⟩
    calc minCoverWeight {v₀} {{v₀}} q
        ≤ coverWeight q {{v₀}} := minCoverWeight_le_coverWeight hhyp hq.le (isCover_self hhyp)
      _ = q := by simp [coverWeight]
  have hneg_eq : negLogIndep V₀ ℱ p = - Real.log (1 - p) := by
    rw [← negLogIndep_activeVerts hℱ hp0 hp1, hv₀, hℱ_eq]
    have hind : indepSets ({v₀} : Finset α) {{v₀}} = {∅} := by
      ext Y
      simp only [mem_indepSets, Finset.mem_singleton, forall_eq]
      constructor
      · rintro ⟨hsub, hnot⟩
        rcases Finset.subset_singleton_iff.1 hsub with rfl | rfl
        · rfl
        · exact absurd (Finset.Subset.refl {v₀}) hnot
      · rintro rfl
        exact ⟨Finset.empty_subset _, by simp⟩
    simp [negLogIndep, indepProb, hind, bernProb]
  rw [hmcw_eq, hneg_eq]
  have hlog_pos : 0 < - Real.log (1 - p) := by
    linarith [Real.log_neg (sub_pos.2 hp1) (by linarith : 1 - p < 1)]
  have h1 : (2 * (- Real.log (1 - p)) / (3 * q)) * minCoverWeight {v₀} {{v₀}} q ≤
      (2 * (- Real.log (1 - p)) / (3 * q)) * q := by
    gcongr
  have h2 : (2 * (- Real.log (1 - p)) / (3 * q)) * q = (2 / 3 : ℝ) * (- Real.log (1 - p)) := by
    field_simp
  linarith

/-! ## Step 2 Helper: 1D $u$-MVT Selection of $\rho_0 \in (0, 2/3)$ -/

private lemma exists_uMVT_density
    {V : Finset α} {ℱ' : Finset (Finset α)} (hℱ' : IsHypergraphOn V ℱ')
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 2 / 3 ∧ p / 10 < ρ₀ ∧
      expectedBlocked V ℱ' ρ₀ ≤
        (10 / 9 : ℝ) * (negLogIndep V ℱ' p / (- Real.log (1 - p))) := by
  set p₀ : ℝ := min p (2 / 3 : ℝ)
  have hp₀0 : 0 < p₀ := lt_min hp0 (by norm_num)
  have hp₀_le_p : p₀ ≤ p := min_le_left _ _
  have hp₀_le_23 : p₀ ≤ 2 / 3 := min_le_right _ _
  have hp₀1 : p₀ < 1 := lt_of_le_of_lt hp₀_le_23 (by norm_num)
  set u₀ : ℝ := - Real.log (1 - p₀)
  have hu₀_pos : 0 < u₀ := by
    dsimp [u₀]
    linarith [Real.log_neg (sub_pos.2 hp₀1) (by linarith : 1 - p₀ < 1)]
  set u₁ : ℝ := u₀ / 10
  have hu₁_pos : 0 < u₁ := by dsimp [u₁]; linarith
  have hu₁_lt_u₀ : u₁ < u₀ := by dsimp [u₁]; linarith
  let f : ℝ → ℝ := fun u => negLogIndep V ℱ' (1 - Real.exp (-u))
  let f' : ℝ → ℝ := fun u => expectedBlocked V ℱ' (1 - Real.exp (-u))
  have hderiv_Icc : ∀ u ∈ Set.Icc u₁ u₀, HasDerivAt f (f' u) u := fun u hu =>
    hasDerivAt_negLogIndep_u hℱ' (lt_of_lt_of_le hu₁_pos hu.1)
  have hcont : ContinuousOn f (Set.Icc u₁ u₀) :=
    fun u hu => (hderiv_Icc u hu).continuousAt.continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioo u₁ u₀, HasDerivAt f (f' u) u :=
    fun u hu => hderiv_Icc u ⟨hu.1.le, hu.2.le⟩
  rcases exists_hasDerivAt_eq_slope f f' hu₁_lt_u₀ hcont hderiv with ⟨u_s, ⟨hu₁_lt, hu_lt_u₀⟩, hslope⟩
  set ρ₀ : ℝ := 1 - Real.exp (-u_s)
  have hu_s_pos : 0 < u_s := lt_trans hu₁_pos hu₁_lt
  have hρ₀_pos : 0 < ρ₀ := by
    dsimp [ρ₀]
    have : Real.exp (-u_s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hexp_u₀ : Real.exp (-u₀) = 1 - p₀ := by
    dsimp [u₀]
    rw [neg_neg, Real.exp_log (sub_pos.2 hp₀1)]
  have hρ₀_lt_p₀ : ρ₀ < p₀ := by
    dsimp [ρ₀]
    have hlt : Real.exp (-u₀) < Real.exp (-u_s) := Real.exp_lt_exp.2 (by linarith)
    linarith
  have hρ₀_lt_23 : ρ₀ < 2 / 3 := lt_of_lt_of_le hρ₀_lt_p₀ hp₀_le_23
  -- Prove `p / 10 < ρ₀`
  have hexp_u₁_le : Real.exp (-u₁) ≤ 1 - p / 10 := by
    by_cases hp23 : p ≤ 2 / 3
    · have hp₀_eq : p₀ = p := min_eq_left hp23
      have hconc := strictConcaveOn_log_Ioi.concaveOn.2
        (Set.mem_Ioi.2 (sub_pos.2 hp1)) (Set.mem_Ioi.2 (show (0 : ℝ) < 1 by norm_num))
        (show (0 : ℝ) ≤ 1 / 10 by norm_num) (show (0 : ℝ) ≤ 9 / 10 by norm_num) (by norm_num)
      simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hconc
      have harg : (1 / 10 : ℝ) * (1 - p) + (9 / 10 : ℝ) * 1 = 1 - p / 10 := by ring
      rw [harg] at hconc
      have hu₁_eq : -u₁ = (1 / 10 : ℝ) * Real.log (1 - p) := by
        dsimp [u₁, u₀]; rw [hp₀_eq]; ring
      rw [hu₁_eq]
      calc Real.exp ((1 / 10 : ℝ) * Real.log (1 - p))
          ≤ Real.exp (Real.log (1 - p / 10)) := Real.exp_le_exp.2 hconc
        _ = 1 - p / 10 := Real.exp_log (by linarith)
    · push Not at hp23
      have hp₀_eq : p₀ = 2 / 3 := min_eq_right hp23.le
      have h3_lt : (1 / 3 : ℝ) < (9 / 10 : ℝ) ^ 10 := by norm_num
      have hlog_lt := Real.log_lt_log (by norm_num) h3_lt
      rw [Real.log_pow] at hlog_lt
      push_cast at hlog_lt
      have hu₁_lt_log : -u₁ < Real.log (9 / 10 : ℝ) := by
        have h1mp₀ : 1 - p₀ = 1 / 3 := by rw [hp₀_eq]; norm_num
        dsimp [u₁, u₀]; rw [h1mp₀]; linarith
      have hexp_lt : Real.exp (-u₁) < 9 / 10 := by
        calc Real.exp (-u₁) < Real.exp (Real.log (9 / 10 : ℝ)) := Real.exp_lt_exp.2 hu₁_lt_log
          _ = 9 / 10 := Real.exp_log (by norm_num)
      linarith
  have hp10_lt_ρ₀ : p / 10 < ρ₀ := by
    dsimp [ρ₀]
    have hlt : Real.exp (-u_s) < Real.exp (-u₁) := Real.exp_lt_exp.2 (by linarith)
    linarith
  -- Prove the expectedBlocked slope bound
  have hfu₁_nonneg : 0 ≤ f u₁ := by
    dsimp [f]
    have h1 : 0 < 1 - Real.exp (-u₁) := by
      have : Real.exp (-u₁) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      linarith
    have h2 : 1 - Real.exp (-u₁) < 1 := by linarith [Real.exp_pos (-u₁)]
    exact negLogIndep_nonneg hℱ' h1 h2
  have hfu₀_eq : f u₀ = negLogIndep V ℱ' p₀ := by
    dsimp [f]; rw [hexp_u₀]; ring_nf
  have hB_le_p₀ : expectedBlocked V ℱ' ρ₀ ≤
      (10 / 9 : ℝ) * (negLogIndep V ℱ' p₀ / (- Real.log (1 - p₀))) := by
    have hB_eq : expectedBlocked V ℱ' ρ₀ = (f u₀ - f u₁) / (u₀ - u₁) := hslope
    rw [hB_eq, hfu₀_eq]
    have hden : u₀ - u₁ = (9 / 10 : ℝ) * u₀ := by dsimp [u₁]; ring
    rw [hden]
    have hnum : negLogIndep V ℱ' p₀ - f u₁ ≤ negLogIndep V ℱ' p₀ := by linarith
    have hdiv : (negLogIndep V ℱ' p₀ - f u₁) / ((9 / 10 : ℝ) * u₀) ≤
        negLogIndep V ℱ' p₀ / ((9 / 10 : ℝ) * u₀) :=
      div_le_div_of_nonneg_right hnum (by linarith)
    have hsimp : negLogIndep V ℱ' p₀ / ((9 / 10 : ℝ) * u₀) =
        (10 / 9 : ℝ) * (negLogIndep V ℱ' p₀ / (- Real.log (1 - p₀))) := by
      dsimp [u₀]; ring
    linarith
  have hmono : negLogIndep V ℱ' p₀ / (- Real.log (1 - p₀)) ≤
      negLogIndep V ℱ' p / (- Real.log (1 - p)) :=
    monotoneOn_negLogIndep_div_neg_log hℱ' ⟨hp₀0, hp₀1⟩ ⟨hp0, hp1⟩ hp₀_le_p
  exact ⟨ρ₀, hρ₀_pos, hρ₀_lt_23, hp10_lt_ρ₀, by linarith⟩

/-! ## Main Theorem 1.1 (Log Form and Exponential Form) -/

/-- Theorem 1.1 ($\delta$-Free Polylogarithmic and Linear-$r$ Hypergraph Cover-Probability
Inequality, log-form):
$$M_p(\mathcal{F}) \ge \frac{2(-\ln(1 - p))}{3 q} \tau_q(\mathcal{F}).$$ -/
theorem polylog_cover_probability_ineq
    (V₀ : Finset α) (ℱ : Finset (Finset α)) (hℱ : IsHypergraphOn V₀ ℱ)
    (r : ℕ) (hr : 1 ≤ r) (hbound : ∀ E ∈ ℱ, E.card ≤ r)
    (q p : ℝ) (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hgap : min (30 * (r : ℝ))
      (400000 * (Real.log ((max 2 (activeVerts ℱ).card : ℕ) : ℝ)) ^ 2 *
        Real.log (Real.exp 1 * (r : ℝ))) * q ≤ p) :
    (2 * (- Real.log (1 - p)) / (3 * q)) * minCoverWeight V₀ ℱ q ≤ negLogIndep V₀ ℱ p := by
  set V_act : Finset α := activeVerts ℱ
  -- Step 1a: |V_act| = 0
  by_cases hcard0 : V_act.card = 0
  · have hℱ_empty : ℱ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro E hE
      rcases (hℱ E hE).1 with ⟨x, hx⟩
      have hx_act : x ∈ V_act := Finset.mem_biUnion.2 ⟨E, hE, hx⟩
      have : V_act = ∅ := Finset.card_eq_zero.1 hcard0
      rw [this] at hx_act
      exact Finset.notMem_empty x hx_act
    rw [hℱ_empty, minCoverWeight_empty V₀ hq.le, negLogIndep_empty, mul_zero]
  -- Step 1b: |V_act| = 1
  by_cases hcard1 : V_act.card = 1
  · exact polylog_case_card_one hℱ hcard1 hq hp0 hp1
  -- Step 1c: |V_act| ≥ 2, rank capping & antichain reduction
  have hN2 : 2 ≤ V_act.card := by omega
  set N : ℕ := V_act.card
  have hmaxN : max 2 V_act.card = N := max_eq_right hN2
  set r_eff : ℕ := min r N
  have hr_eff1 : 1 ≤ r_eff := le_min hr (by omega)
  have hr_effN : r_eff ≤ N := min_le_right r N
  have hr_eff_le_r : r_eff ≤ r := min_le_left r N
  have hℱ_act : IsHypergraphOn V_act ℱ := isHypergraphOn_activeVerts hℱ
  set ℱ' : Finset (Finset α) := minFamily ℱ
  have hℱ'_anti : IsAntichainOn V_act ℱ' := minFamily_isAntichainOn hℱ_act
  have hℱ'_hyp : IsHypergraphOn V_act ℱ' := hℱ'_anti.1
  have hbound' : ∀ E ∈ ℱ', E.card ≤ r_eff := fun E hE =>
    le_min (hbound E (minFamily_subset ℱ hE)) (Finset.card_le_card (hℱ'_hyp E hE).2)
  have hmcw_eq : minCoverWeight V₀ ℱ q = minCoverWeight V_act ℱ' q := by
    rw [← minCoverWeight_ground_eq (activeVerts_subset hℱ) hℱ_act hq.le,
      ← minCoverWeight_minFamily hℱ_act hq.le]
  have hneg_eq : negLogIndep V₀ ℱ p = negLogIndep V_act ℱ' p := by
    rw [← negLogIndep_activeVerts hℱ hp0 hp1, ← negLogIndep_minFamily V_act ℱ p]
  rw [hmcw_eq, hneg_eq]
  -- Step 1d: Split hgap into linear-r branch vs polylog branch
  rw [hmaxN] at hgap
  have hgap_or : 30 * (r : ℝ) * q ≤ p ∨
      400000 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.exp 1 * (r : ℝ)) * q ≤ p := by
    have hdiv : min (30 * (r : ℝ))
        (400000 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.exp 1 * (r : ℝ))) ≤ p / q :=
      (le_div_iff₀ hq).2 hgap
    rcases min_le_iff.1 hdiv with h1 | h2
    · exact Or.inl ((le_div_iff₀ hq).1 h1)
    · exact Or.inr ((le_div_iff₀ hq).1 h2)
  rcases hgap_or with hlin | hpoly
  · -- Linear-r branch via SmallEdge.smallEdge_spec2
    have h30 : 30 * (r_eff : ℝ) * q ≤ p := by
      have hr_cast : (r_eff : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_eff_le_r
      nlinarith
    exact smallEdge_spec2 hℱ'_hyp hr_eff1 hbound' hq hp0 hp1 h30
  · -- Polylog branch
    have hpoly_eff : 400000 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.exp 1 * (r_eff : ℝ)) * q ≤ p := by
      have hr_cast : (r_eff : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_eff_le_r
      have hlog_mono : Real.log (Real.exp 1 * (r_eff : ℝ)) ≤ Real.log (Real.exp 1 * (r : ℝ)) :=
        Real.log_le_log (by positivity) (by gcongr)
      have hfac_nonneg : 0 ≤ 400000 * (Real.log (N : ℝ)) ^ 2 * q := by positivity
      calc 400000 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.exp 1 * (r_eff : ℝ)) * q
          = (400000 * (Real.log (N : ℝ)) ^ 2 * q) * Real.log (Real.exp 1 * (r_eff : ℝ)) := by ring
        _ ≤ (400000 * (Real.log (N : ℝ)) ^ 2 * q) * Real.log (Real.exp 1 * (r : ℝ)) := by gcongr
        _ = 400000 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.exp 1 * (r : ℝ)) * q := by ring
        _ ≤ p := hpoly
    -- Step 2: 1D u-MVT selection of ρ₀ ∈ (0, 2/3)
    rcases exists_uMVT_density hℱ'_hyp hp0 hp1 with ⟨ρ₀, hρ0, hρ23, hp10_lt_ρ₀, hB_bound⟩
    have hρ1 : ρ₀ < 1 := lt_trans hρ23 (by norm_num)
    have hlog_ρ0_pos : 0 < - Real.log (1 - ρ₀) := by
      linarith [Real.log_neg (sub_pos.2 hρ1) (by linarith : 1 - ρ₀ < 1)]
    have hL : 40000 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.exp 1 * (r_eff : ℝ)) ≤ ρ₀ / q := by
      rw [le_div_iff₀ hq]
      linarith
    have hB_nonneg : 0 ≤ expectedBlocked V_act ℱ' ρ₀ :=
      expectedBlocked_nonneg hℱ'_hyp hρ0 hρ1
    -- Step 3: Three exhaustive cases, each giving `minCoverWeight ≤ 1.3446 * q * expectedBlocked`
    have htau_le : minCoverWeight V_act ℱ' q ≤ (1.3446 : ℝ) * q * expectedBlocked V_act ℱ' ρ₀ := by
      by_cases hcase1 : N < 3000 ∨ (r_eff : ℝ) ≤ (7 / 28800 : ℝ) * (ρ₀ / q)
      · -- Case 1: N < 3000 or r_eff ≤ (7/28800) L
        have h3600 : 3600 * (r_eff : ℝ) * q ≤ ρ₀ := by
          rw [← le_div_iff₀ hq]
          rcases hcase1 with hN3000 | hr_small
          · have hineq := small_N_log_ineq hN2 hN3000 hr_eff1 hr_effN
            linarith
          · have hL_pos : 0 < ρ₀ / q := div_pos hρ0 hq
            linarith
        have hspec1 := smallEdge_spec1 hℱ'_hyp hr_eff1 hbound' hq hρ0 hρ1 h3600
        have hkl : negLogIndep V_act ℱ' ρ₀ / (- Real.log (1 - ρ₀)) ≤
            expectedBlocked V_act ℱ' ρ₀ :=
          (div_le_iff₀ hlog_ρ0_pos).2 (by
            rw [mul_comm]
            exact negLogIndep_le_neg_log_one_sub_mul_expectedBlocked hℱ'_hyp hρ0 hρ1)
        have h1 : (3600 / 3481 : ℝ) * q * (negLogIndep V_act ℱ' ρ₀ / (- Real.log (1 - ρ₀))) ≤
            (3600 / 3481 : ℝ) * q * expectedBlocked V_act ℱ' ρ₀ := by
          gcongr
        have h2 : (3600 / 3481 : ℝ) * q * expectedBlocked V_act ℱ' ρ₀ ≤
            (1.3446 : ℝ) * q * expectedBlocked V_act ℱ' ρ₀ := by
          have : 0 ≤ q * expectedBlocked V_act ℱ' ρ₀ := mul_nonneg hq.le hB_nonneg
          nlinarith
        linarith
      · push Not at hcase1
        rcases hcase1 with ⟨hN3000, hr_large⟩
        by_cases hcase2 : negLogIndep V_act ℱ' ρ₀ ≤ 1 / 50
        · -- Case 2: Park–Pham small-probability regime
          have hpp := parkPham_smallProb_bound hℱ'_hyp hN2 hr_eff1 hr_effN hbound'
            hq hρ0 hρ23.le hL
          have hexp_le := exp_sub_one_le_of_le_inv50
            (negLogIndep_nonneg hℱ'_hyp hρ0 hρ1) hcase2
          have hkl := negLogIndep_le_neg_log_one_sub_mul_expectedBlocked hℱ'_hyp hρ0 hρ1
          have h1 : minCoverWeight V_act ℱ' q ≤
              (6 / 5 : ℝ) * (q / (- Real.log (1 - ρ₀))) *
                ((50 / 49 : ℝ) * negLogIndep V_act ℱ' ρ₀) := by
            calc minCoverWeight V_act ℱ' q
                ≤ (6 / 5 : ℝ) * (q / (- Real.log (1 - ρ₀))) *
                    (Real.exp (negLogIndep V_act ℱ' ρ₀) - 1) := hpp
              _ ≤ (6 / 5 : ℝ) * (q / (- Real.log (1 - ρ₀))) *
                    ((50 / 49 : ℝ) * negLogIndep V_act ℱ' ρ₀) := by gcongr
          have h2 : (6 / 5 : ℝ) * (q / (- Real.log (1 - ρ₀))) *
                ((50 / 49 : ℝ) * negLogIndep V_act ℱ' ρ₀) ≤
              (60 / 49 : ℝ) * q * expectedBlocked V_act ℱ' ρ₀ := by
            have hdiv : negLogIndep V_act ℱ' ρ₀ / (- Real.log (1 - ρ₀)) ≤
                expectedBlocked V_act ℱ' ρ₀ :=
              (div_le_iff₀ hlog_ρ0_pos).2 (by rw [mul_comm]; exact hkl)
            have heq : (6 / 5 : ℝ) * (q / (- Real.log (1 - ρ₀))) *
                ((50 / 49 : ℝ) * negLogIndep V_act ℱ' ρ₀) =
                (60 / 49 : ℝ) * q * (negLogIndep V_act ℱ' ρ₀ / (- Real.log (1 - ρ₀))) := by
              ring
            rw [heq]
            gcongr
          have h3 : 0 ≤ q * expectedBlocked V_act ℱ' ρ₀ := mul_nonneg hq.le hB_nonneg
          nlinarith
        · -- Case 3: Backward induction regime
          push Not at hcase2
          have hbi := backward_induction_at_zero hN3000 le_rfl hℱ'_anti hr_eff1 hr_effN hbound'
            hρ0 hρ1 hq hL hr_large
          have hlog_lt_2 : - Real.log (1 - ρ₀) < 2 := by
            have h13 : (1 / 3 : ℝ) < 1 - ρ₀ := by linarith
            have hlt : Real.log (1 / 3 : ℝ) < Real.log (1 - ρ₀) :=
              Real.log_lt_log (by norm_num) h13
            have hinv : Real.log (1 / 3 : ℝ) = - Real.log 3 := by
              rw [one_div, Real.log_inv]
            linarith [log_three_lt_two]
          have hkl := negLogIndep_le_neg_log_one_sub_mul_expectedBlocked hℱ'_hyp hρ0 hρ1
          have hB_gt : (1 / 100 : ℝ) < expectedBlocked V_act ℱ' ρ₀ := by
            have : (1 / 50 : ℝ) < 2 * expectedBlocked V_act ℱ' ρ₀ := by
              have hmul : (- Real.log (1 - ρ₀)) * expectedBlocked V_act ℱ' ρ₀ ≤
                  2 * expectedBlocked V_act ℱ' ρ₀ := by gcongr
              linarith
            linarith
          have htail := tail_exp_bound hN3000
          have htail_q : (Real.log (N : ℝ)) ^ 2 *
              Real.exp (-(175 / 18 : ℝ) * (Real.log (N : ℝ)) ^ 2) * q ≤
              (1 / 10000 : ℝ) * q * expectedBlocked V_act ℱ' ρ₀ := by
            have h1 : (Real.log (N : ℝ)) ^ 2 *
                Real.exp (-(175 / 18 : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤
                (1 / 10000 : ℝ) * expectedBlocked V_act ℱ' ρ₀ := by linarith
            calc (Real.log (N : ℝ)) ^ 2 *
                  Real.exp (-(175 / 18 : ℝ) * (Real.log (N : ℝ)) ^ 2) * q
                ≤ ((1 / 10000 : ℝ) * expectedBlocked V_act ℱ' ρ₀) * q := by gcongr
              _ = (1 / 10000 : ℝ) * q * expectedBlocked V_act ℱ' ρ₀ := by ring
          have hqB_nonneg : 0 ≤ q * expectedBlocked V_act ℱ' ρ₀ := mul_nonneg hq.le hB_nonneg
          nlinarith
    -- Combine Step 2 + Step 3
    have hlog_p_pos : 0 < - Real.log (1 - p) := by
      linarith [Real.log_neg (sub_pos.2 hp1) (by linarith : 1 - p < 1)]
    have hneg_nonneg : 0 ≤ negLogIndep V_act ℱ' p := negLogIndep_nonneg hℱ'_hyp hp0 hp1
    have hcomb : minCoverWeight V_act ℱ' q ≤
        (3 / 2 : ℝ) * q * (negLogIndep V_act ℱ' p / (- Real.log (1 - p))) := by
      have h1 : (1.3446 : ℝ) * q * expectedBlocked V_act ℱ' ρ₀ ≤
          (1.3446 : ℝ) * q * ((10 / 9 : ℝ) * (negLogIndep V_act ℱ' p / (- Real.log (1 - p)))) := by
        gcongr
      have hqM_nonneg : 0 ≤ q * (negLogIndep V_act ℱ' p / (- Real.log (1 - p))) :=
        mul_nonneg hq.le (div_nonneg hneg_nonneg hlog_p_pos.le)
      nlinarith
    have hmul : (2 * (- Real.log (1 - p)) / (3 * q)) * minCoverWeight V_act ℱ' q ≤
        (2 * (- Real.log (1 - p)) / (3 * q)) *
          ((3 / 2 : ℝ) * q * (negLogIndep V_act ℱ' p / (- Real.log (1 - p)))) := by
      gcongr
    have hcancel : (2 * (- Real.log (1 - p)) / (3 * q)) *
        ((3 / 2 : ℝ) * q * (negLogIndep V_act ℱ' p / (- Real.log (1 - p)))) =
        negLogIndep V_act ℱ' p := by
      have hq_ne : q ≠ 0 := hq.ne'
      have hlog_ne : Real.log (1 - p) ≠ 0 := by linarith
      field_simp
    linarith

/-- Theorem 1.1 (exponential form):
$$\Pr(V_p \in \mathcal{I}(\mathcal{F})) \le \exp\Bigl(-\frac{2 p}{3 q} \tau_q(\mathcal{F})\Bigr).$$ -/
theorem polylog_cover_probability_ineq_exp
    (V₀ : Finset α) (ℱ : Finset (Finset α)) (hℱ : IsHypergraphOn V₀ ℱ)
    (r : ℕ) (hr : 1 ≤ r) (hbound : ∀ E ∈ ℱ, E.card ≤ r)
    (q p : ℝ) (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hgap : min (30 * (r : ℝ))
      (400000 * (Real.log ((max 2 (activeVerts ℱ).card : ℕ) : ℝ)) ^ 2 *
        Real.log (Real.exp 1 * (r : ℝ))) * q ≤ p) :
    indepProb V₀ ℱ p ≤ Real.exp (-(2 * p / (3 * q)) * minCoverWeight V₀ ℱ q) := by
  have hmain := polylog_cover_probability_ineq V₀ ℱ hℱ r hr hbound q p hq hp0 hp1 hgap
  have hp_le_neglog : p ≤ - Real.log (1 - p) := by
    linarith [Real.log_le_sub_one_of_pos (sub_pos.2 hp1)]
  have hmcw_nonneg : 0 ≤ minCoverWeight V₀ ℱ q := minCoverWeight_nonneg hq.le
  have hle : (2 * p / (3 * q)) * minCoverWeight V₀ ℱ q ≤ negLogIndep V₀ ℱ p := by
    calc (2 * p / (3 * q)) * minCoverWeight V₀ ℱ q
        ≤ (2 * (- Real.log (1 - p)) / (3 * q)) * minCoverWeight V₀ ℱ q := by gcongr
      _ ≤ negLogIndep V₀ ℱ p := hmain
  have hlog_le : Real.log (indepProb V₀ ℱ p) ≤ -(2 * p / (3 * q)) * minCoverWeight V₀ ℱ q := by
    unfold negLogIndep at hle
    linarith
  have hexp := Real.exp_le_exp.2 hlog_le
  rwa [Real.exp_log (indepProb_pos hℱ hp0 hp1)] at hexp

end MainCoverTheorem

end HypergraphSpanning1DensityUniversality
