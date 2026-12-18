module

public import OuterTree
public import SmallEdge
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# BackwardInd: Multi-Sub-Step Backward Induction (Proposition 4.1)

Formalizes Proposition 4.1 (Section 4):
For $N \ge 3000$, $1 \le r \le N$, $\rho_0 \in (0, 1)$, $q > 0$ with
$L = \rho_0 / q \ge 40{,}000 (\ln N)^2 \ln(e r)$ and $r > \frac{7}{28{,}800} L$,
proves the multi-sub-step backward induction over the rank schedule
$k_{i+1} = \lfloor (1 - 1/\ln N) k_i \rfloor$, yielding at $i = 0$
(`backward_induction_at_zero`):
$$\tau_q(\mathcal{F}) \le \frac{3600}{3481} \cdot \frac{13}{10} q B_{\rho_0}(\mathcal{F})
  + (\ln N)^2 e^{-\frac{175}{18} (\ln N)^2} q.$$

## Structure
- **Section 1 (Numeric & Elementary Bounds):** `log_ge_eight`, `exp_33_div_4_lt`,
  `binomLe_le_two_mul_exp`, `switching_tail_le`, `active_step_decay_bound`,
  `card_powerset_Icc_le_pow`.
- **Section 2 (Schedule & Density Sequence):** `rankStep`, `scheduleLen`, `rhoSeq`,
  and all schedule/density/potential bounds.
- **Section 3 (One-Step Combinatorial Covering & Active Tracking):**
  `one_step_cover_ineq`, `one_step_switching_bound`, `one_step_drift_bound`,
  `one_step_active_decay`.
- **Section 4 (Backward Induction & Main Theorem):**
  Inner `r_rem = 0..T_sub` recursion, outer induction `𝒫(s) → ⋯ → 𝒫(0)`, and
  `backward_induction_at_zero`.
-/

@[expose] public section

namespace HypergraphSpanning1DensityUniversality

open scoped BigOperators

section BackwardInduction

variable {α : Type*} [DecidableEq α]

/-! ## Section 1: Numeric & Elementary Bounds -/

private lemma exp_one_lt_27183 : Real.exp 1 < (27183 / 10000 : ℝ) := by
  have h := Real.exp_one_lt_d9
  linarith

private lemma exp_one_gt_271 : (271 / 100 : ℝ) < Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

private lemma log_3000_gt_8 : (8 : ℝ) < Real.log (3000 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp (8 : ℝ) = (Real.exp 1) ^ (8 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  have h2 : (Real.exp 1) ^ (8 : ℕ) < (27183 / 10000 : ℝ) ^ (8 : ℕ) :=
    pow_lt_pow_left₀ exp_one_lt_27183 (Real.exp_pos 1).le (by norm_num)
  have h3 : (27183 / 10000 : ℝ) ^ (8 : ℕ) < 3000 := by norm_num
  linarith

private lemma log_ge_eight {N : ℕ} (hN : 3000 ≤ N) : (8 : ℝ) < Real.log (N : ℝ) := by
  have h1 : (3000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact lt_of_lt_of_le log_3000_gt_8 (Real.log_le_log (by norm_num) h1)

private lemma log_623_gt_one : (1 : ℝ) < Real.log (623 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [exp_one_lt_27183]

private lemma exp_125_lt_35000_div_9_mul_exp_neg7 :
    Real.exp (5 / 4 : ℝ) < (35000 / 9 : ℝ) * Real.exp (-7) := by
  have hpos : 0 < Real.exp (-7 : ℝ) := Real.exp_pos _
  have hEq : Real.exp (5 / 4 : ℝ) / Real.exp (-7) = Real.exp (33 / 4 : ℝ) := by
    rw [← Real.exp_sub]; ring_nf
  rw [← div_lt_iff₀ hpos, hEq]
  have hpow : (Real.exp (33 / 4 : ℝ)) ^ (4 : ℕ) < (35000 / 9 : ℝ) ^ (4 : ℕ) := by
    rw [← Real.exp_nat_mul]
    have h33 : (4 : ℕ) * (33 / 4 : ℝ) = (33 : ℕ) * (1 : ℝ) := by norm_num
    rw [h33, Real.exp_nat_mul]
    have hlt : (Real.exp 1) ^ (33 : ℕ) < (27183 / 10000 : ℝ) ^ (33 : ℕ) :=
      pow_lt_pow_left₀ exp_one_lt_27183 (Real.exp_pos 1).le (by norm_num)
    have hnum : (27183 / 10000 : ℝ) ^ (33 : ℕ) < (35000 / 9 : ℝ) ^ (4 : ℕ) := by norm_num
    linarith
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow

private lemma choose_le_pow_self (n b : ℕ) : n.choose b ≤ n ^ b := by
  calc n.choose b
      ≤ b.factorial * n.choose b := Nat.le_mul_of_pos_left _ (Nat.factorial_pos b)
    _ = n.descFactorial b := (Nat.descFactorial_eq_factorial_mul_choose n b).symm
    _ ≤ n ^ b := Nat.descFactorial_le_pow n b

private lemma binomLe_mono_left {m n : ℕ} (h : m ≤ n) (j : ℕ) : binomLe m j ≤ binomLe n j :=
  Finset.sum_le_sum fun b _ => Nat.choose_le_choose b h

private lemma sum_pow_lt_two_mul_pow {N : ℕ} (hN : 2 ≤ N) (j : ℕ) :
    ∑ b ∈ Finset.range (j + 1), (N : ℝ) ^ b < 2 * (N : ℝ) ^ j := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hsub : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hgeom : (∑ b ∈ Finset.range (j + 1), (N : ℝ) ^ b) * ((N : ℝ) - 1) =
      (N : ℝ) ^ (j + 1) - 1 := by
    have := geom_sum_mul (N : ℝ) (j + 1)
    linarith
  have hge1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hpow : (N : ℝ) ^ (j + 1) = (N : ℝ) * (N : ℝ) ^ j := by rw [pow_succ']
  have hbound : (N : ℝ) ^ (j + 1) - 1 < 2 * (N : ℝ) ^ j * ((N : ℝ) - 1) := by
    have hNj : (0 : ℝ) < (N : ℝ) ^ j := by positivity
    rw [hpow]
    nlinarith
  nlinarith

private lemma binomLe_lt_two_mul_exp {N Vcard k j : ℕ}
    (hN : 3000 ≤ N) (hVN : Vcard ≤ N) (hj : (j : ℝ) < (k : ℝ) / Real.log (N : ℝ)) :
    (binomLe Vcard j : ℝ) < 2 * Real.exp (k : ℝ) := by
  have hlog : 0 < Real.log (N : ℝ) := lt_trans (by norm_num) (log_ge_eight hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1 : (binomLe Vcard j : ℝ) ≤ ∑ b ∈ Finset.range (j + 1), (N : ℝ) ^ b := by
    calc (binomLe Vcard j : ℝ)
        ≤ (binomLe N j : ℝ) := by exact_mod_cast binomLe_mono_left hVN j
      _ = ∑ b ∈ Finset.range (j + 1), ((N.choose b : ℕ) : ℝ) := by
          unfold binomLe; push_cast; rfl
      _ ≤ ∑ b ∈ Finset.range (j + 1), (N : ℝ) ^ b := by
          refine Finset.sum_le_sum fun b _ => ?_
          exact_mod_cast choose_le_pow_self N b
  have h2 : ∑ b ∈ Finset.range (j + 1), (N : ℝ) ^ b < 2 * (N : ℝ) ^ j :=
    sum_pow_lt_two_mul_pow (by omega) j
  have h3 : (N : ℝ) ^ j < Real.exp (k : ℝ) := by
    rw [← Real.exp_log hNpos, ← Real.exp_nat_mul]
    apply Real.exp_lt_exp.2
    exact (lt_div_iff₀ hlog).1 hj
  linarith

private lemma one_add_inv_one_sub_exp_neg7_lt :
    1 + 1 / (1 - Real.exp (-7 : ℝ)) < (5 / 2 : ℝ) := by
  have hexp7 : (3 : ℝ) < Real.exp (7 : ℝ) := by
    have h1 : Real.exp (7 : ℝ) = (Real.exp 1) ^ (7 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 : (271 / 100 : ℝ) ^ (7 : ℕ) < (Real.exp 1) ^ (7 : ℕ) :=
      pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
    have h3 : (3 : ℝ) < (271 / 100 : ℝ) ^ (7 : ℕ) := by norm_num
    linarith
  have hneg7 : Real.exp (-7 : ℝ) < 1 / 3 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 7) (by norm_num)]
    linarith
  have hsub : (2 / 3 : ℝ) < 1 - Real.exp (-7 : ℝ) := by linarith
  have hinv : 1 / (1 - Real.exp (-7 : ℝ)) < 3 / 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  linarith

private lemma switching_tail_le {k : ℕ} (hk : 623 ≤ k) :
    5 * (k : ℝ) ^ 2 * Real.exp (-(9 / 100 : ℝ) * (k : ℝ)) < 1 / 142 := by
  have hkR : (623 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set x : ℝ := (9 / 100 : ℝ) * (k : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hexp : x ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx0 7
  have hfact : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [hfact] at hexp
  have hpow5 : (623 : ℝ) ^ 5 ≤ (k : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hkR 5
  have hcoeff : (710 : ℝ) < (9 / 100 : ℝ) ^ 7 / 5040 * (623 : ℝ) ^ 5 := by norm_num
  have hmul : 710 * (k : ℝ) ^ 2 < x ^ 7 / 5040 := by
    have hEq : x ^ 7 / 5040 = ((9 / 100 : ℝ) ^ 7 / 5040 * (k : ℝ) ^ 5) * (k : ℝ) ^ 2 := by
      simp only [x]; ring
    rw [hEq]
    have h1 : (710 : ℝ) < (9 / 100 : ℝ) ^ 7 / 5040 * (k : ℝ) ^ 5 := by
      have : (9 / 100 : ℝ) ^ 7 / 5040 * (623 : ℝ) ^ 5 ≤
          (9 / 100 : ℝ) ^ 7 / 5040 * (k : ℝ) ^ 5 := by
        gcongr
      linarith
    have hk2 : 0 < (k : ℝ) ^ 2 := by positivity
    nlinarith
  have hgt : 710 * (k : ℝ) ^ 2 < Real.exp x := lt_of_lt_of_le hmul hexp
  have hneg : Real.exp (-(9 / 100 : ℝ) * (k : ℝ)) = (Real.exp x)⁻¹ := by
    simp only [x, ← Real.exp_neg]; ring_nf
  rw [hneg]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  rw [show 5 * (k : ℝ) ^ 2 * (Real.exp x)⁻¹ = (5 * (k : ℝ) ^ 2) / Real.exp x by ring]
  rw [div_lt_iff₀ hexp_pos]
  linarith

private lemma binomLe_weighted_le_one (n Δ : ℕ) (hΔ : Δ ≤ n) :
    (13 / 100 : ℝ) ^ Δ * (87 / 100 : ℝ) ^ (n - Δ) * (binomLe n Δ : ℝ) ≤ 1 := by
  unfold binomLe
  push_cast
  rw [Finset.mul_sum]
  calc ∑ b ∈ Finset.range (Δ + 1),
        (13 / 100 : ℝ) ^ Δ * (87 / 100 : ℝ) ^ (n - Δ) * (n.choose b : ℝ)
      ≤ ∑ b ∈ Finset.range (Δ + 1),
        (13 / 100 : ℝ) ^ b * (87 / 100 : ℝ) ^ (n - b) * (n.choose b : ℝ) := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hbΔ : b ≤ Δ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
        have hbn : b ≤ n := hbΔ.trans hΔ
        have h1 : (13 / 100 : ℝ) ^ Δ = (13 / 100 : ℝ) ^ b * (13 / 100 : ℝ) ^ (Δ - b) := by
          rw [← pow_add, Nat.add_sub_cancel' hbΔ]
        have h2 : (87 / 100 : ℝ) ^ (n - b) =
            (87 / 100 : ℝ) ^ (Δ - b) * (87 / 100 : ℝ) ^ (n - Δ) := by
          rw [← pow_add, show (Δ - b) + (n - Δ) = n - b by omega]
        have h3 : (13 / 100 : ℝ) ^ (Δ - b) ≤ (87 / 100 : ℝ) ^ (Δ - b) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have hnonneg : 0 ≤ (13 / 100 : ℝ) ^ b * (87 / 100 : ℝ) ^ (n - Δ) * (n.choose b : ℝ) := by
          positivity
        calc (13 / 100 : ℝ) ^ Δ * (87 / 100 : ℝ) ^ (n - Δ) * (n.choose b : ℝ)
            = (13 / 100 : ℝ) ^ (Δ - b) *
                ((13 / 100 : ℝ) ^ b * (87 / 100 : ℝ) ^ (n - Δ) * (n.choose b : ℝ)) := by
              rw [h1]; ring
          _ ≤ (87 / 100 : ℝ) ^ (Δ - b) *
                ((13 / 100 : ℝ) ^ b * (87 / 100 : ℝ) ^ (n - Δ) * (n.choose b : ℝ)) :=
              mul_le_mul_of_nonneg_right h3 hnonneg
          _ = (13 / 100 : ℝ) ^ b * (87 / 100 : ℝ) ^ (n - b) * (n.choose b : ℝ) := by
              rw [h2]; ring
    _ ≤ ∑ b ∈ Finset.range (n + 1),
        (13 / 100 : ℝ) ^ b * (87 / 100 : ℝ) ^ (n - b) * (n.choose b : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hΔ))
          (fun _ _ _ => by positivity)
    _ = ((13 / 100 : ℝ) + 87 / 100) ^ n := by
        rw [add_pow]
    _ = 1 := by norm_num

private lemma active_step_decay_bound {k_cur k_next : ℕ}
    (hle : k_next ≤ k_cur)
    (hfrac : ((k_cur - k_next : ℕ) : ℝ) < (13 / 100 : ℝ) * (k_cur : ℝ)) :
    (binomLe k_cur (k_cur - k_next) : ℝ) * (Real.exp (-2 : ℝ)) ^ k_next ≤
      Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ)) := by
  set Δ := k_cur - k_next
  have hΔle : Δ ≤ k_cur := Nat.sub_le k_cur k_next
  have hknext_eq : k_cur - Δ = k_next := Nat.sub_sub_self hle
  have hbw := binomLe_weighted_le_one k_cur Δ hΔle
  rw [hknext_eq] at hbw
  have hpos_w : 0 < (13 / 100 : ℝ) ^ Δ * (87 / 100 : ℝ) ^ k_next := by positivity
  have hbin : (binomLe k_cur Δ : ℝ) ≤ (100 / 13 : ℝ) ^ Δ * (100 / 87 : ℝ) ^ k_next := by
    have hinv : ((13 / 100 : ℝ) ^ Δ * (87 / 100 : ℝ) ^ k_next)⁻¹ =
        (100 / 13 : ℝ) ^ Δ * (100 / 87 : ℝ) ^ k_next := by
      rw [mul_inv, ← inv_pow, ← inv_pow]; norm_num
    rw [← hinv, ← one_div, le_div_iff₀' hpos_w]
    linarith
  have h1 : (binomLe k_cur Δ : ℝ) * (Real.exp (-2 : ℝ)) ^ k_next ≤
      (100 / 13 : ℝ) ^ Δ * ((100 / 87 : ℝ) * Real.exp (-2 : ℝ)) ^ k_next := by
    calc (binomLe k_cur Δ : ℝ) * (Real.exp (-2 : ℝ)) ^ k_next
        ≤ ((100 / 13 : ℝ) ^ Δ * (100 / 87 : ℝ) ^ k_next) * (Real.exp (-2 : ℝ)) ^ k_next :=
          mul_le_mul_of_nonneg_right hbin (by positivity)
      _ = (100 / 13 : ℝ) ^ Δ * ((100 / 87 : ℝ) * Real.exp (-2 : ℝ)) ^ k_next := by
          rw [mul_pow]; ring
  -- Compare via rpow after bounding Δ ≤ (13/100)*k_cur and k_next ≥ (87/100)*k_cur
  have hbase2_lt1 : (100 / 87 : ℝ) * Real.exp (-2 : ℝ) ≤ 1 := by
    have h2 : (271 / 100 : ℝ) ^ (2 : ℕ) < Real.exp (2 : ℝ) := by
      rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
    have hneg2 : Real.exp (-2 : ℝ) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    rw [hneg2, show (100 / 87 : ℝ) * (Real.exp 2)⁻¹ = (100 / 87 : ℝ) / Real.exp 2 by ring,
      div_le_one (Real.exp_pos 2)]
    have : (100 / 87 : ℝ) < (271 / 100 : ℝ) ^ (2 : ℕ) := by norm_num
    linarith
  have hbase2_pos : 0 < (100 / 87 : ℝ) * Real.exp (-2 : ℝ) := by positivity
  have hknext_gt : (87 / 100 : ℝ) * (k_cur : ℝ) ≤ (k_next : ℝ) := by
    have hcast : (k_cur : ℝ) - (k_next : ℝ) = (Δ : ℝ) := (Nat.cast_sub hle).symm
    linarith
  have hrpow1 : (100 / 13 : ℝ) ^ Δ ≤ (100 / 13 : ℝ) ^ ((13 / 100 : ℝ) * (k_cur : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hfrac.le
  have hrpow2 : ((100 / 87 : ℝ) * Real.exp (-2 : ℝ)) ^ k_next ≤
      ((100 / 87 : ℝ) * Real.exp (-2 : ℝ)) ^ ((87 / 100 : ℝ) * (k_cur : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hbase2_pos hbase2_lt1 hknext_gt
  have h2 : (100 / 13 : ℝ) ^ Δ * ((100 / 87 : ℝ) * Real.exp (-2 : ℝ)) ^ k_next ≤
      ((100 / 13 : ℝ) ^ (13 / 100 : ℝ) *
        ((100 / 87 : ℝ) * Real.exp (-2 : ℝ)) ^ (87 / 100 : ℝ)) ^ (k_cur : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hbase2_pos.le]
    exact mul_le_mul hrpow1 hrpow2 (by positivity) (by positivity)
  have hbase_le : (100 / 13 : ℝ) ^ (13 / 100 : ℝ) *
      ((100 / 87 : ℝ) * Real.exp (-2 : ℝ)) ^ (87 / 100 : ℝ) ≤ Real.exp (-(135 / 100 : ℝ)) := by
    have hpow100 : ((100 / 13 : ℝ) ^ (13 / 100 : ℝ) *
        ((100 / 87 : ℝ) * Real.exp (-2 : ℝ)) ^ (87 / 100 : ℝ)) ^ (100 : ℕ) ≤
        (Real.exp (-(135 / 100 : ℝ))) ^ (100 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((100 / 13 : ℝ) ^ _),
        ← Real.rpow_natCast (((100 / 87 : ℝ) * Real.exp (-2 : ℝ)) ^ _),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hbase2_pos.le]
      have h13 : (13 / 100 : ℝ) * (100 : ℕ) = (13 : ℕ) := by norm_num
      have h87 : (87 / 100 : ℝ) * (100 : ℕ) = (87 : ℕ) := by norm_num
      rw [h13, h87, Real.rpow_natCast, Real.rpow_natCast, mul_pow,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      have hLHS : (100 / 13 : ℝ) ^ 13 * ((100 / 87 : ℝ) ^ 87 * Real.exp ((87 : ℕ) * (-2 : ℝ))) =
          ((100 / 13 : ℝ) ^ 13 * (100 / 87 : ℝ) ^ 87) * Real.exp (-174 : ℝ) := by
        norm_num; ring
      have hRHS : Real.exp ((100 : ℕ) * -(135 / 100 : ℝ)) = Real.exp (-135 : ℝ) := by
        congr 1; norm_num
      rw [hLHS, hRHS]
      have h39 : (100 / 13 : ℝ) ^ 13 * (100 / 87 : ℝ) ^ 87 ≤ Real.exp (39 : ℝ) := by
        have hnum : (100 / 13 : ℝ) ^ 13 * (100 / 87 : ℝ) ^ 87 ≤ (271 / 100 : ℝ) ^ (39 : ℕ) := by
          norm_num
        have hexp39 : (271 / 100 : ℝ) ^ (39 : ℕ) ≤ Real.exp (39 : ℝ) := by
          rw [show (39 : ℝ) = (39 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) exp_one_gt_271.le 39
        linarith
      calc ((100 / 13 : ℝ) ^ 13 * (100 / 87 : ℝ) ^ 87) * Real.exp (-174 : ℝ)
          ≤ Real.exp (39 : ℝ) * Real.exp (-174 : ℝ) :=
            mul_le_mul_of_nonneg_right h39 (Real.exp_pos _).le
        _ = Real.exp (-135 : ℝ) := by rw [← Real.exp_add]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le hpow100
  calc (binomLe k_cur Δ : ℝ) * (Real.exp (-2 : ℝ)) ^ k_next
      ≤ (100 / 13 : ℝ) ^ Δ * ((100 / 87 : ℝ) * Real.exp (-2 : ℝ)) ^ k_next := h1
    _ ≤ ((100 / 13 : ℝ) ^ (13 / 100 : ℝ) *
          ((100 / 87 : ℝ) * Real.exp (-2 : ℝ)) ^ (87 / 100 : ℝ)) ^ (k_cur : ℝ) := h2
    _ ≤ (Real.exp (-(135 / 100 : ℝ))) ^ (k_cur : ℝ) :=
        Real.rpow_le_rpow (by positivity) hbase_le (Nat.cast_nonneg _)
    _ = Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ)) := by
        rw [← Real.exp_mul]

private lemma card_powerset_Icc_le_pow {V : Finset α} {N k : ℕ}
    (hN : 3 ≤ N) (hVN : V.card ≤ N) (hk : 2 ≤ k) :
    ((V.powerset.filter fun E => 1 ≤ E.card ∧ E.card ≤ k).card : ℝ) ≤ (N : ℝ) ^ k := by
  have hpart : V.powerset.filter (fun E => 1 ≤ E.card ∧ E.card ≤ k) =
      (Finset.Icc 1 k).biUnion (fun b => V.powersetCard b) := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hEV, h1, hkE⟩; exact ⟨E.card, ⟨h1, hkE⟩, hEV, rfl⟩
    · rintro ⟨b, ⟨h1, hbk⟩, hEV, rfl⟩; exact ⟨hEV, h1, hbk⟩
  have hcard : (V.powerset.filter fun E => 1 ≤ E.card ∧ E.card ≤ k).card =
      ∑ b ∈ Finset.Icc 1 k, V.card.choose b := by
    rw [hpart, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun b _ => Finset.card_powersetCard b V
    · intro b₁ _ b₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro E h1 h2
      exact hne ((Finset.mem_powersetCard.1 h1).2.symm.trans (Finset.mem_powersetCard.1 h2).2)
  rw [hcard]
  have hsplit : ∑ b ∈ Finset.Icc 1 k, V.card.choose b =
      (∑ b ∈ Finset.Ico 1 k, V.card.choose b) + V.card.choose k := by
    have h1k : 1 ≤ k := by omega
    rw [← Finset.sum_Ico_add_eq_sum_Icc h1k]
  rw [hsplit]
  push_cast
  have hlast : (V.card.choose k : ℝ) ≤ (N : ℝ) ^ k / 2 := by
    have h2 : 2 ≤ k.factorial := by
      have : Nat.factorial 2 ≤ k.factorial := Nat.factorial_le hk
      simpa [Nat.factorial] using this
    have hmul : 2 * N.choose k ≤ N ^ k :=
      calc 2 * N.choose k
          ≤ k.factorial * N.choose k := Nat.mul_le_mul_right _ h2
        _ = N.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose N k).symm
        _ ≤ N ^ k := Nat.descFactorial_le_pow N k
    have hle : (V.card.choose k : ℝ) ≤ (N.choose k : ℝ) := by
      exact_mod_cast Nat.choose_le_choose k hVN
    have hmulR : 2 * (N.choose k : ℝ) ≤ (N : ℝ) ^ k := by exact_mod_cast hmul
    linarith
  have hinit : (∑ b ∈ Finset.Ico 1 k, (V.card.choose b : ℝ)) ≤ (N : ℝ) ^ k / 2 := by
    have hsub : ∑ b ∈ Finset.Ico 1 k, (V.card.choose b : ℝ) ≤
        ∑ b ∈ Finset.range k, (N : ℝ) ^ b := by
      calc ∑ b ∈ Finset.Ico 1 k, (V.card.choose b : ℝ)
          ≤ ∑ b ∈ Finset.Ico 1 k, (N : ℝ) ^ b := by
            refine Finset.sum_le_sum fun b _ => ?_
            exact_mod_cast (Nat.choose_le_choose b hVN).trans (choose_le_pow_self N b)
        _ ≤ ∑ b ∈ Finset.range k, (N : ℝ) ^ b := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro b hb
            exact Finset.mem_range.2 (Finset.mem_Ico.1 hb).2
    have hgeom : (∑ b ∈ Finset.range k, (N : ℝ) ^ b) * ((N : ℝ) - 1) = (N : ℝ) ^ k - 1 := by
      have := geom_sum_mul (N : ℝ) k
      linarith
    have hN2 : (2 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hsum0 : 0 ≤ ∑ b ∈ Finset.range k, (N : ℝ) ^ b :=
      Finset.sum_nonneg fun _ _ => by positivity
    nlinarith
  linarith

/-! ## Section 2: Rank Schedule, Density Sequence, and Potential -/

/-- Recursive rank schedule $k_0 = r$, $k_{i+1} = \lfloor (1 - 1/\ln N) k_i \rfloor$. -/
private noncomputable def rankSeq (N r : ℕ) : ℕ → ℕ
  | 0 => r
  | i + 1 => Nat.floor ((1 - 1 / Real.log (N : ℝ)) * (rankSeq N r i : ℝ))

private lemma rankSeq_step_lt {N r : ℕ} (hN : 3000 ≤ N) {i : ℕ} (hpos : 1 ≤ rankSeq N r i) :
    rankSeq N r (i + 1) < rankSeq N r i := by
  have hlog : 0 < Real.log (N : ℝ) := lt_trans (by norm_num) (log_ge_eight hN)
  have hki : (0 : ℝ) < (rankSeq N r i : ℝ) := by exact_mod_cast (show 0 < rankSeq N r i by omega)
  have hlt : (1 - 1 / Real.log (N : ℝ)) * (rankSeq N r i : ℝ) < (rankSeq N r i : ℝ) := by
    have : 0 < 1 / Real.log (N : ℝ) := div_pos one_pos hlog
    nlinarith
  have hfloor : (rankSeq N r (i + 1) : ℝ) ≤ (1 - 1 / Real.log (N : ℝ)) * (rankSeq N r i : ℝ) := by
    simp only [rankSeq]
    exact Nat.floor_le (by
      have h1 : 1 / Real.log (N : ℝ) < 1 := by
        rw [div_lt_one hlog]; linarith [log_ge_eight hN]
      nlinarith)
  exact_mod_cast lt_of_le_of_lt hfloor hlt

private lemma rankSeq_le_sub {N : ℕ} (r : ℕ) (hN : 3000 ≤ N) :
    ∀ i : ℕ, rankSeq N r i ≤ r - i
  | 0 => by simp [rankSeq]
  | i + 1 => by
    have ih := rankSeq_le_sub r hN i
    by_cases h0 : rankSeq N r i = 0
    · simp [rankSeq, h0]
    · have hlt := rankSeq_step_lt hN (show 1 ≤ rankSeq N r i by omega)
      omega

private lemma rankSeq_le_pow {N : ℕ} (r : ℕ) (hN : 3000 ≤ N) :
    ∀ i : ℕ, (rankSeq N r i : ℝ) ≤ (r : ℝ) * (1 - 1 / Real.log (N : ℝ)) ^ i
  | 0 => by simp [rankSeq]
  | i + 1 => by
    have hlog : (8 : ℝ) < Real.log (N : ℝ) := log_ge_eight hN
    have hfac : 0 ≤ 1 - 1 / Real.log (N : ℝ) := by
      have : 1 / Real.log (N : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have ih := rankSeq_le_pow r hN i
    calc (rankSeq N r (i + 1) : ℝ)
        ≤ (1 - 1 / Real.log (N : ℝ)) * (rankSeq N r i : ℝ) :=
          Nat.floor_le (mul_nonneg hfac (Nat.cast_nonneg _))
      _ ≤ (1 - 1 / Real.log (N : ℝ)) * ((r : ℝ) * (1 - 1 / Real.log (N : ℝ)) ^ i) :=
          mul_le_mul_of_nonneg_left ih hfac
      _ = (r : ℝ) * (1 - 1 / Real.log (N : ℝ)) ^ (i + 1) := by rw [pow_succ]; ring

private lemma exists_schedule_stop {N r : ℕ} {L : ℝ} (hN : 3000 ≤ N) (hr1 : 1 ≤ r) (hL : 0 ≤ L) :
    ∃ i : ℕ, 1 ≤ i ∧ (rankSeq N r i : ℝ) ≤ (7 / 28800 : ℝ) * L := by
  refine ⟨r, hr1, ?_⟩
  have h0 : rankSeq N r r = 0 := Nat.eq_zero_of_le_zero (by simpa using rankSeq_le_sub r hN r)
  rw [h0]
  simp only [Nat.cast_zero]
  positivity

/-- Iterated thinned density sequence $\rho_0, \rho_1, \dots$. -/
private noncomputable def rhoSeq (ρ₀ γ : ℝ) : ℕ → ℝ
  | 0 => ρ₀
  | t + 1 => thinNextDensity (rhoSeq ρ₀ γ t) γ

private lemma rhoSeq_pos_lt_one {ρ₀ γ : ℝ} (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ t : ℕ, 0 < rhoSeq ρ₀ γ t ∧ rhoSeq ρ₀ γ t < 1
  | 0 => ⟨hρ0, hρ1⟩
  | t + 1 => by
    have ⟨hp, hl⟩ := rhoSeq_pos_lt_one hρ0 hρ1 hγ0 hγ1 t
    exact ⟨thinNextDensity_pos hp hl hγ0 hγ1, thinNextDensity_lt_one hp hl hγ0 hγ1⟩

private lemma rhoSeq_ge_pow {ρ₀ γ : ℝ} (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ t : ℕ, (1 - γ) ^ t * ρ₀ ≤ rhoSeq ρ₀ γ t
  | 0 => by simp [rhoSeq]
  | t + 1 => by
    have ⟨hp, hl⟩ := rhoSeq_pos_lt_one hρ0 hρ1 hγ0 hγ1 t
    have ih := rhoSeq_ge_pow hρ0 hρ1 hγ0 hγ1 t
    calc (1 - γ) ^ (t + 1) * ρ₀
        = (1 - γ) * ((1 - γ) ^ t * ρ₀) := by rw [pow_succ']; ring
      _ ≤ (1 - γ) * rhoSeq ρ₀ γ t := mul_le_mul_of_nonneg_left ih (by linarith)
      _ ≤ thinNextDensity (rhoSeq ρ₀ γ t) γ := thinNextDensity_ge_mul hp hl hγ0 hγ1

private lemma one_sub_mul_le_pow_one_sub {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∀ t : ℕ, 1 - (t : ℝ) * γ ≤ (1 - γ) ^ t
  | 0 => by simp
  | t + 1 => by
    have ih := one_sub_mul_le_pow_one_sub hγ0 hγ1 t
    have hsq : 0 ≤ (t : ℝ) * γ ^ 2 := by positivity
    calc 1 - ((t + 1 : ℕ) : ℝ) * γ
        = (1 - (t : ℝ) * γ) - γ := by push_cast; ring
      _ ≤ (1 - γ) * (1 - (t : ℝ) * γ) := by nlinarith
      _ ≤ (1 - γ) * (1 - γ) ^ t := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - γ) ^ (t + 1) := by rw [pow_succ']

/-- Potential weight $\alpha_t = 1 + \frac{T_{\mathrm{tot}} - t}{25 T_{\mathrm{tot}}}$. -/
private noncomputable def alphaWeight (T_tot t : ℕ) : ℝ :=
  1 + ((T_tot : ℝ) - (t : ℝ)) / (25 * (T_tot : ℝ))

/-- Potential $\widetilde{\Psi}_t(\mathcal{H}) = \alpha_t B_{\rho_t}(\mathcal{H}) + \frac{13}{50} \widetilde{D}(\mathcal{H}, \rho_t)$. -/
private noncomputable def potentialPsi (T_tot : ℕ) (ρ₀ γ : ℝ) (t : ℕ)
    (V : Finset α) (ℋ : Finset (Finset α)) : ℝ :=
  alphaWeight T_tot t * expectedBlocked V ℋ (rhoSeq ρ₀ γ t) +
    (13 / 50 : ℝ) * hcSlack V ℋ (rhoSeq ρ₀ γ t)

/-! ## Section 3: One-Step Combinatorial Covering, Switching, Drift, and Active Decay -/

private lemma coverWeight_image_singleton (q : ℝ) (S : Finset α) :
    coverWeight q (S.image fun u => ({u} : Finset α)) = q * (S.card : ℝ) := by
  unfold coverWeight
  rw [Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)]
  simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma exists_mem_thinRemHyp_subset_sdiff
    {V : Finset α} {ℋ : Finset (Finset α)} {A E : Finset α}
    (hℋ : IsAntichainOn V ℋ) (hA : A ∈ indepSets V ℋ) (hE : E ∈ ℋ)
    (hdisj : Disjoint (E \ A) (blockedSet V ℋ A)) :
    ∃ F ∈ thinRemHyp ℋ A, F ⊆ E \ A := by
  have hmem : E \ A ∈ ℋ.image (· \ A) := Finset.mem_image_of_mem _ hE
  rcases exists_mem_minFamily_subset hmem with ⟨F, hFmin, hFsub⟩
  refine ⟨F, Finset.mem_filter.2 ⟨hFmin, ?_⟩, hFsub⟩
  rcases Finset.mem_image.1 (minFamily_subset _ hFmin) with ⟨E', hE', rfl⟩
  have hne : (E' \ A).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact (mem_indepSets.1 hA).2 E' hE' (Finset.sdiff_eq_empty_iff_subset.1 hemp)
  by_contra hlt2
  have hcard1 : (E' \ A).card = 1 := by
    have hpos : 0 < (E' \ A).card := Finset.card_pos.2 hne
    omega
  rcases Finset.card_eq_one.1 hcard1 with ⟨u, huEq⟩
  have hu_mem : u ∈ E' \ A := by rw [huEq]; exact Finset.mem_singleton_self u
  have huV : u ∈ V \ A := Finset.mem_sdiff.2 ⟨(hℋ.1 E' hE').2 (Finset.mem_sdiff.1 hu_mem).1,
    (Finset.mem_sdiff.1 hu_mem).2⟩
  have hE'sub : E' ⊆ insert u A := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Finset.mem_insert_of_mem hxA
    · have : x ∈ E' \ A := Finset.mem_sdiff.2 ⟨hx, hxA⟩
      rw [huEq, Finset.mem_singleton] at this
      rw [this]
      exact Finset.mem_insert_self u A
  have hu_blk : u ∈ blockedSet V ℋ A := by
    refine Finset.mem_filter.2 ⟨huV, fun hins => ?_⟩
    exact (mem_indepSets.1 hins).2 E' hE' hE'sub
  exact Finset.disjoint_left.1 hdisj (hFsub hu_mem) hu_blk

private lemma list_sum_map_const_mul {β : Type*} (L : List β) (w : β → ℝ) (c : ℝ) :
    (L.map fun x => w x * c).sum = (L.map w).sum * c := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih, add_mul]

private lemma list_sum_map_add {β : Type*} (L : List β) (f g : β → ℝ) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

private lemma list_sum_map_le {β : Type*} (L : List β) (f g : β → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private lemma list_sum_map_filter_ite {β : Type*} (L : List β) (p : β → Bool) (f : β → ℝ) :
    ((L.filter p).map f).sum = (L.map fun x => if p x then f x else 0).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x = true
    · simp [hx, ih]
    · simp [hx, ih]

private lemma coverWeight_fTopRout_eq_sum
    {V : Finset α} {ℋ 𝒢_act : Finset (Finset α)} {k_cur k_next : ℕ} {ρ γ c q : ℝ}
    {A : Finset α} (hrank : ∀ E ∈ 𝒢_act, E.card ≤ k_cur) :
    coverWeight q (fTopRout V ℋ 𝒢_act k_next ρ γ c A) =
      ∑ j ∈ Finset.range (k_cur - k_next),
        coverWeight q ((fTopRout V ℋ 𝒢_act k_next ρ γ c A).filter fun F => F.card = k_cur - j) := by
  classical
  set S := fTopRout V ℋ 𝒢_act k_next ρ γ c A
  have hpart : S = (Finset.range (k_cur - k_next)).biUnion
      (fun j => S.filter fun F => F.card = k_cur - j) := by
    ext F
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hF
      have hFtop : F ∈ fTop V ℋ 𝒢_act k_next A := (Finset.mem_filter.1 hF).1
      have hgt : k_next < F.card := (Finset.mem_filter.1 hFtop).2
      have hFkA : F ∈ kAStar V ℋ 𝒢_act A := (Finset.mem_filter.1 hFtop).1
      rcases (Finset.mem_filter.1 hFkA).2 with ⟨G, hG, hFG⟩
      have hGmem := minFamily_subset _ hG
      rcases Finset.mem_image.1 (Finset.mem_filter.1 hGmem).1 with ⟨E, hE, rfl⟩
      have hle : F.card ≤ k_cur :=
        (Finset.card_le_card hFG).trans ((Finset.card_le_card Finset.sdiff_subset).trans (hrank E hE))
      refine ⟨k_cur - F.card, by omega, hF, by omega⟩
    · rintro ⟨_, _, hF, _⟩; exact hF
  unfold coverWeight
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  intro j₁ hj₁ j₂ hj₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro F h1 h2
  have h1' := (Finset.mem_filter.1 h1).2
  have h2' := (Finset.mem_filter.1 h2).2
  have hj1 := Finset.mem_range.1 hj₁
  have hj2 := Finset.mem_range.1 hj₂
  omega

private lemma coverWeight_cCliffTop_eq_sum
    {V : Finset α} {ℋ 𝒢_act : Finset (Finset α)} {k_cur k_next : ℕ} {ρ γ c q : ℝ}
    {A : Finset α} (hrank : ∀ E ∈ 𝒢_act, E.card ≤ k_cur) :
    coverWeight q (cCliffTop V ℋ 𝒢_act k_next ρ γ c A) =
      ∑ j ∈ Finset.Ico 1 (k_cur - k_next),
        coverWeight q ((cCliffTop V ℋ 𝒢_act k_next ρ γ c A).filter fun I => I.card = k_cur - j) := by
  classical
  set S := cCliffTop V ℋ 𝒢_act k_next ρ γ c A
  have hpart : S = (Finset.Ico 1 (k_cur - k_next)).biUnion
      (fun j => S.filter fun I => I.card = k_cur - j) := by
    ext I
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter]
    constructor
    · intro hI
      have hI' := Finset.mem_filter.1 hI
      have hInd : I ∈ indepSets (thinRemVerts V ℋ A) (thinRemHyp ℋ A) := hI'.1
      have hgt : k_next < I.card := hI'.2.1
      rcases hI'.2.2.1 with ⟨F, hFtop, hIF⟩
      have hFkA : F ∈ kAStar V ℋ 𝒢_act A := (Finset.mem_filter.1 hFtop).1
      have hFhyp : F ∈ thinRemHyp ℋ A := (Finset.mem_filter.1 hFkA).1
      have hne : I ≠ F := fun heq => (mem_indepSets.1 hInd).2 F hFhyp (by rw [heq])
      have hIltF : I.card < F.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hIF, hne⟩)
      rcases (Finset.mem_filter.1 hFkA).2 with ⟨G, hG, hFG⟩
      have hGmem := minFamily_subset _ hG
      rcases Finset.mem_image.1 (Finset.mem_filter.1 hGmem).1 with ⟨E, hE, rfl⟩
      have hFle : F.card ≤ k_cur :=
        (Finset.card_le_card hFG).trans ((Finset.card_le_card Finset.sdiff_subset).trans (hrank E hE))
      refine ⟨k_cur - I.card, ⟨by omega, by omega⟩, hI, by omega⟩
    · rintro ⟨_, _, hI, _⟩; exact hI
  unfold coverWeight
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  intro j₁ hj₁ j₂ hj₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro I h1 h2
  have h1' := (Finset.mem_filter.1 h1).2
  have h2' := (Finset.mem_filter.1 h2).2
  have hj1 := (Finset.mem_Ico.1 hj₁).2
  have hj2 := (Finset.mem_Ico.1 hj₂).2
  omega

/-- Combined switching bound across all $j < \Delta_i$ at step $t$. -/
private lemma one_step_switching_bound
    {V' : Finset α} {ℋ 𝒢_act : Finset (Finset α)} {N k_cur k_next T_tot : ℕ}
    {ρ γ q : ℝ}
    (hN : 3000 ≤ N) (hVN : V'.card ≤ N)
    (hℋ : IsAntichainOn V' ℋ) (h𝒢sub : 𝒢_act ⊆ ℋ)
    (hrank : ∀ E ∈ 𝒢_act, E.card ≤ k_cur)
    (hk623 : 623 ≤ k_cur) (hk1 : 1 ≤ k_next) (hklt : k_next < k_cur)
    (hk_diff : ((k_cur - k_next : ℕ) : ℝ) < (k_cur : ℝ) / Real.log (N : ℝ) + 1)
    (hk_next_gt : (873 / 1000 : ℝ) * (k_cur : ℝ) < (k_next : ℝ))
    (hT_lt : (T_tot : ℝ) < (k_cur : ℝ)) (hT_pos : 0 < T_tot)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hq : 0 < q)
    (hR : Real.exp (5 / 4 : ℝ) < Real.exp (-7 : ℝ) * γ * (ρ / q) / (1 - γ * ρ)) :
    ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A *
      (coverWeight q (fTopRout V' ℋ 𝒢_act k_next ρ γ (Real.exp (-7)) A) +
       coverWeight q (cCliffTop V' ℋ 𝒢_act k_next ρ γ (Real.exp (-7)) A)) ≤
    (1 / (142 * (T_tot : ℝ))) * q * expectedBlocked V' ℋ ρ := by
  set c : ℝ := Real.exp (-7)
  have hc0 : 0 < c := Real.exp_pos (-7)
  have hc1 : c < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have h1mγρ : 0 < 1 - γ * ρ := by nlinarith
  have hR_inv : (1 - γ * ρ) / (c * γ * (ρ / q)) < Real.exp (-(5 / 4 : ℝ)) := by
    have hcγρq : 0 < c * γ * (ρ / q) := by positivity
    rw [Real.exp_neg, lt_inv_comm₀ (div_pos h1mγρ hcγρq) (Real.exp_pos _)]
    simpa [inv_div] using hR
  -- Expected blocked count bounded by total expectedBlocked
  have hS_le_B : ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A * (blockedSet V' ℋ A).card ≤
      expectedBlocked V' ℋ ρ := by
    rw [expectedBlocked_thin_decomp hℋ hρ0 hρ1 hγ0 hγ1]
    refine Finset.sum_le_sum fun A hA => ?_
    have hlaw : 0 ≤ thinLaw V' ℋ ρ γ A := thinLaw_nonneg hℋ.1 hρ0 hρ1 hγ0 hγ1 A
    have hB : 0 ≤ expectedBlocked (thinRemVerts V' ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) :=
      expectedBlocked_nonneg (thinRemHyp_isAntichainOn hℋ hA).1
        (thinNextDensity_pos hρ0 hρ1 hγ0 hγ1) (thinNextDensity_lt_one hρ0 hρ1 hγ0 hγ1)
    nlinarith
  -- Per-j bound: binomLe * R^{-(k_cur - j - 1)} < 2 * exp(-0.09 * k_cur)
  have hterm : ∀ j ∈ Finset.range (k_cur - k_next),
      (binomLe V'.card j : ℝ) * ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (k_cur - j - 1) ≤
      2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ)) := by
    intro j hj
    have hj_lt : j < k_cur - k_next := Finset.mem_range.1 hj
    have hj_real : (j : ℝ) < (k_cur : ℝ) / Real.log (N : ℝ) := by
      have : (j : ℝ) + 1 ≤ ((k_cur - k_next : ℕ) : ℝ) := by exact_mod_cast hj_lt
      linarith
    have hbin : (binomLe V'.card j : ℝ) < 2 * Real.exp (k_cur : ℝ) :=
      binomLe_lt_two_mul_exp hN hVN hj_real
    have hexp_ge : (873 / 1000 : ℝ) * (k_cur : ℝ) ≤ ((k_cur - j - 1 : ℕ) : ℝ) := by
      have : k_next ≤ k_cur - j - 1 := by omega
      have : (k_next : ℝ) ≤ ((k_cur - j - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hpow_le : ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (k_cur - j - 1) ≤
        Real.exp (-(5 / 4 : ℝ) * ((k_cur - j - 1 : ℕ) : ℝ)) := by
      calc ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (k_cur - j - 1)
          ≤ (Real.exp (-(5 / 4 : ℝ))) ^ (k_cur - j - 1) :=
            pow_le_pow_left₀ (by positivity) hR_inv.le _
        _ = Real.exp (-(5 / 4 : ℝ) * ((k_cur - j - 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_nat_mul]; ring_nf
    have hmul_exp : 2 * Real.exp (k_cur : ℝ) *
        Real.exp (-(5 / 4 : ℝ) * ((k_cur - j - 1 : ℕ) : ℝ)) ≤
        2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add]
      gcongr
      linarith
    calc (binomLe V'.card j : ℝ) * ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (k_cur - j - 1)
        ≤ (2 * Real.exp (k_cur : ℝ)) *
            Real.exp (-(5 / 4 : ℝ) * ((k_cur - j - 1 : ℕ) : ℝ)) :=
          mul_le_mul hbin.le hpow_le (by positivity) (by positivity)
      _ ≤ 2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ)) := hmul_exp
  have hB0 : 0 ≤ expectedBlocked V' ℋ ρ := expectedBlocked_nonneg hℋ.1 hρ0 hρ1
  -- Routable sum
  have hrout : ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A *
      coverWeight q (fTopRout V' ℋ 𝒢_act k_next ρ γ c A) ≤
      (k_cur : ℝ) * (2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ))) * q *
        expectedBlocked V' ℋ ρ := by
    calc ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A *
            coverWeight q (fTopRout V' ℋ 𝒢_act k_next ρ γ c A)
        = ∑ j ∈ Finset.range (k_cur - k_next),
            ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A *
              coverWeight q ((fTopRout V' ℋ 𝒢_act k_next ρ γ c A).filter
                fun F => F.card = k_cur - j) := by
          simp_rw [coverWeight_fTopRout_eq_sum hrank, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range (k_cur - k_next),
            (2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ))) * q * expectedBlocked V' ℋ ρ := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_le : j ≤ k_cur - k_next - 1 := by
            have := Finset.mem_range.1 hj; omega
          have hrb := routable_switching_bound hℋ h𝒢sub hrank hk1 hklt hj_le
            hρ0 hρ1 hγ0 hγ1 hc0 hc1 hq
          calc _ ≤ (binomLe V'.card j : ℝ) *
                  ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (k_cur - j - 1) * q *
                  (∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A * (blockedSet V' ℋ A).card) := hrb
            _ ≤ (2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ))) * q *
                  expectedBlocked V' ℋ ρ := by
                have h1 := mul_le_mul_of_nonneg_right (hterm j hj) hq.le
                have hS0 : 0 ≤ ∑ A ∈ indepSets V' ℋ,
                    thinLaw V' ℋ ρ γ A * (blockedSet V' ℋ A).card :=
                  Finset.sum_nonneg fun A _ =>
                    mul_nonneg (thinLaw_nonneg hℋ.1 hρ0 hρ1 hγ0 hγ1 A) (Nat.cast_nonneg _)
                exact mul_le_mul h1 hS_le_B hS0 (by positivity)
      _ = ((k_cur - k_next : ℕ) : ℝ) *
            ((2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ))) * q * expectedBlocked V' ℋ ρ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (k_cur : ℝ) * (2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ))) * q *
            expectedBlocked V' ℋ ρ := by
          have hle : ((k_cur - k_next : ℕ) : ℝ) ≤ (k_cur : ℝ) := by
            exact_mod_cast Nat.sub_le k_cur k_next
          have hnn : 0 ≤ (2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ))) *
              q * expectedBlocked V' ℋ ρ := by positivity
          have hmul := mul_le_mul_of_nonneg_right hle hnn
          linarith
  -- Cliff sum
  have hcliff : ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A *
      coverWeight q (cCliffTop V' ℋ 𝒢_act k_next ρ γ c A) ≤
      (1 / (1 - c)) * (k_cur : ℝ) * (2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ))) * q *
        expectedBlocked V' ℋ ρ := by
    calc ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A *
            coverWeight q (cCliffTop V' ℋ 𝒢_act k_next ρ γ c A)
        = ∑ j ∈ Finset.Ico 1 (k_cur - k_next),
            ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A *
              coverWeight q ((cCliffTop V' ℋ 𝒢_act k_next ρ γ c A).filter
                fun I => I.card = k_cur - j) := by
          simp_rw [coverWeight_cCliffTop_eq_sum hrank, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.Ico 1 (k_cur - k_next),
            (1 / (1 - c)) * (2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ))) * q *
              expectedBlocked V' ℋ ρ := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Ico.1 hj).1
          have hj_lt : j < k_cur - k_next := (Finset.mem_Ico.1 hj).2
          have hj_le : j ≤ k_cur - k_next - 1 := by omega
          have hcb := cliff_switching_bound hℋ h𝒢sub hrank hk1 hklt hj1 hj_le
            hρ0 hρ1 hγ0 hγ1 hc0 hc1 hq
          have h1mc : 0 ≤ 1 / (1 - c) := by positivity
          calc _ ≤ (1 / (1 - c)) * (binomLe V'.card j : ℝ) *
                  ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (k_cur - j - 1) * q *
                  expectedBlocked V' ℋ ρ := hcb
            _ = (1 / (1 - c)) *
                  ((binomLe V'.card j : ℝ) *
                    ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (k_cur - j - 1)) *
                  (q * expectedBlocked V' ℋ ρ) := by ring
            _ ≤ (1 / (1 - c)) * (2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ))) *
                  (q * expectedBlocked V' ℋ ρ) := by
                have h1 := mul_le_mul_of_nonneg_left
                  (hterm j (Finset.mem_range.2 hj_lt)) h1mc
                exact mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = _ := by ring
      _ = ((Finset.Ico 1 (k_cur - k_next)).card : ℝ) *
            ((1 / (1 - c)) * (2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ))) * q *
              expectedBlocked V' ℋ ρ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k_cur : ℝ) *
            ((1 / (1 - c)) * (2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ))) * q *
              expectedBlocked V' ℋ ρ) := by
          have hcard : ((Finset.Ico 1 (k_cur - k_next)).card : ℝ) ≤ (k_cur : ℝ) := by
            rw [Nat.card_Ico]; exact_mod_cast (show k_cur - k_next - 1 ≤ k_cur by omega)
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (1 / (1 - c)) * (k_cur : ℝ) * (2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ))) * q *
            expectedBlocked V' ℋ ρ := by ring
  -- Combine routable + cliff and apply switching_tail_le
  have hsum_eq : ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A *
      (coverWeight q (fTopRout V' ℋ 𝒢_act k_next ρ γ c A) +
       coverWeight q (cCliffTop V' ℋ 𝒢_act k_next ρ γ c A)) =
      (∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A *
        coverWeight q (fTopRout V' ℋ 𝒢_act k_next ρ γ c A)) +
      (∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A *
        coverWeight q (cCliffTop V' ℋ 𝒢_act k_next ρ γ c A)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ => mul_add _ _ _
  rw [hsum_eq]
  have h52 := one_add_inv_one_sub_exp_neg7_lt
  have htail := switching_tail_le hk623
  have hTpos : (0 : ℝ) < (T_tot : ℝ) := by exact_mod_cast hT_pos
  have hcoeff : (1 + 1 / (1 - c)) * (k_cur : ℝ) * (2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ))) ≤
      1 / (142 * (T_tot : ℝ)) := by
    have h1 : (1 + 1 / (1 - c)) * (k_cur : ℝ) * (2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ))) ≤
        5 * (k_cur : ℝ) * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ)) := by
      have hkpos : 0 ≤ (k_cur : ℝ) * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ)) := by positivity
      have : (1 + 1 / (1 - c)) * 2 ≤ 5 := by linarith
      nlinarith
    have h2 : 5 * (k_cur : ℝ) * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ)) * (T_tot : ℝ) ≤
        5 * (k_cur : ℝ) ^ 2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ)) := by
      have : 0 ≤ 5 * (k_cur : ℝ) * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ)) := by positivity
      nlinarith
    have h3 : 5 * (k_cur : ℝ) * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ)) ≤
        1 / (142 * (T_tot : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  calc _ ≤ (1 + 1 / (1 - c)) * (k_cur : ℝ) * (2 * Real.exp (-(9 / 100 : ℝ) * (k_cur : ℝ))) *
            (q * expectedBlocked V' ℋ ρ) := by linarith
    _ ≤ (1 / (142 * (T_tot : ℝ))) * (q * expectedBlocked V' ℋ ρ) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = (1 / (142 * (T_tot : ℝ))) * q * expectedBlocked V' ℋ ρ := by ring

/-- One-step outer-tree + thinning + switching drift bound (combining Lemma 2.4, Lemma 3.1,
and Theorem 3.3(1)). -/
private lemma one_step_potential_drift
    {V' : Finset α} {ℋ 𝒢_act : Finset (Finset α)} {N k_cur k_next T_tot t : ℕ}
    {ρ₀ γ q : ℝ}
    (hN : 3000 ≤ N) (hVN : V'.card ≤ N)
    (hℋ : IsAntichainOn V' ℋ) (h𝒢sub : 𝒢_act ⊆ ℋ)
    (hrank : ∀ E ∈ 𝒢_act, E.card ≤ k_cur)
    (hk623 : 623 ≤ k_cur) (hk1 : 1 ≤ k_next) (hklt : k_next < k_cur)
    (hk_diff : ((k_cur - k_next : ℕ) : ℝ) < (k_cur : ℝ) / Real.log (N : ℝ) + 1)
    (hk_next_gt : (873 / 1000 : ℝ) * (k_cur : ℝ) < (k_next : ℝ))
    (hT_lt : (T_tot : ℝ) < (k_cur : ℝ)) (hT_ge9 : 9 ≤ T_tot) (ht_lt : t < T_tot)
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1)
    (hγ_eq : γ = 1 / (8 * (T_tot : ℝ))) (hq : 0 < q)
    (hR : Real.exp (5 / 4 : ℝ) <
      Real.exp (-7 : ℝ) * γ * (rhoSeq ρ₀ γ t / q) / (1 - γ * rhoSeq ρ₀ γ t))
    (T_of : ∀ A : Finset α, A ∈ indepSets V' ℋ →
      OuterTreeResult (thinRemVerts V' ℋ A) (thinRemHyp ℋ A)
        (rhoSeq ρ₀ γ (t + 1)) (Real.exp (-5))) :
    ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
      (q * ((blockedSet V' ℋ A).card : ℝ) +
       coverWeight q (fTopRout V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A) +
       coverWeight q (cCliffTop V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A) +
       if hA : A ∈ indepSets V' ℋ then
         ((T_of A hA).leaves.map fun ℓ => ℓ.prob * (q * (ℓ.D.card : ℝ))).sum
       else 0) ≤
    (3600 / 3481 : ℝ) * q * (potentialPsi T_tot ρ₀ γ t V' ℋ -
      ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
        if hA : A ∈ indepSets V' ℋ then
          ((T_of A hA).leaves.map fun ℓ =>
            ℓ.prob * potentialPsi T_tot ρ₀ γ (t + 1) ℓ.V ℓ.ℋ).sum
        else 0) := by
  have hT_pos : 0 < T_tot := by omega
  have hTR : (9 : ℝ) ≤ (T_tot : ℝ) := by exact_mod_cast hT_ge9
  have hγ0 : 0 < γ := by rw [hγ_eq]; positivity
  have hγ1 : γ < 1 := by rw [hγ_eq, div_lt_one (by positivity)]; linarith
  have ⟨hρt0, hρt1⟩ := rhoSeq_pos_lt_one hρ0 hρ1 hγ0 hγ1 t
  have hγ_ratio : γ / (1 - γ) ≤ 9 / (71 * (T_tot : ℝ)) := by
    rw [hγ_eq]
    have h1 : 1 - 1 / (8 * (T_tot : ℝ)) = (8 * (T_tot : ℝ) - 1) / (8 * (T_tot : ℝ)) := by
      field_simp
    rw [h1, div_div_div_cancel_right₀ (by positivity)]
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have hα_ge1 : 1 ≤ alphaWeight T_tot (t + 1) := by
    unfold alphaWeight
    have hle : ((t + 1 : ℕ) : ℝ) ≤ (T_tot : ℝ) := by exact_mod_cast ht_lt
    have : 0 ≤ ((T_tot : ℝ) - ((t + 1 : ℕ) : ℝ)) / (25 * (T_tot : ℝ)) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have hα_le : alphaWeight T_tot (t + 1) ≤ 1 + 1 / 25 := by
    unfold alphaWeight
    have h1 : ((T_tot : ℝ) - ((t + 1 : ℕ) : ℝ)) / (25 * (T_tot : ℝ)) ≤
        (T_tot : ℝ) / (25 * (T_tot : ℝ)) := by
      gcongr; linarith [Nat.cast_nonneg (α := ℝ) (t + 1)]
    have h2 : (T_tot : ℝ) / (25 * (T_tot : ℝ)) = 1 / 25 := by field_simp
    linarith
  have hα_diff : alphaWeight T_tot t - alphaWeight T_tot (t + 1) = 1 / (25 * (T_tot : ℝ)) := by
    unfold alphaWeight
    push_cast
    field_simp
    ring
  -- Step 1: Thinning drift for Ψ
  have hB_decomp := expectedBlocked_thin_decomp hℋ hρt0 hρt1 hγ0 hγ1
  have hD_drift := thin_kl_drift hℋ hρt0 hρt1 hγ0 hγ1
  have hS_nonneg : 0 ≤ ∑ A ∈ indepSets V' ℋ,
      thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A * ((blockedSet V' ℋ A).card : ℝ) :=
    Finset.sum_nonneg fun A _ =>
      mul_nonneg (thinLaw_nonneg hℋ.1 hρt0 hρt1 hγ0 hγ1 A) (Nat.cast_nonneg _)
  have hB_nonneg : 0 ≤ expectedBlocked V' ℋ (rhoSeq ρ₀ γ t) :=
    expectedBlocked_nonneg hℋ.1 hρt0 hρt1
  have hthin_psi :
      (∑ A ∈ indepSets V' ℋ,
        thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A * ((blockedSet V' ℋ A).card : ℝ)) +
      (1 / (142 * (T_tot : ℝ))) * expectedBlocked V' ℋ (rhoSeq ρ₀ γ t) ≤
      potentialPsi T_tot ρ₀ γ t V' ℋ -
      ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
        potentialPsi T_tot ρ₀ γ (t + 1) (thinRemVerts V' ℋ A) (thinRemHyp ℋ A) := by
    have hsum_psi :
        ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
          potentialPsi T_tot ρ₀ γ (t + 1) (thinRemVerts V' ℋ A) (thinRemHyp ℋ A) =
        alphaWeight T_tot (t + 1) *
          (∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
            expectedBlocked (thinRemVerts V' ℋ A) (thinRemHyp ℋ A) (rhoSeq ρ₀ γ (t + 1))) +
        (13 / 50 : ℝ) *
          (∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
            hcSlack (thinRemVerts V' ℋ A) (thinRemHyp ℋ A) (rhoSeq ρ₀ γ (t + 1))) := by
      simp only [potentialPsi, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun A _ => by ring
    have hB_split :
        expectedBlocked V' ℋ (rhoSeq ρ₀ γ t) =
        (∑ A ∈ indepSets V' ℋ,
          thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A * ((blockedSet V' ℋ A).card : ℝ)) +
        (∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
          expectedBlocked (thinRemVerts V' ℋ A) (thinRemHyp ℋ A) (rhoSeq ρ₀ γ (t + 1))) := by
      rw [hB_decomp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ => by simp only [rhoSeq]; ring
    have hD_bound :
        ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
          hcSlack (thinRemVerts V' ℋ A) (thinRemHyp ℋ A) (rhoSeq ρ₀ γ (t + 1)) ≤
        hcSlack V' ℋ (rhoSeq ρ₀ γ t) +
          (9 / (71 * (T_tot : ℝ))) * expectedBlocked V' ℋ (rhoSeq ρ₀ γ t) := by
      have h1 : (γ / (1 - γ)) * expectedBlocked V' ℋ (rhoSeq ρ₀ γ t) ≤
          (9 / (71 * (T_tot : ℝ))) * expectedBlocked V' ℋ (rhoSeq ρ₀ γ t) :=
        mul_le_mul_of_nonneg_right hγ_ratio hB_nonneg
      simpa only [rhoSeq] using le_trans hD_drift (by linarith)
    have hcoef_id :
        1 / (25 * (T_tot : ℝ)) - (13 / 50 : ℝ) * (9 / (71 * (T_tot : ℝ))) =
          1 / (142 * (T_tot : ℝ)) := by
      field_simp; ring
    rw [hsum_psi]
    unfold potentialPsi
    nlinarith
  -- Step 2: Switching bound
  have hsw := one_step_switching_bound hN hVN hℋ h𝒢sub hrank hk623 hk1 hklt
    hk_diff hk_next_gt hT_lt hT_pos hρt0 hρt1 hγ0 hγ1 hq hR
  -- Step 3: Outer-tree drift for each A
  have hlam : (1 + (1 / 25 : ℝ)) / (Real.log (1 / Real.exp (-5 : ℝ)) - 1) = (13 / 50 : ℝ) := by
    rw [Real.log_div one_ne_zero (Real.exp_pos _).ne', Real.log_one, Real.log_exp]
    norm_num
  have htree :
      ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
        (if hA : A ∈ indepSets V' ℋ then
          ((T_of A hA).leaves.map fun ℓ => ℓ.prob * (q * (ℓ.D.card : ℝ))).sum
        else 0) ≤
      q * ((∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
            potentialPsi T_tot ρ₀ γ (t + 1) (thinRemVerts V' ℋ A) (thinRemHyp ℋ A)) -
           (∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
            if hA : A ∈ indepSets V' ℋ then
              ((T_of A hA).leaves.map fun ℓ =>
                ℓ.prob * potentialPsi T_tot ρ₀ γ (t + 1) ℓ.V ℓ.ℋ).sum
            else 0)) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun A hA => ?_
    simp only [dite_eq_left hA]
    have hlaw : 0 ≤ thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A :=
      thinLaw_nonneg hℋ.1 hρt0 hρt1 hγ0 hγ1 A
    have hdr := (T_of A hA).drift (1 / 25) (by norm_num) (alphaWeight T_tot (t + 1)) hα_ge1 hα_le
    dsimp only at hdr
    rw [hlam] at hdr
    have hpull : ((T_of A hA).leaves.map fun ℓ => ℓ.prob * (q * (ℓ.D.card : ℝ))).sum =
        q * ((T_of A hA).leaves.map fun ℓ => ℓ.prob * (ℓ.D.card : ℝ)).sum := by
      have : ((T_of A hA).leaves.map fun ℓ => ℓ.prob * (q * (ℓ.D.card : ℝ))).sum =
          ((T_of A hA).leaves.map fun ℓ => (ℓ.prob * (ℓ.D.card : ℝ)) * q).sum := by
        congr 1; apply List.map_congr_left; intro ℓ _; ring
      rw [this, list_sum_map_const_mul, mul_comm]
    rw [hpull]
    have hmul := mul_le_mul_of_nonneg_left hdr (mul_nonneg hq.le hlaw)
    simp only [potentialPsi] at hmul ⊢
    linarith
  -- Step 4: Sum all pieces and upgrade q to (3600/3481) * q
  have hLHS_nonneg : 0 ≤ ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
      (q * ((blockedSet V' ℋ A).card : ℝ) +
       coverWeight q (fTopRout V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A) +
       coverWeight q (cCliffTop V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A) +
       if hA : A ∈ indepSets V' ℋ then
         ((T_of A hA).leaves.map fun ℓ => ℓ.prob * (q * (ℓ.D.card : ℝ))).sum
       else 0) := by
    refine Finset.sum_nonneg fun A hA => ?_
    refine mul_nonneg (thinLaw_nonneg hℋ.1 hρt0 hρt1 hγ0 hγ1 A) ?_
    have h1 : 0 ≤ q * ((blockedSet V' ℋ A).card : ℝ) := by positivity
    have h2 : 0 ≤ coverWeight q (fTopRout V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A) :=
      coverWeight_nonneg hq.le _
    have h3 : 0 ≤ coverWeight q (cCliffTop V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A) :=
      coverWeight_nonneg hq.le _
    have h4 : 0 ≤ if hA' : A ∈ indepSets V' ℋ then
        ((T_of A hA').leaves.map fun ℓ => ℓ.prob * (q * (ℓ.D.card : ℝ))).sum else 0 := by
      rw [dite_eq_left hA]
      exact List.sum_nonneg fun x hx => by
        rcases List.mem_map.1 hx with ⟨ℓ, hℓ, rfl⟩
        exact mul_nonneg ((T_of A hA).prob_pos ℓ hℓ).le (by positivity)
    linarith
  have hLHS_split :
      ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
        (q * ((blockedSet V' ℋ A).card : ℝ) +
         coverWeight q (fTopRout V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A) +
         coverWeight q (cCliffTop V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A) +
         if hA : A ∈ indepSets V' ℋ then
           ((T_of A hA).leaves.map fun ℓ => ℓ.prob * (q * (ℓ.D.card : ℝ))).sum
         else 0) =
      q * (∑ A ∈ indepSets V' ℋ,
            thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A * ((blockedSet V' ℋ A).card : ℝ)) +
      (∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
        (coverWeight q (fTopRout V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A) +
         coverWeight q (cCliffTop V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A))) +
      (∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
        if hA : A ∈ indepSets V' ℋ then
          ((T_of A hA).leaves.map fun ℓ => ℓ.prob * (q * (ℓ.D.card : ℝ))).sum
        else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => by ring
  have hq_bound :
      ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
        (q * ((blockedSet V' ℋ A).card : ℝ) +
         coverWeight q (fTopRout V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A) +
         coverWeight q (cCliffTop V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A) +
         if hA : A ∈ indepSets V' ℋ then
           ((T_of A hA).leaves.map fun ℓ => ℓ.prob * (q * (ℓ.D.card : ℝ))).sum
         else 0) ≤
      q * (potentialPsi T_tot ρ₀ γ t V' ℋ -
        ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
          if hA : A ∈ indepSets V' ℋ then
            ((T_of A hA).leaves.map fun ℓ =>
              ℓ.prob * potentialPsi T_tot ρ₀ γ (t + 1) ℓ.V ℓ.ℋ).sum
          else 0) := by
    rw [hLHS_split]
    have hq_thin := mul_le_mul_of_nonneg_left hthin_psi hq.le
    linarith
  nlinarith

/-! ## Section 4: Inner Recursion (`r_rem = 0..T_sub`), Outer Induction, and Main Theorem -/

/-- One-step combinatorial reduction + averaging for the inner `r_rem` recursion. -/
private lemma inner_step_recursion
    {N k_cur k_next T_tot t_end : ℕ} {ρ₀ γ q C_tail : ℝ}
    (hN : 3000 ≤ N) (hk623 : 623 ≤ k_cur) (hk1 : 1 ≤ k_next) (hklt : k_next < k_cur)
    (hk_diff : ((k_cur - k_next : ℕ) : ℝ) < (k_cur : ℝ) / Real.log (N : ℝ) + 1)
    (hk_frac : ((k_cur - k_next : ℕ) : ℝ) < (13 / 100 : ℝ) * (k_cur : ℝ))
    (hk_next_gt : (873 / 1000 : ℝ) * (k_cur : ℝ) < (k_next : ℝ))
    (hT_lt : (T_tot : ℝ) < (k_cur : ℝ)) (hT_ge9 : 9 ≤ T_tot)
    (ht_end_le : t_end ≤ T_tot)
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1)
    (hγ_eq : γ = 1 / (8 * (T_tot : ℝ))) (hq0 : 0 < q) (hq1 : q < 1)
    (hR : ∀ t < T_tot, Real.exp (5 / 4 : ℝ) <
      Real.exp (-7 : ℝ) * γ * (rhoSeq ρ₀ γ t / q) / (1 - γ * rhoSeq ρ₀ γ t))
    (hBase : ∀ (V' : Finset α) (ℋ 𝒢_park : Finset (Finset α)),
      V'.card ≤ N → IsAntichainOn V' ℋ → 𝒢_park ⊆ ℋ →
      (∀ P ∈ 𝒢_park, P.card ≤ k_next) →
      minCoverWeight V' 𝒢_park q ≤
        (3600 / 3481 : ℝ) * q * potentialPsi T_tot ρ₀ γ t_end V' ℋ + C_tail) :
    ∀ r_rem : ℕ, r_rem ≤ t_end →
      ∀ (V' : Finset α) (ℋ 𝒢_park 𝒢_act : Finset (Finset α)),
        V'.card ≤ N → IsAntichainOn V' ℋ →
        𝒢_park ⊆ ℋ → 𝒢_act ⊆ ℋ →
        (∀ P ∈ 𝒢_park, P.card ≤ k_next) →
        (∀ F ∈ 𝒢_act, k_next < F.card ∧ F.card ≤ k_cur) →
        minCoverWeight V' (𝒢_park ∪ 𝒢_act) q ≤
          (3600 / 3481 : ℝ) * q * potentialPsi T_tot ρ₀ γ (t_end - r_rem) V' ℋ +
          C_tail +
          (𝒢_act.card : ℝ) * (Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ))) ^ r_rem * q := by
  intro r_rem
  induction r_rem with
  | zero =>
    intro _ V' ℋ 𝒢_park 𝒢_act hVN hℋ hPsub hAsub hPrank hArank
    simp only [Nat.sub_zero, pow_zero, mul_one]
    have hP_hyp : IsHypergraphOn V' 𝒢_park := isHypergraphOn_subset hPsub hℋ.1
    have hA_hyp : IsHypergraphOn V' 𝒢_act := isHypergraphOn_subset hAsub hℋ.1
    have hU := minCoverWeight_union_le hP_hyp hA_hyp hq0.le
    have hP := hBase V' ℋ 𝒢_park hVN hℋ hPsub hPrank
    have hA : minCoverWeight V' 𝒢_act q ≤ (𝒢_act.card : ℝ) * q := by
      calc minCoverWeight V' 𝒢_act q
          ≤ coverWeight q 𝒢_act := minCoverWeight_le_coverWeight hA_hyp hq0.le (isCover_self hA_hyp)
        _ = ∑ F ∈ 𝒢_act, q ^ F.card := rfl
        _ ≤ ∑ _F ∈ 𝒢_act, q := by
            refine Finset.sum_le_sum fun F hF => ?_
            have hF1 : 1 ≤ F.card := by have := (hArank F hF).1; omega
            calc q ^ F.card ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le hF1
              _ = q := pow_one q
        _ = (𝒢_act.card : ℝ) * q := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  | succ r_rem ih =>
    intro hr_le V' ℋ 𝒢_park 𝒢_act hVN hℋ hPsub hAsub hPrank hArank
    classical
    set t := t_end - (r_rem + 1)
    have ht_succ : t + 1 = t_end - r_rem := by omega
    have ht_lt : t < T_tot := by omega
    have hγ0 : 0 < γ := by rw [hγ_eq]; positivity
    have hγ1 : γ < 1 := by
      have : (9 : ℝ) ≤ (T_tot : ℝ) := by exact_mod_cast hT_ge9
      rw [hγ_eq, div_lt_one (by positivity)]; linarith
    have ⟨hρt0, hρt1⟩ := rhoSeq_pos_lt_one hρ0 hρ1 hγ0 hγ1 t
    have ⟨hρt1_0, hρt1_1⟩ := rhoSeq_pos_lt_one hρ0 hρ1 hγ0 hγ1 (t + 1)
    have hβ0 : (0 : ℝ) < Real.exp (-5 : ℝ) := Real.exp_pos (-5)
    have hβ1 : Real.exp (-5 : ℝ) < Real.exp (-1 : ℝ) := Real.exp_lt_exp.2 (by norm_num)
    have hc0 : (0 : ℝ) < Real.exp (-7 : ℝ) := Real.exp_pos (-7)
    have hcβ : Real.exp (-7 : ℝ) < Real.exp (-5 : ℝ) := Real.exp_lt_exp.2 (by norm_num)
    -- Construct outer tree for each A ∈ indepSets V' ℋ
    let T_of : ∀ A : Finset α, A ∈ indepSets V' ℋ →
        OuterTreeResult (thinRemVerts V' ℋ A) (thinRemHyp ℋ A)
          (rhoSeq ρ₀ γ (t + 1)) (Real.exp (-5)) := fun A hA =>
      Classical.choice (exists_outer_tree (thinRemVerts V' ℋ A) (thinRemHyp ℋ A)
        (thinRemHyp_isAntichainOn hℋ hA) (rhoSeq ρ₀ γ (t + 1)) (Real.exp (-5))
        hρt1_0 hρt1_1 hβ0 hβ1)
    -- Choose one surviving mid-edge per (A, F) (independent of leaf ℓ!)
    let chooseMid : Finset α → Finset α → Option (Finset α) := fun A F =>
      if h : ∃ F_mid ∈ fSurvStar V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A,
          F_mid ⊆ F \ A then
        some (Classical.choose h)
      else none
    -- Survival predicate for a leaf ℓ and mid-edge F_mid
    let survivesLeaf : OuterLeaf α → Finset α → Prop := fun ℓ F_mid =>
      Disjoint F_mid ℓ.D ∧ ∀ F' ∈ ℓ.ℋ, F' ⊆ F_mid \ ℓ.C → k_next < F'.card
    -- Choose one surviving leaf-edge per (A, ℓ, F)
    let chooseLeaf : ∀ (A : Finset α) (hA : A ∈ indepSets V' ℋ) (ℓ : OuterLeaf α)
        (_ : ℓ ∈ (T_of A hA).leaves) (F : Finset α), Option (Finset α) :=
      fun A hA ℓ hℓ F =>
        match hmid : chooseMid A F with
        | none => none
        | some F_mid =>
          if hsurv : survivesLeaf ℓ F_mid then
            if hmem : F_mid ∈ thinRemHyp ℋ A then
              some (Classical.choose ((T_of A hA).edge_descends ℓ hℓ F_mid hmem hsurv.1))
            else none
          else none
    -- Define the step cover and next parked/active families for each (A, ℓ)
    let 𝒞_step : Finset α → OuterLeaf α → Finset (Finset α) := fun A ℓ =>
      ((blockedSet V' ℋ A).image fun u => ({u} : Finset α)) ∪
      fTopRout V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A ∪
      cCliffTop V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A ∪
      (ℓ.D.image fun u => ({u} : Finset α))
    let 𝒢_park' : OuterLeaf α → Finset (Finset α) := fun ℓ =>
      ℓ.ℋ.filter fun P => P.card ≤ k_next
    let 𝒢_act' : ∀ (A : Finset α) (hA : A ∈ indepSets V' ℋ) (ℓ : OuterLeaf α)
        (hℓ : ℓ ∈ (T_of A hA).leaves), Finset (Finset α) := fun A hA ℓ hℓ =>
      𝒢_act.biUnion fun F => (chooseLeaf A hA ℓ hℓ F).toFinset
    -- Verify cover property pointwise for every (A, ℓ)
    have hU_hyp : IsHypergraphOn V' (𝒢_park ∪ 𝒢_act) := by
      intro E hE
      rcases Finset.mem_union.1 hE with h | h
      · exact hℋ.1 E (hPsub h)
      · exact hℋ.1 E (hAsub h)
    have hpointwise : ∀ (A : Finset α) (hA : A ∈ indepSets V' ℋ)
        (ℓ : OuterLeaf α) (hℓ : ℓ ∈ (T_of A hA).leaves),
        minCoverWeight V' (𝒢_park ∪ 𝒢_act) q ≤
          coverWeight q (𝒞_step A ℓ) +
          minCoverWeight ℓ.V (𝒢_park' ℓ ∪ 𝒢_act' A hA ℓ hℓ) q := by
      intro A hA ℓ hℓ
      have hℓinv := (T_of A hA).leaf_inv ℓ hℓ
      have hP'sub : 𝒢_park' ℓ ⊆ ℓ.ℋ := Finset.filter_subset _ _
      have hA'sub : 𝒢_act' A hA ℓ hℓ ⊆ ℓ.ℋ := by
        intro F' hF'
        rcases Finset.mem_biUnion.1 hF' with ⟨F, _, hF'opt⟩
        dsimp only [chooseLeaf] at hF'opt
        split at hF'opt
        · simp at hF'opt
        · split_ifs at hF'opt with hsurv hmem
          · simp only [Option.toFinset_some, Finset.mem_singleton] at hF'opt
            rw [hF'opt]
            exact (Classical.choose_spec ((T_of A hA).edge_descends ℓ hℓ _ hmem hsurv.1)).1
          · simp at hF'opt
          · simp at hF'opt
      have hU'hyp : IsHypergraphOn ℓ.V (𝒢_park' ℓ ∪ 𝒢_act' A hA ℓ hℓ) :=
        isHypergraphOn_subset (Finset.union_subset hP'sub hA'sub) hℓinv.1.1
      rcases exists_minCoverWeight q hU'hyp with ⟨𝒞_opt, _, h𝒞_opt, hEq_opt⟩
      rw [← hEq_opt]
      calc minCoverWeight V' (𝒢_park ∪ 𝒢_act) q
          ≤ coverWeight q (𝒞_step A ℓ ∪ 𝒞_opt) := by
            refine minCoverWeight_le_coverWeight hU_hyp hq0.le fun E hE => ?_
            -- Case 1: E intersects blockedSet V' ℋ A
            by_cases hblk : ¬ Disjoint (E \ A) (blockedSet V' ℋ A)
            · rw [Finset.not_disjoint_iff] at hblk
              rcases hblk with ⟨u, huEA, hublk⟩
              refine ⟨{u}, Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_image_of_mem _ hublk)))),
                Finset.singleton_nonempty u,
                Finset.singleton_subset_iff.2 (Finset.mem_sdiff.1 huEA).1⟩
            · push Not at hblk
              rcases Finset.mem_union.1 hE with hEP | hEA
              · -- Subcase 1a: E ∈ 𝒢_park
                rcases exists_mem_thinRemHyp_subset_sdiff hℋ hA (hPsub hEP) hblk with
                  ⟨P_mid, hPmid, hPmidSub⟩
                by_cases hD : ¬ Disjoint P_mid ℓ.D
                · rw [Finset.not_disjoint_iff] at hD
                  rcases hD with ⟨u, huP, huD⟩
                  refine ⟨{u}, Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_image_of_mem _ huD)),
                    Finset.singleton_nonempty u,
                    Finset.singleton_subset_iff.2 (Finset.sdiff_subset (hPmidSub huP))⟩
                · push Not at hD
                  rcases (T_of A hA).edge_descends ℓ hℓ P_mid hPmid hD with
                    ⟨P', hP'ℓ, hP'sub⟩
                  have hP'card : P'.card ≤ k_next :=
                    (Finset.card_le_card hP'sub).trans
                      ((Finset.card_le_card Finset.sdiff_subset).trans
                        ((Finset.card_le_card hPmidSub).trans
                          ((Finset.card_le_card Finset.sdiff_subset).trans (hPrank E hEP))))
                  have hP'mem : P' ∈ 𝒢_park' ℓ ∪ 𝒢_act' A hA ℓ hℓ :=
                    Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hP'ℓ, hP'card⟩)
                  rcases h𝒞_opt P' hP'mem with ⟨C, hC, hCne, hCP'⟩
                  exact ⟨C, Finset.mem_union_right _ hC, hCne,
                    hCP'.trans (hP'sub.trans (Finset.sdiff_subset.trans
                      (hPmidSub.trans Finset.sdiff_subset)))⟩
              · -- Subcase 1b: E ∈ 𝒢_act
                -- Check if chooseMid A E is some F_mid
                by_cases hmid_ex : ∃ F_mid ∈ fSurvStar V' ℋ 𝒢_act k_next
                    (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A, F_mid ⊆ E \ A
                · set F_mid := Classical.choose hmid_ex
                  have hFmid_spec := Classical.choose_spec hmid_ex
                  have hFmid_surv : F_mid ∈ fSurvStar V' ℋ 𝒢_act k_next
                      (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A := hFmid_spec.1
                  have hFmid_sub : F_mid ⊆ E \ A := hFmid_spec.2
                  have hFmid_hyp : F_mid ∈ thinRemHyp ℋ A :=
                    (Finset.mem_filter.1 (Finset.mem_filter.1
                      (Finset.mem_sdiff.1 (Finset.mem_filter.1 hFmid_surv).1).1).1).1
                  by_cases hD : ¬ Disjoint F_mid ℓ.D
                  · rw [Finset.not_disjoint_iff] at hD
                    rcases hD with ⟨u, huF, huD⟩
                    refine ⟨{u}, Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_image_of_mem _ huD)),
                      Finset.singleton_nonempty u,
                      Finset.singleton_subset_iff.2 (Finset.sdiff_subset (hFmid_sub huF))⟩
                  · push Not at hD
                    by_cases hsmall : ∃ P' ∈ ℓ.ℋ, P' ⊆ F_mid \ ℓ.C ∧ P'.card ≤ k_next
                    · rcases hsmall with ⟨P', hP'ℓ, hP'sub, hP'card⟩
                      have hP'mem : P' ∈ 𝒢_park' ℓ ∪ 𝒢_act' A hA ℓ hℓ :=
                        Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hP'ℓ, hP'card⟩)
                      rcases h𝒞_opt P' hP'mem with ⟨C, hC, hCne, hCP'⟩
                      exact ⟨C, Finset.mem_union_right _ hC, hCne,
                        hCP'.trans (hP'sub.trans (Finset.sdiff_subset.trans
                          (hFmid_sub.trans Finset.sdiff_subset)))⟩
                    · push Not at hsmall
                      have hsurv : survivesLeaf ℓ F_mid := ⟨hD, hsmall⟩
                      have hmid_eq : chooseMid A E = some F_mid := by
                        dsimp only [chooseMid]
                        split_ifs
                        rfl
                      set F' := Classical.choose ((T_of A hA).edge_descends ℓ hℓ F_mid hFmid_hyp hD)
                      have hF'spec := Classical.choose_spec
                        ((T_of A hA).edge_descends ℓ hℓ F_mid hFmid_hyp hD)
                      have hleaf_eq : chooseLeaf A hA ℓ hℓ E = some F' := by
                        dsimp only [chooseLeaf]
                        rw [hmid_eq]
                        dsimp only
                        split_ifs
                        rfl
                      have hF'mem : F' ∈ 𝒢_park' ℓ ∪ 𝒢_act' A hA ℓ hℓ := by
                        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨E, hEA, ?_⟩)
                        rw [hleaf_eq]; simp
                      rcases h𝒞_opt F' hF'mem with ⟨C, hC, hCne, hCF'⟩
                      exact ⟨C, Finset.mem_union_right _ hC, hCne,
                        hCF'.trans (hF'spec.2.trans (Finset.sdiff_subset.trans
                          (hFmid_sub.trans Finset.sdiff_subset)))⟩
                · -- No F_mid ∈ fSurvStar inside E \ A: find G ∈ gRemStar and F_mid ∈ kAStar
                  have hEA_mem : E \ A ∈ (𝒢_act.image (· \ A)).filter
                      (fun G => Disjoint G (blockedSet V' ℋ A)) :=
                    Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hEA, hblk⟩
                  rcases exists_mem_minFamily_subset hEA_mem with ⟨G, hG, hGEA⟩
                  have hGmem := minFamily_subset _ hG
                  rcases Finset.mem_image.1 (Finset.mem_filter.1 hGmem).1 with ⟨E₀, hE₀, hE₀Eq⟩
                  have hGdisj : Disjoint (E₀ \ A) (blockedSet V' ℋ A) := by
                    rw [hE₀Eq]; exact (Finset.mem_filter.1 hGmem).2
                  rcases exists_mem_thinRemHyp_subset_sdiff hℋ hA (hAsub hE₀) hGdisj with
                    ⟨F_mid, hFmid_hyp, hFmid_G⟩
                  rw [hE₀Eq] at hFmid_G
                  have hFmid_kA : F_mid ∈ kAStar V' ℋ 𝒢_act A :=
                    Finset.mem_filter.2 ⟨hFmid_hyp, G, hG, hFmid_G⟩
                  have hFmid_sub : F_mid ⊆ E \ A := hFmid_G.trans hGEA
                  by_cases hle_next : F_mid.card ≤ k_next
                  · by_cases hD : ¬ Disjoint F_mid ℓ.D
                    · rw [Finset.not_disjoint_iff] at hD
                      rcases hD with ⟨u, huF, huD⟩
                      refine ⟨{u}, Finset.mem_union_left _ (Finset.mem_union_right _
                        (Finset.mem_image_of_mem _ huD)),
                        Finset.singleton_nonempty u,
                        Finset.singleton_subset_iff.2 (Finset.sdiff_subset (hFmid_sub huF))⟩
                    · push Not at hD
                      rcases (T_of A hA).edge_descends ℓ hℓ F_mid hFmid_hyp hD with
                        ⟨P', hP'ℓ, hP'sub⟩
                      have hP'card : P'.card ≤ k_next :=
                        (Finset.card_le_card hP'sub).trans
                          ((Finset.card_le_card Finset.sdiff_subset).trans hle_next)
                      have hP'mem : P' ∈ 𝒢_park' ℓ ∪ 𝒢_act' A hA ℓ hℓ :=
                        Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hP'ℓ, hP'card⟩)
                      rcases h𝒞_opt P' hP'mem with ⟨C, hC, hCne, hCP'⟩
                      exact ⟨C, Finset.mem_union_right _ hC, hCne,
                        hCP'.trans (hP'sub.trans (Finset.sdiff_subset.trans
                          (hFmid_sub.trans Finset.sdiff_subset)))⟩
                  · have hFmid_top : F_mid ∈ fTop V' ℋ 𝒢_act k_next A :=
                      Finset.mem_filter.2 ⟨hFmid_kA, by omega⟩
                    by_cases hrout : F_mid ∈ fTopRout V' ℋ 𝒢_act k_next
                        (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A
                    · have hFmid_ne : F_mid.Nonempty :=
                        Finset.card_pos.1 (by omega)
                      exact ⟨F_mid, Finset.mem_union_left _ (Finset.mem_union_left _
                        (Finset.mem_union_left _ (Finset.mem_union_right _ hrout))),
                        hFmid_ne, hFmid_sub.trans Finset.sdiff_subset⟩
                    · -- Must contain some I ∈ cCliffTop (otherwise F_mid ∈ fSurvStar)
                      have hnot_surv : F_mid ∉ fSurvStar V' ℋ 𝒢_act k_next
                          (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A :=
                        fun h => hmid_ex ⟨F_mid, h, hFmid_sub⟩
                      simp only [fSurvStar, Finset.mem_filter, Finset.mem_sdiff,
                        not_and, not_forall, Classical.not_not] at hnot_surv
                      rcases hnot_surv ⟨hFmid_top, hrout⟩ with ⟨I, hIcliff, hIF⟩
                      have hIne : I.Nonempty := by
                        have hIgt := (Finset.mem_filter.1 hIcliff).2.1
                        exact Finset.card_pos.1 (by omega)
                      exact ⟨I, Finset.mem_union_left _ (Finset.mem_union_left _
                        (Finset.mem_union_right _ hIcliff)),
                        hIne, hIF.trans (hFmid_sub.trans Finset.sdiff_subset)⟩
        _ ≤ coverWeight q (𝒞_step A ℓ) + coverWeight q 𝒞_opt :=
            coverWeight_union_le hq0.le _ _
    -- Apply IH to each (A, ℓ)
    have hIH_leaf : ∀ (A : Finset α) (hA : A ∈ indepSets V' ℋ)
        (ℓ : OuterLeaf α) (hℓ : ℓ ∈ (T_of A hA).leaves),
        minCoverWeight ℓ.V (𝒢_park' ℓ ∪ 𝒢_act' A hA ℓ hℓ) q ≤
          (3600 / 3481 : ℝ) * q * potentialPsi T_tot ρ₀ γ (t + 1) ℓ.V ℓ.ℋ +
          C_tail +
          ((𝒢_act' A hA ℓ hℓ).card : ℝ) *
            (Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ))) ^ r_rem * q := by
      intro A hA ℓ hℓ
      have hℓinv := (T_of A hA).leaf_inv ℓ hℓ
      have hℓVN : ℓ.V.card ≤ N :=
        (Finset.card_le_card (hℓinv.2.1.trans (thinRemVerts_subset V' ℋ A))).trans hVN
      have hA'sub : 𝒢_act' A hA ℓ hℓ ⊆ ℓ.ℋ := by
        intro F' hF'
        rcases Finset.mem_biUnion.1 hF' with ⟨F, _, hF'opt⟩
        dsimp only [chooseLeaf] at hF'opt
        split at hF'opt
        · simp at hF'opt
        · split_ifs at hF'opt with hsurv hmem
          · simp only [Option.toFinset_some, Finset.mem_singleton] at hF'opt
            rw [hF'opt]
            exact (Classical.choose_spec ((T_of A hA).edge_descends ℓ hℓ _ hmem hsurv.1)).1
          · simp at hF'opt
          · simp at hF'opt
      have hA'rank : ∀ F' ∈ 𝒢_act' A hA ℓ hℓ, k_next < F'.card ∧ F'.card ≤ k_cur := by
        intro F' hF'
        rcases Finset.mem_biUnion.1 hF' with ⟨F, hF, hF'opt⟩
        dsimp only [chooseLeaf] at hF'opt
        split at hF'opt
        · simp at hF'opt
        · rename_i F_mid hmid_eq
          split_ifs at hF'opt with hsurv hmem
          · simp only [Option.toFinset_some, Finset.mem_singleton] at hF'opt
            rw [hF'opt]
            have hspec := Classical.choose_spec ((T_of A hA).edge_descends ℓ hℓ F_mid hmem hsurv.1)
            have hFmid_sub : F_mid ⊆ F \ A := by
              dsimp only [chooseMid] at hmid_eq
              split_ifs at hmid_eq with hex
              injection hmid_eq with heq
              rw [← heq]
              exact (Classical.choose_spec hex).2
            refine ⟨hsurv.2 _ hspec.1 hspec.2, ?_⟩
            exact (Finset.card_le_card hspec.2).trans
              ((Finset.card_le_card Finset.sdiff_subset).trans
                ((Finset.card_le_card hFmid_sub).trans
                  ((Finset.card_le_card Finset.sdiff_subset).trans (hArank F hF).2)))
          · simp at hF'opt
          · simp at hF'opt
      rw [ht_succ]
      exact ih (by omega) ℓ.V ℓ.ℋ (𝒢_park' ℓ) (𝒢_act' A hA ℓ hℓ) hℓVN hℓinv.1
        (Finset.filter_subset _ _) hA'sub (fun P hP => (Finset.mem_filter.1 hP).2) hA'rank
    -- Bound coverWeight q (𝒞_step A ℓ)
    have h𝒞_step_le : ∀ A ℓ,
        coverWeight q (𝒞_step A ℓ) ≤
          q * ((blockedSet V' ℋ A).card : ℝ) +
          coverWeight q (fTopRout V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A) +
          coverWeight q (cCliffTop V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A) +
          q * (ℓ.D.card : ℝ) := by
      intro A ℓ
      dsimp only [𝒞_step]
      have h1 := coverWeight_union_le hq0.le
        (((blockedSet V' ℋ A).image fun u => ({u} : Finset α)) ∪
         fTopRout V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A ∪
         cCliffTop V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A)
        (ℓ.D.image fun u => ({u} : Finset α))
      have h2 := coverWeight_union_le hq0.le
        (((blockedSet V' ℋ A).image fun u => ({u} : Finset α)) ∪
         fTopRout V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A)
        (cCliffTop V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A)
      have h3 := coverWeight_union_le hq0.le
        ((blockedSet V' ℋ A).image fun u => ({u} : Finset α))
        (fTopRout V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A)
      rw [coverWeight_image_singleton] at h1
      rw [coverWeight_image_singleton] at h3
      linarith
    -- Bound expected active count over (A, ℓ)
    have hact_avg :
        ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
          (if hA : A ∈ indepSets V' ℋ then
            ((T_of A hA).leaves.map fun ℓ =>
              if hℓ : ℓ ∈ (T_of A hA).leaves then
                ℓ.prob * ((𝒢_act' A hA ℓ hℓ).card : ℝ)
              else 0).sum
          else 0) ≤
        (𝒢_act.card : ℝ) * Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ)) := by
      have hperA : ∀ (A : Finset α) (hA : A ∈ indepSets V' ℋ),
          ((T_of A hA).leaves.map fun ℓ =>
            if hℓ : ℓ ∈ (T_of A hA).leaves then
              ℓ.prob * ((𝒢_act' A hA ℓ hℓ).card : ℝ)
            else 0).sum ≤
          (𝒢_act.card : ℝ) * Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ)) := by
        intro A hA
        -- Bound card (𝒢_act' A hA ℓ hℓ) by sum over F ∈ 𝒢_act of indicator
        have hcard_le : ∀ ℓ ∈ (T_of A hA).leaves,
            (if hℓ : ℓ ∈ (T_of A hA).leaves then
              ℓ.prob * ((𝒢_act' A hA ℓ hℓ).card : ℝ)
            else 0) ≤
            ∑ F ∈ 𝒢_act, ℓ.prob *
              (match chooseMid A F with
               | none => (0 : ℝ)
               | some F_mid => if decide (survivesLeaf ℓ F_mid) then 1 else 0) := by
          intro ℓ hℓ
          rw [dite_eq_left hℓ, ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ ((T_of A hA).prob_pos ℓ hℓ).le
          have hbu : ((𝒢_act' A hA ℓ hℓ).card : ℝ) ≤
              ∑ F ∈ 𝒢_act, ((chooseLeaf A hA ℓ hℓ F).toFinset.card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
          refine hbu.trans (Finset.sum_le_sum fun F _ => ?_)
          cases hmid : chooseMid A F with
          | none =>
            dsimp only [chooseLeaf]
            rw [hmid]
            simp
          | some F_mid =>
            dsimp only [chooseLeaf]
            rw [hmid]
            dsimp only
            by_cases hsurv : survivesLeaf ℓ F_mid
            · simp only [hsurv, ↓reduceDIte, decide_true, ↓reduceIte]
              split_ifs <;> simp [Option.toFinset_none, Option.toFinset_some]
            · simp [hsurv, Option.toFinset_none]
        have hsum_le : ((T_of A hA).leaves.map fun ℓ =>
            if hℓ : ℓ ∈ (T_of A hA).leaves then
              ℓ.prob * ((𝒢_act' A hA ℓ hℓ).card : ℝ)
            else 0).sum ≤
            ∑ F ∈ 𝒢_act, ((T_of A hA).leaves.map fun ℓ =>
              ℓ.prob * (match chooseMid A F with
                | none => (0 : ℝ)
                | some F_mid => if decide (survivesLeaf ℓ F_mid) then 1 else 0)).sum := by
          have h1 := list_sum_map_le (T_of A hA).leaves _ _ hcard_le
          have hswap : ∀ (L : List (OuterLeaf α)) (f : OuterLeaf α → Finset α → ℝ),
              (L.map fun ℓ => ∑ F ∈ 𝒢_act, f ℓ F).sum =
              ∑ F ∈ 𝒢_act, (L.map fun ℓ => f ℓ F).sum := by
            intro L f
            induction L with
            | nil => simp
            | cons x xs ihL =>
              simp only [List.map_cons, List.sum_cons, ihL, ← Finset.sum_add_distrib]
          rw [hswap] at h1
          exact h1
        refine hsum_le.trans ?_
        calc ∑ F ∈ 𝒢_act, ((T_of A hA).leaves.map fun ℓ =>
              ℓ.prob * (match chooseMid A F with
                | none => (0 : ℝ)
                | some F_mid => if decide (survivesLeaf ℓ F_mid) then 1 else 0)).sum
            ≤ ∑ _F ∈ 𝒢_act, Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ)) := by
              refine Finset.sum_le_sum fun F hF => ?_
              cases hmid : chooseMid A F with
              | none =>
                simp only [mul_zero, List.map_const', List.sum_replicate, smul_zero]
                exact (Real.exp_pos _).le
              | some F_mid =>
                have hFmid_spec : F_mid ∈ fSurvStar V' ℋ 𝒢_act k_next
                    (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A ∧ F_mid ⊆ F \ A := by
                  dsimp only [chooseMid] at hmid
                  split_ifs at hmid with hex
                  injection hmid with heq
                  rw [← heq]
                  exact Classical.choose_spec hex
                have hFmid_card : F_mid.card ≤ k_cur :=
                  (Finset.card_le_card hFmid_spec.2).trans
                    ((Finset.card_le_card Finset.sdiff_subset).trans (hArank F hF).2)
                have hEq : ((T_of A hA).leaves.map fun ℓ =>
                    ℓ.prob * (if decide (survivesLeaf ℓ F_mid) then (1 : ℝ) else 0)).sum =
                    (((T_of A hA).leaves.filter fun ℓ => decide (survivesLeaf ℓ F_mid)).map
                      OuterLeaf.prob).sum := by
                  rw [list_sum_map_filter_ite]
                  congr 1; apply List.map_congr_left; intro ℓ _
                  split_ifs <;> ring
                rw [hEq]
                have hdec := outerTree_perEdge_survival_decay hℋ hA hρt0 hρt1 hγ0 hγ1
                  hc0 hcβ hβ1 hk1 hklt hFmid_spec.1 hFmid_card (T_of A hA)
                have hcb : Real.exp (-7 : ℝ) / Real.exp (-5 : ℝ) = Real.exp (-2 : ℝ) := by
                  rw [← Real.exp_sub]; norm_num
                rw [hcb] at hdec
                exact le_trans hdec.le (active_step_decay_bound hklt.le hk_frac)
          _ = (𝒢_act.card : ℝ) * Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      calc ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
            (if hA : A ∈ indepSets V' ℋ then
              ((T_of A hA).leaves.map fun ℓ =>
                if hℓ : ℓ ∈ (T_of A hA).leaves then
                  ℓ.prob * ((𝒢_act' A hA ℓ hℓ).card : ℝ)
                else 0).sum
            else 0)
          ≤ ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
              ((𝒢_act.card : ℝ) * Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ))) := by
            refine Finset.sum_le_sum fun A hA => ?_
            rw [dite_eq_left hA]
            exact mul_le_mul_of_nonneg_left (hperA A hA)
              (thinLaw_nonneg hℋ.1 hρt0 hρt1 hγ0 hγ1 A)
        _ = (∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A) *
              ((𝒢_act.card : ℝ) * Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ))) := by
            rw [← Finset.sum_mul]
        _ = (𝒢_act.card : ℝ) * Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ)) := by
            rw [sum_thinLaw hℋ.1 hρt0 hρt1 hγ0 hγ1, one_mul]
    -- Average the pointwise inequality over (A, ℓ)
    have havg_main :
        minCoverWeight V' (𝒢_park ∪ 𝒢_act) q ≤
        (∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
          (q * ((blockedSet V' ℋ A).card : ℝ) +
           coverWeight q (fTopRout V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A) +
           coverWeight q (cCliffTop V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A) +
           if hA : A ∈ indepSets V' ℋ then
             ((T_of A hA).leaves.map fun ℓ => ℓ.prob * (q * (ℓ.D.card : ℝ))).sum
           else 0)) +
        (3600 / 3481 : ℝ) * q *
          (∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
            if hA : A ∈ indepSets V' ℋ then
              ((T_of A hA).leaves.map fun ℓ =>
                ℓ.prob * potentialPsi T_tot ρ₀ γ (t + 1) ℓ.V ℓ.ℋ).sum
            else 0) +
        C_tail +
        (∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
          if hA : A ∈ indepSets V' ℋ then
            ((T_of A hA).leaves.map fun ℓ =>
              if hℓ : ℓ ∈ (T_of A hA).leaves then
                ℓ.prob * ((𝒢_act' A hA ℓ hℓ).card : ℝ)
              else 0).sum
          else 0) * ((Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ))) ^ r_rem * q) := by
      have h1 : minCoverWeight V' (𝒢_park ∪ 𝒢_act) q =
          ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
            if hA : A ∈ indepSets V' ℋ then
              ((T_of A hA).leaves.map fun ℓ =>
                ℓ.prob * minCoverWeight V' (𝒢_park ∪ 𝒢_act) q).sum
            else 0 := by
        have hinner : ∀ (A : Finset α) (hA : A ∈ indepSets V' ℋ),
            ((T_of A hA).leaves.map fun ℓ =>
              ℓ.prob * minCoverWeight V' (𝒢_park ∪ 𝒢_act) q).sum =
            minCoverWeight V' (𝒢_park ∪ 𝒢_act) q := by
          intro A hA
          rw [list_sum_map_const_mul, (T_of A hA).sum_prob, one_mul]
        calc minCoverWeight V' (𝒢_park ∪ 𝒢_act) q
            = (∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A) *
                minCoverWeight V' (𝒢_park ∪ 𝒢_act) q := by
              rw [sum_thinLaw hℋ.1 hρt0 hρt1 hγ0 hγ1, one_mul]
          _ = ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
                minCoverWeight V' (𝒢_park ∪ 𝒢_act) q := Finset.sum_mul _ _ _
          _ = _ := Finset.sum_congr rfl fun A hA => by rw [dite_eq_left hA, hinner A hA]
      rw [h1]
      have hC_const : C_tail =
          ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A * C_tail := by
        rw [← Finset.sum_mul, sum_thinLaw hℋ.1 hρt0 hρt1 hγ0 hγ1, one_mul]
      conv_rhs => rw [hC_const]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun A hA => ?_
      simp only [dite_eq_left hA]
      have hlaw : 0 ≤ thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A :=
        thinLaw_nonneg hℋ.1 hρt0 hρt1 hγ0 hγ1 A
      set L := (T_of A hA).leaves
      have hL1 : (L.map OuterLeaf.prob).sum = 1 := (T_of A hA).sum_prob
      have hstepA :
          (L.map fun ℓ => ℓ.prob * minCoverWeight V' (𝒢_park ∪ 𝒢_act) q).sum ≤
          (q * ((blockedSet V' ℋ A).card : ℝ) +
           coverWeight q (fTopRout V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A) +
           coverWeight q (cCliffTop V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A) +
           (L.map fun ℓ => ℓ.prob * (q * (ℓ.D.card : ℝ))).sum) +
          (3600 / 3481 : ℝ) * q *
            (L.map fun ℓ => ℓ.prob * potentialPsi T_tot ρ₀ γ (t + 1) ℓ.V ℓ.ℋ).sum +
          C_tail +
          (L.map fun ℓ =>
            if hℓ : ℓ ∈ L then ℓ.prob * ((𝒢_act' A hA ℓ hℓ).card : ℝ) else 0).sum *
            ((Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ))) ^ r_rem * q) := by
        set cA := q * ((blockedSet V' ℋ A).card : ℝ) +
          coverWeight q (fTopRout V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A) +
          coverWeight q (cCliffTop V' ℋ 𝒢_act k_next (rhoSeq ρ₀ γ t) γ (Real.exp (-7)) A)
        have hle_pt : ∀ ℓ ∈ L,
            ℓ.prob * minCoverWeight V' (𝒢_park ∪ 𝒢_act) q ≤
            (ℓ.prob * cA + ℓ.prob * (q * (ℓ.D.card : ℝ))) +
            ((ℓ.prob * potentialPsi T_tot ρ₀ γ (t + 1) ℓ.V ℓ.ℋ) * ((3600 / 3481 : ℝ) * q) +
              (ℓ.prob * C_tail +
                (if hℓ : ℓ ∈ L then ℓ.prob * ((𝒢_act' A hA ℓ hℓ).card : ℝ) else 0) *
                  ((Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ))) ^ r_rem * q))) := by
          intro ℓ hℓ
          have hpt := hpointwise A hA ℓ hℓ
          have hih := hIH_leaf A hA ℓ hℓ
          have hcs := h𝒞_step_le A ℓ
          have hp0 := ((T_of A hA).prob_pos ℓ hℓ).le
          rw [dite_eq_left hℓ]
          have hcomb : minCoverWeight V' (𝒢_park ∪ 𝒢_act) q ≤
              cA + q * (ℓ.D.card : ℝ) +
              (3600 / 3481 : ℝ) * q * potentialPsi T_tot ρ₀ γ (t + 1) ℓ.V ℓ.ℋ +
              C_tail +
              ((𝒢_act' A hA ℓ hℓ).card : ℝ) *
                (Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ))) ^ r_rem * q := by linarith
          nlinarith
        have hsum_pt := list_sum_map_le L _ _ hle_pt
        simp only [list_sum_map_add, list_sum_map_const_mul, hL1, one_mul] at hsum_pt
        rw [list_sum_map_const_mul, hL1, one_mul]
        rw [mul_comm _ ((3600 / 3481 : ℝ) * q)] at hsum_pt
        linarith
      nlinarith
    -- Combine with one_step_potential_drift and hact_avg
    have hdrift := one_step_potential_drift hN hVN hℋ hAsub
      (fun F hF => (hArank F hF).2) hk623 hk1 hklt hk_diff hk_next_gt
      hT_lt hT_ge9 ht_lt hρ0 hρ1 hγ_eq hq0 (hR t ht_lt) T_of
    have hact_mul :
        (∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
          if hA : A ∈ indepSets V' ℋ then
            ((T_of A hA).leaves.map fun ℓ =>
              if hℓ : ℓ ∈ (T_of A hA).leaves then
                ℓ.prob * ((𝒢_act' A hA ℓ hℓ).card : ℝ)
              else 0).sum
          else 0) * ((Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ))) ^ r_rem * q) ≤
        (𝒢_act.card : ℝ) * (Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ))) ^ (r_rem + 1) * q := by
      have h1 := mul_le_mul_of_nonneg_right hact_avg (by positivity :
        0 ≤ (Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ))) ^ r_rem * q)
      calc _ ≤ (𝒢_act.card : ℝ) * Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ)) *
              ((Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ))) ^ r_rem * q) := h1
        _ = (𝒢_act.card : ℝ) * (Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ))) ^ (r_rem + 1) * q := by
            rw [pow_succ']; ring
    linarith

/-- Outer backward induction on $d_{\mathrm{rem}} = s - i$ from $0$ to $s$ (Proposition 4.1). -/
private lemma outer_backward_induction
    {N r s T_sub T_tot : ℕ} {ρ₀ γ q : ℝ}
    (hN : 3000 ≤ N) (hs1 : 1 ≤ s)
    (hT_sub_eq : T_sub = Nat.ceil (Real.log (N : ℝ)))
    (hT_tot_eq : T_tot = s * T_sub) (hT_tot_ge9 : 9 ≤ T_tot)
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1)
    (hγ_eq : γ = 1 / (8 * (T_tot : ℝ))) (hq : 0 < q) (hq1 : q < 1)
    (hks_le : (rankSeq N r s : ℝ) ≤ (7 / 28800 : ℝ) * (ρ₀ / q))
    (hki_ge623 : ∀ i < s, 623 ≤ rankSeq N r i)
    (hki_next_ge545 : ∀ i < s, 545 ≤ rankSeq N r (i + 1))
    (hT_lt_k : ∀ i < s, (T_tot : ℝ) < (rankSeq N r i : ℝ))
    (hrho_ge : ∀ t ≤ T_tot, (7 / 8 : ℝ) * ρ₀ ≤ rhoSeq ρ₀ γ t)
    (hR_all : ∀ t < T_tot, Real.exp (5 / 4 : ℝ) <
      Real.exp (-7 : ℝ) * γ * (rhoSeq ρ₀ γ t / q) / (1 - γ * rhoSeq ρ₀ γ t)) :
    ∀ d_rem : ℕ, d_rem ≤ s →
      ∀ (V' : Finset α) (ℋ 𝒢 : Finset (Finset α)),
        V'.card ≤ N → IsAntichainOn V' ℋ → 𝒢 ⊆ ℋ →
        (∀ E ∈ 𝒢, E.card ≤ rankSeq N r (s - d_rem)) →
        minCoverWeight V' 𝒢 q ≤
          (3600 / 3481 : ℝ) * q * potentialPsi T_tot ρ₀ γ ((s - d_rem) * T_sub) V' ℋ +
          (∑ a ∈ Finset.Ico (s - d_rem) s, Real.exp (-(rankSeq N r a : ℝ))) * q := by
  have hlogN_gt8 : (8 : ℝ) < Real.log (N : ℝ) := log_ge_eight hN
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hγ0 : 0 < γ := by
    have : (9 : ℝ) ≤ (T_tot : ℝ) := by exact_mod_cast hT_tot_ge9
    rw [hγ_eq]; positivity
  have hγ1 : γ < 1 := by
    have : (9 : ℝ) ≤ (T_tot : ℝ) := by exact_mod_cast hT_tot_ge9
    rw [hγ_eq, div_lt_one (by positivity)]; linarith
  intro d_rem
  induction d_rem with
  | zero =>
    intro _ V' ℋ 𝒢 hVN hℋ h𝒢sub h𝒢rank
    simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, zero_mul, add_zero]
    rw [← hT_tot_eq]
    have ⟨hρT0, hρT1⟩ := rhoSeq_pos_lt_one hρ0 hρ1 hγ0 hγ1 T_tot
    have hαT : alphaWeight T_tot T_tot = 1 := by unfold alphaWeight; simp
    have hD0 : 0 ≤ hcSlack V' ℋ (rhoSeq ρ₀ γ T_tot) := hcSlack_nonneg hℋ.1 hρT0 hρT1
    by_cases h𝒢empty : 𝒢 = ∅
    · rw [h𝒢empty, minCoverWeight_empty V' hq.le]
      have hB0 : 0 ≤ expectedBlocked V' ℋ (rhoSeq ρ₀ γ T_tot) :=
        expectedBlocked_nonneg hℋ.1 hρT0 hρT1
      have hΨ0 : 0 ≤ potentialPsi T_tot ρ₀ γ T_tot V' ℋ := by
        unfold potentialPsi; rw [hαT]; linarith
      positivity
    · have hks1 : 1 ≤ rankSeq N r s := by
        have := hki_next_ge545 (s - 1) (by omega)
        rw [Nat.sub_add_cancel hs1] at this
        omega
      have hgap : 3600 * (rankSeq N r s : ℝ) * q ≤ rhoSeq ρ₀ γ T_tot := by
        have h1 : 3600 * (rankSeq N r s : ℝ) * q ≤ (7 / 8 : ℝ) * ρ₀ := by
          have hLq : (ρ₀ / q) * q = ρ₀ := div_mul_cancel₀ ρ₀ hq.ne'
          have hEq : 3600 * ((7 / 28800 : ℝ) * (ρ₀ / q)) * q = (7 / 8 : ℝ) * ρ₀ := by
            calc 3600 * ((7 / 28800 : ℝ) * (ρ₀ / q)) * q
                = (7 / 8 : ℝ) * ((ρ₀ / q) * q) := by ring
              _ = (7 / 8 : ℝ) * ρ₀ := by rw [hLq]
          have hmul : 3600 * (rankSeq N r s : ℝ) * q ≤
              3600 * ((7 / 28800 : ℝ) * (ρ₀ / q)) * q := by
            have : 0 ≤ (3600 : ℝ) * q := by positivity
            nlinarith
          linarith
        exact le_trans h1 (hrho_ge T_tot le_rfl)
      have hspec := smallEdge_spec1 (isHypergraphOn_subset h𝒢sub hℋ.1) hks1 h𝒢rank
        hq hρT0 hρT1 hgap
      have hmono := negLogIndep_mono_hypergraph hℋ.1 h𝒢sub hρT0 hρT1
      have hkl := negLogIndep_le_neg_log_one_sub_mul_expectedBlocked hℋ.1 hρT0 hρT1
      have hlog_pos : 0 < - Real.log (1 - rhoSeq ρ₀ γ T_tot) := by
        have : Real.log (1 - rhoSeq ρ₀ γ T_tot) < 0 :=
          Real.log_neg (by linarith) (by linarith)
        linarith
      have hdiv : negLogIndep V' 𝒢 (rhoSeq ρ₀ γ T_tot) / (- Real.log (1 - rhoSeq ρ₀ γ T_tot)) ≤
          expectedBlocked V' ℋ (rhoSeq ρ₀ γ T_tot) := by
        rw [div_le_iff₀ hlog_pos]
        linarith
      have hB_le_Ψ : expectedBlocked V' ℋ (rhoSeq ρ₀ γ T_tot) ≤
          potentialPsi T_tot ρ₀ γ T_tot V' ℋ := by
        unfold potentialPsi; rw [hαT]; linarith
      have hMpos : 0 ≤ (3600 / 3481 : ℝ) * q := by positivity
      exact le_trans hspec (mul_le_mul_of_nonneg_left (le_trans hdiv hB_le_Ψ) hMpos)
  | succ d_rem ih =>
    intro hd_le V' ℋ 𝒢 hVN hℋ h𝒢sub h𝒢rank
    set i := s - (d_rem + 1)
    have hi_lt : i < s := by omega
    have hi_succ : i + 1 = s - d_rem := by omega
    set k_cur := rankSeq N r i
    set k_next := rankSeq N r (i + 1)
    have hk623 : 623 ≤ k_cur := hki_ge623 i hi_lt
    have hk545 : 545 ≤ k_next := hki_next_ge545 i hi_lt
    have hk1 : 1 ≤ k_next := by omega
    have hklt : k_next < k_cur := rankSeq_step_lt hN (by omega)
    have hk_diff : ((k_cur - k_next : ℕ) : ℝ) < (k_cur : ℝ) / Real.log (N : ℝ) + 1 := by
      have hfl : (1 - 1 / Real.log (N : ℝ)) * (k_cur : ℝ) - 1 < (k_next : ℝ) := by
        simpa [k_next, k_cur, rankSeq] using
          Nat.sub_one_lt_floor ((1 - 1 / Real.log (N : ℝ)) * (k_cur : ℝ))
      have hcast : ((k_cur - k_next : ℕ) : ℝ) = (k_cur : ℝ) - (k_next : ℝ) :=
        Nat.cast_sub hklt.le
      rw [hcast]
      have : (1 - 1 / Real.log (N : ℝ)) * (k_cur : ℝ) =
          (k_cur : ℝ) - (k_cur : ℝ) / Real.log (N : ℝ) := by ring
      linarith
    have hk_div8 : (k_cur : ℝ) / Real.log (N : ℝ) < (k_cur : ℝ) / 8 := by
      have hkR : (623 : ℝ) ≤ (k_cur : ℝ) := by exact_mod_cast hk623
      rw [div_lt_div_iff₀ hlogN_pos (by norm_num)]
      nlinarith
    have hk_frac : ((k_cur - k_next : ℕ) : ℝ) < (13 / 100 : ℝ) * (k_cur : ℝ) := by
      have hkR : (623 : ℝ) ≤ (k_cur : ℝ) := by exact_mod_cast hk623
      linarith
    have hk_next_gt : (873 / 1000 : ℝ) * (k_cur : ℝ) < (k_next : ℝ) := by
      have hkR : (623 : ℝ) ≤ (k_cur : ℝ) := by exact_mod_cast hk623
      have hcast : ((k_cur - k_next : ℕ) : ℝ) = (k_cur : ℝ) - (k_next : ℝ) :=
        Nat.cast_sub hklt.le
      linarith
    set 𝒢_park := 𝒢.filter fun E => E.card ≤ k_next
    set 𝒢_act := 𝒢.filter fun E => k_next < E.card
    have h𝒢_eq : 𝒢 = 𝒢_park ∪ 𝒢_act := by
      ext E
      simp only [𝒢_park, 𝒢_act, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hE
        by_cases hle : E.card ≤ k_next
        · exact Or.inl ⟨hE, hle⟩
        · exact Or.inr ⟨hE, by omega⟩
      · rintro (⟨hE, _⟩ | ⟨hE, _⟩) <;> exact hE
    have ht_end_le : (i + 1) * T_sub ≤ T_tot := by
      rw [hT_tot_eq]; exact Nat.mul_le_mul_right T_sub (by omega)
    have ht_sub_le : T_sub ≤ (i + 1) * T_sub := Nat.le_mul_of_pos_left T_sub (by omega)
    have ht_eq : (i + 1) * T_sub - T_sub = i * T_sub := by
      rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
    have hrec := inner_step_recursion hN hk623 hk1 hklt hk_diff hk_frac hk_next_gt
      (hT_lt_k i hi_lt) hT_tot_ge9 ht_end_le hρ0 hρ1 hγ_eq hq hq1 hR_all
      (fun V'' ℋ'' 𝒢'' hV'' hℋ'' h𝒢'' hrank'' => by
        simpa only [← hi_succ] using ih (by omega) V'' ℋ'' 𝒢'' hV'' hℋ'' h𝒢''
          (by simpa only [k_next, hi_succ] using hrank''))
      T_sub ht_sub_le V' ℋ 𝒢_park 𝒢_act hVN hℋ
      ((Finset.filter_subset _ _).trans h𝒢sub)
      ((Finset.filter_subset _ _).trans h𝒢sub)
      (fun P hP => (Finset.mem_filter.1 hP).2)
      (fun F hF => ⟨(Finset.mem_filter.1 hF).2, h𝒢rank F (Finset.mem_filter.1 hF).1⟩)
    rw [← h𝒢_eq, ht_eq] at hrec
    have hact_card : (𝒢_act.card : ℝ) ≤ (N : ℝ) ^ k_cur := by
      have hsub_pow : 𝒢_act ⊆ V'.powerset.filter fun E => 1 ≤ E.card ∧ E.card ≤ k_cur := by
        intro E hE
        have hE𝒢 : E ∈ 𝒢 := (Finset.mem_filter.1 hE).1
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hℋ.1 E (h𝒢sub hE𝒢)).2, ?_,
          h𝒢rank E hE𝒢⟩
        exact Finset.card_pos.2 (hℋ.1 E (h𝒢sub hE𝒢)).1
      have hle : (𝒢_act.card : ℝ) ≤
          ((V'.powerset.filter fun E => 1 ≤ E.card ∧ E.card ≤ k_cur).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_pow
      exact le_trans hle (card_powerset_Icc_le_pow (by omega) hVN (by omega))
    have hexp_decay : (N : ℝ) ^ k_cur *
        (Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ))) ^ T_sub ≤
        Real.exp (-(k_cur : ℝ)) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hTsub_ge : Real.log (N : ℝ) ≤ (T_sub : ℝ) := by rw [hT_sub_eq]; exact Nat.le_ceil _
      rw [← Real.exp_log hNpos, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have hk0 : (0 : ℝ) ≤ (k_cur : ℝ) := Nat.cast_nonneg _
      have h1 : (Real.log (N : ℝ) + 1) ≤ (135 / 100 : ℝ) * (T_sub : ℝ) := by linarith
      nlinarith
    have hres : (𝒢_act.card : ℝ) *
        (Real.exp (-(135 / 100 : ℝ) * (k_cur : ℝ))) ^ T_sub * q ≤
        Real.exp (-(k_cur : ℝ)) * q := by
      have h1 := mul_le_mul_of_nonneg_right hact_card
        (pow_nonneg (Real.exp_pos (-(135 / 100 : ℝ) * (k_cur : ℝ))).le T_sub)
      exact mul_le_mul_of_nonneg_right (le_trans h1 hexp_decay) hq.le
    have hIco_split : ∑ a ∈ Finset.Ico i s, Real.exp (-(rankSeq N r a : ℝ)) =
        Real.exp (-(k_cur : ℝ)) +
        ∑ a ∈ Finset.Ico (i + 1) s, Real.exp (-(rankSeq N r a : ℝ)) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hi_lt]
    rw [hIco_split, add_mul]
    linarith

/-- Consequence of Proposition 4.1 at $i = 0$ on $\mathcal{G} = \mathcal{H} = \mathcal{F}$
(used directly in Case 3 of Theorem 1.1). -/
theorem backward_induction_at_zero
    {V : Finset α} {ℱ : Finset (Finset α)} {N r : ℕ} {ρ₀ q : ℝ}
    (hN : 3000 ≤ N) (hVN : V.card ≤ N)
    (hℱ : IsAntichainOn V ℱ)
    (hr1 : 1 ≤ r) (hrN : r ≤ N) (hbound : ∀ E ∈ ℱ, E.card ≤ r)
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) (hq : 0 < q)
    (hL : 40000 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.exp 1 * (r : ℝ)) ≤ ρ₀ / q)
    (hr_large : (7 / 28800 : ℝ) * (ρ₀ / q) < (r : ℝ)) :
    minCoverWeight V ℱ q ≤
      (3600 / 3481 : ℝ) * (13 / 10 : ℝ) * q * expectedBlocked V ℱ ρ₀ +
      (Real.log (N : ℝ)) ^ 2 * Real.exp (-(175 / 18 : ℝ) * (Real.log (N : ℝ)) ^ 2) * q := by
  classical
  set L : ℝ := ρ₀ / q
  have hLpos : 0 < L := div_pos hρ0 hq
  have hlogN_gt8 : (8 : ℝ) < Real.log (N : ℝ) := log_ge_eight hN
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hloger_ge1 : (1 : ℝ) ≤ Real.log (Real.exp 1 * (r : ℝ)) := by
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
    linarith [Real.log_nonneg hrR]
  -- Schedule stopping index s ≥ 1
  have hex_s := exists_schedule_stop hN hr1 hLpos.le
  set s : ℕ := Nat.find hex_s
  have hs_spec := Nat.find_spec hex_s
  have hs1 : 1 ≤ s := hs_spec.1
  have hks_le : (rankSeq N r s : ℝ) ≤ (7 / 28800 : ℝ) * L := hs_spec.2
  have hki_gt : ∀ i < s, (7 / 28800 : ℝ) * L < (rankSeq N r i : ℝ) := by
    intro i hi
    by_cases hi0 : i = 0
    · rw [hi0]; simpa [rankSeq] using hr_large
    · have hmin := Nat.find_min hex_s hi
      push Not at hmin
      exact hmin (by omega)
  -- Per-stage rank bounds for i < s
  have hki_gt_log : ∀ i < s,
      (175 / 18 : ℝ) * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.exp 1 * (r : ℝ)) <
        (rankSeq N r i : ℝ) := by
    intro i hi
    have h1 := hki_gt i hi
    have h2 : (175 / 18 : ℝ) * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.exp 1 * (r : ℝ)) ≤
        (7 / 28800 : ℝ) * L := by
      have : (7 / 28800 : ℝ) * (40000 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.exp 1 * (r : ℝ))) =
          (175 / 18 : ℝ) * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.exp 1 * (r : ℝ)) := by ring
      nlinarith
    linarith
  have hki_ge623 : ∀ i < s, 623 ≤ rankSeq N r i := by
    intro i hi
    have h1 := hki_gt_log i hi
    have hsq : (64 : ℝ) < (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have h2 : (622 : ℝ) < (rankSeq N r i : ℝ) := by nlinarith
    have h3 : (622 : ℕ) < rankSeq N r i := by exact_mod_cast h2
    omega
  have hki_next_ge545 : ∀ i < s, 545 ≤ rankSeq N r (i + 1) := by
    intro i hi
    have h623 : (623 : ℝ) ≤ (rankSeq N r i : ℝ) := by exact_mod_cast hki_ge623 i hi
    have hfrac : (7 / 8 : ℝ) < 1 - 1 / Real.log (N : ℝ) := by
      have : 1 / Real.log (N : ℝ) < 1 / 8 :=
        one_div_lt_one_div_of_lt (by norm_num) hlogN_gt8
      linarith
    have hprod : (545 : ℝ) ≤ (1 - 1 / Real.log (N : ℝ)) * (rankSeq N r i : ℝ) := by nlinarith
    exact Nat.le_floor hprod
  -- Upper bound on s: s < log N * log r ≤ (log N)^2
  have hs_lt_log_log : (s : ℝ) < Real.log (N : ℝ) * Real.log (r : ℝ) := by
    have hsm1_lt : s - 1 < s := by omega
    have h623 : (623 : ℝ) ≤ (rankSeq N r (s - 1) : ℝ) := by
      exact_mod_cast hki_ge623 (s - 1) hsm1_lt
    have hpow := rankSeq_le_pow r hN (s - 1)
    have hexp_le : (1 - 1 / Real.log (N : ℝ)) ^ (s - 1) ≤
        Real.exp (-((s - 1 : ℕ) : ℝ) / Real.log (N : ℝ)) := by
      have h1 : 1 - 1 / Real.log (N : ℝ) ≤ Real.exp (-(1 / Real.log (N : ℝ))) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / Real.log (N : ℝ)))
      have hfac0 : 0 ≤ 1 - 1 / Real.log (N : ℝ) := by
        have : 1 / Real.log (N : ℝ) < 1 := by rw [div_lt_one hlogN_pos]; linarith
        linarith
      calc (1 - 1 / Real.log (N : ℝ)) ^ (s - 1)
          ≤ (Real.exp (-(1 / Real.log (N : ℝ)))) ^ (s - 1) := pow_le_pow_left₀ hfac0 h1 _
        _ = Real.exp (-((s - 1 : ℕ) : ℝ) / Real.log (N : ℝ)) := by
            rw [← Real.exp_nat_mul]; ring_nf
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have h623_le : (623 : ℝ) ≤ (r : ℝ) * Real.exp (-((s - 1 : ℕ) : ℝ) / Real.log (N : ℝ)) :=
      le_trans h623 (le_trans hpow (mul_le_mul_of_nonneg_left hexp_le hr_pos.le))
    have hdiv : Real.exp (((s - 1 : ℕ) : ℝ) / Real.log (N : ℝ)) ≤ (r : ℝ) / 623 := by
      rw [le_div_iff₀ (by norm_num)]
      have hEq : -((s - 1 : ℕ) : ℝ) / Real.log (N : ℝ) =
          -(((s - 1 : ℕ) : ℝ) / Real.log (N : ℝ)) := by ring
      rw [hEq, Real.exp_neg] at h623_le
      have hmul := mul_le_mul_of_nonneg_right h623_le
        (Real.exp_pos (((s - 1 : ℕ) : ℝ) / Real.log (N : ℝ))).le
      have hcancel : (Real.exp (((s - 1 : ℕ) : ℝ) / Real.log (N : ℝ)))⁻¹ *
          Real.exp (((s - 1 : ℕ) : ℝ) / Real.log (N : ℝ)) = 1 :=
        inv_mul_cancel₀ (Real.exp_pos _).ne'
      nlinarith
    have hlog_ineq : ((s - 1 : ℕ) : ℝ) / Real.log (N : ℝ) ≤
        Real.log (r : ℝ) - Real.log (623 : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hdiv
      rw [Real.log_exp, Real.log_div hr_pos.ne' (by norm_num)] at h
      exact h
    have hmul := (div_le_iff₀ hlogN_pos).1 hlog_ineq
    have hscast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hs1
    rw [hscast] at hmul
    have h623log := log_623_gt_one
    nlinarith
  have hs_lt_log_er : (s : ℝ) < Real.log (N : ℝ) * Real.log (Real.exp 1 * (r : ℝ)) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hlt : Real.log (r : ℝ) < Real.log (Real.exp 1 * (r : ℝ)) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hr_pos.ne', Real.log_exp]; linarith
    nlinarith
  have hs_lt_sq : (s : ℝ) < (Real.log (N : ℝ)) ^ 2 := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hrN' : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hrN
    have hlogr : Real.log (r : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hr_pos hrN'
    nlinarith
  -- Sub-step count T_sub and total steps T_tot
  set T_sub : ℕ := Nat.ceil (Real.log (N : ℝ))
  set T_tot : ℕ := s * T_sub
  have hT_sub_ge9 : 9 ≤ T_sub := by
    have h8 : 8 < T_sub := Nat.lt_ceil.2 hlogN_gt8
    omega
  have hT_tot_ge9 : 9 ≤ T_tot := by
    have : 1 * 9 ≤ s * T_sub := Nat.mul_le_mul hs1 hT_sub_ge9
    simpa using this
  have hT_sub_lt : (T_sub : ℝ) < (9 / 8 : ℝ) * Real.log (N : ℝ) := by
    have hlt := Nat.ceil_lt_add_one hlogN_pos.le
    linarith
  have hT_tot_lt : (T_tot : ℝ) <
      (9 / 8 : ℝ) * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.exp 1 * (r : ℝ)) := by
    have hcast : (T_tot : ℝ) = (s : ℝ) * (T_sub : ℝ) := by exact_mod_cast rfl
    rw [hcast]
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have h1 : (s : ℝ) * (T_sub : ℝ) < (s : ℝ) * ((9 / 8 : ℝ) * Real.log (N : ℝ)) :=
      mul_lt_mul_of_pos_left hT_sub_lt hs_pos
    have h2 : (s : ℝ) * ((9 / 8 : ℝ) * Real.log (N : ℝ)) <
        (Real.log (N : ℝ) * Real.log (Real.exp 1 * (r : ℝ))) * ((9 / 8 : ℝ) * Real.log (N : ℝ)) :=
      mul_lt_mul_of_pos_right hs_lt_log_er (by positivity)
    linarith
  have hT_lt_k : ∀ i < s, (T_tot : ℝ) < (rankSeq N r i : ℝ) := by
    intro i hi
    have h1 := hki_gt_log i hi
    have hpos : 0 < (Real.log (N : ℝ)) ^ 2 * Real.log (Real.exp 1 * (r : ℝ)) := by positivity
    nlinarith
  -- Step thinning parameter γ and density lower bound
  set γ : ℝ := 1 / (8 * (T_tot : ℝ))
  have hγ0 : 0 < γ := by
    have : (9 : ℝ) ≤ (T_tot : ℝ) := by exact_mod_cast hT_tot_ge9
    positivity
  have hγ1 : γ < 1 := by
    have : (9 : ℝ) ≤ (T_tot : ℝ) := by exact_mod_cast hT_tot_ge9
    rw [div_lt_one (by positivity)]; linarith
  have hrho_ge : ∀ t ≤ T_tot, (7 / 8 : ℝ) * ρ₀ ≤ rhoSeq ρ₀ γ t := by
    intro t ht
    have h1 := rhoSeq_ge_pow hρ0 hρ1 hγ0 hγ1 t
    have h2 := one_sub_mul_le_pow_one_sub hγ0.le hγ1.le t
    have h3 : (7 / 8 : ℝ) ≤ 1 - (t : ℝ) * γ := by
      have htR : (t : ℝ) ≤ (T_tot : ℝ) := by exact_mod_cast ht
      have hTR : (0 : ℝ) < (T_tot : ℝ) := by exact_mod_cast (show 0 < T_tot by omega)
      have hprod : (t : ℝ) * γ ≤ 1 / 8 := by
        simp only [γ]
        rw [show (t : ℝ) * (1 / (8 * (T_tot : ℝ))) = (t : ℝ) / (8 * (T_tot : ℝ)) by ring,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    nlinarith
  have hq1 : q < 1 := by
    have hL_ge : (1 : ℝ) < L := by
      have hsq : (64 : ℝ) < (Real.log (N : ℝ)) ^ 2 := by nlinarith
      nlinarith
    have : ρ₀ / q > 1 := hL_ge
    rw [gt_iff_lt, one_lt_div hq] at this
    linarith
  -- Uniform lower bound on R_t > exp(5/4)
  have hR_all : ∀ t < T_tot,
      Real.exp (5 / 4 : ℝ) <
        Real.exp (-7 : ℝ) * γ * (rhoSeq ρ₀ γ t / q) / (1 - γ * rhoSeq ρ₀ γ t) := by
    intro t ht
    have ⟨hρt0, hρt1⟩ := rhoSeq_pos_lt_one hρ0 hρ1 hγ0 hγ1 t
    have h1m_pos : 0 < 1 - γ * rhoSeq ρ₀ γ t := by nlinarith only [hγ0, hγ1, hρt0, hρt1]
    have h1m_le : 1 - γ * rhoSeq ρ₀ γ t ≤ 1 := by linarith [mul_pos hγ0 hρt0]
    have hnum_ge : (35000 / 9 : ℝ) * Real.exp (-7 : ℝ) <
        Real.exp (-7 : ℝ) * γ * (rhoSeq ρ₀ γ t / q) := by
      have hρt_ge := hrho_ge t ht.le
      have hL_div : (7 / 8 : ℝ) * L ≤ rhoSeq ρ₀ γ t / q := by
        rw [le_div_iff₀ hq]; linarith only [hρt_ge, show L * q = ρ₀ from div_mul_cancel₀ ρ₀ hq.ne']
      have hγL : (35000 / 9 : ℝ) < γ * ((7 / 8 : ℝ) * L) := by
        simp only [γ]
        have hTpos : (0 : ℝ) < (T_tot : ℝ) := by exact_mod_cast (show 0 < T_tot by omega)
        rw [show 1 / (8 * (T_tot : ℝ)) * ((7 / 8 : ℝ) * L) =
            (7 * L) / (64 * (T_tot : ℝ)) by ring, lt_div_iff₀ (by positivity)]
        have hL_scaled : 40000 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.exp 1 * (r : ℝ)) ≤ L := hL
        nlinarith only [hT_tot_lt, hL_scaled]
      have hexp7 : 0 < Real.exp (-7 : ℝ) := Real.exp_pos (-7)
      have h1 : Real.exp (-7 : ℝ) * (35000 / 9 : ℝ) < Real.exp (-7 : ℝ) * (γ * ((7 / 8 : ℝ) * L)) :=
        mul_lt_mul_of_pos_left hγL hexp7
      have h2 : Real.exp (-7 : ℝ) * (γ * ((7 / 8 : ℝ) * L)) ≤
          Real.exp (-7 : ℝ) * (γ * (rhoSeq ρ₀ γ t / q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_div hγ0.le) hexp7.le
      linarith only [h1, h2]
    calc Real.exp (5 / 4 : ℝ)
        < (35000 / 9 : ℝ) * Real.exp (-7 : ℝ) := exp_125_lt_35000_div_9_mul_exp_neg7
      _ < Real.exp (-7 : ℝ) * γ * (rhoSeq ρ₀ γ t / q) := hnum_ge
      _ ≤ Real.exp (-7 : ℝ) * γ * (rhoSeq ρ₀ γ t / q) / (1 - γ * rhoSeq ρ₀ γ t) :=
          le_div_self (by positivity) h1m_pos h1m_le
  -- Apply outer backward induction at d_rem = s (i = 0) on V, ℱ, ℱ
  have h0 := outer_backward_induction hN hs1 rfl rfl hT_tot_ge9 hρ0 hρ1 rfl hq hq1
    hks_le hki_ge623 hki_next_ge545 hT_lt_k hrho_ge hR_all
    s le_rfl V ℱ ℱ hVN hℱ (Finset.Subset.refl ℱ) (by simpa [rankSeq] using hbound)
  simp only [Nat.sub_self, zero_mul] at h0
  -- Bound Ψ_0(ℱ) ≤ (13/10) * B_{ρ₀}(ℱ)
  have hΨ0 : potentialPsi T_tot ρ₀ γ 0 V ℱ ≤ (13 / 10 : ℝ) * expectedBlocked V ℱ ρ₀ := by
    unfold potentialPsi alphaWeight rhoSeq
    have hTpos : (0 : ℝ) < (T_tot : ℝ) := by exact_mod_cast (show 0 < T_tot by omega)
    have hα0 : 1 + ((T_tot : ℝ) - ((0 : ℕ) : ℝ)) / (25 * (T_tot : ℝ)) = 26 / 25 := by
      simp only [Nat.cast_zero, sub_zero]; field_simp; ring
    rw [hα0]
    have hD_le := hcSlack_le_expectedBlocked hℱ.1 hρ0 hρ1
    linarith only [hD_le]
  -- Bound ∑_{a < s} exp(-k_a) ≤ (log N)^2 * exp(-(175/18) * (log N)^2)
  have htail_sum : ∑ a ∈ Finset.Ico 0 s, Real.exp (-(rankSeq N r a : ℝ)) ≤
      (Real.log (N : ℝ)) ^ 2 * Real.exp (-(175 / 18 : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
    calc ∑ a ∈ Finset.Ico 0 s, Real.exp (-(rankSeq N r a : ℝ))
        ≤ ∑ _a ∈ Finset.Ico 0 s, Real.exp (-(175 / 18 : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha_lt : a < s := (Finset.mem_Ico.1 ha).2
          have h1 := hki_gt_log a ha_lt
          have h2 : (175 / 18 : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (rankSeq N r a : ℝ) := by
            have hnn : 0 ≤ (175 / 18 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
            nlinarith only [h1, hloger_ge1, hnn]
          apply Real.exp_le_exp.2
          linarith only [h2]
      _ = (s : ℝ) * Real.exp (-(175 / 18 : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
          rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
      _ ≤ (Real.log (N : ℝ)) ^ 2 * Real.exp (-(175 / 18 : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hs_lt_sq.le (Real.exp_pos _).le
  have hMpos : 0 ≤ (3600 / 3481 : ℝ) * q := by positivity
  calc minCoverWeight V ℱ q
      ≤ (3600 / 3481 : ℝ) * q * potentialPsi T_tot ρ₀ γ 0 V ℱ +
          (∑ a ∈ Finset.Ico 0 s, Real.exp (-(rankSeq N r a : ℝ))) * q := h0
    _ ≤ (3600 / 3481 : ℝ) * q * ((13 / 10 : ℝ) * expectedBlocked V ℱ ρ₀) +
          ((Real.log (N : ℝ)) ^ 2 * Real.exp (-(175 / 18 : ℝ) * (Real.log (N : ℝ)) ^ 2)) * q :=
        add_le_add (mul_le_mul_of_nonneg_left hΨ0 hMpos) (mul_le_mul_of_nonneg_right htail_sum hq.le)
    _ = (3600 / 3481 : ℝ) * (13 / 10 : ℝ) * q * expectedBlocked V ℱ ρ₀ +
          (Real.log (N : ℝ)) ^ 2 * Real.exp (-(175 / 18 : ℝ) * (Real.log (N : ℝ)) ^ 2) * q := by
        ring

end BackwardInduction

end HypergraphSpanning1DensityUniversality
