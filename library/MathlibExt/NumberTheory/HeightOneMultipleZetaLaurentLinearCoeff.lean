/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HeightOneMultipleZetaSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The linear Laurent coefficient of a height one multiple zeta function

For integer depth $j \ge 1$, the height one multiple zeta function agrees near $s = 1$ on
$\operatorname{Re}(s) > 1$ with a principal part of order at most $j$ plus an analytic remainder
$F(s)$. Integrating $(1-r)\zeta_r(j+2)-\zeta_r(j+1)$ over $[0,1]$ and subtracting the coefficient
of $z^{j+1}$ in $1/\Gamma(1+z)$ gives $-F'(1)$.

## References

* [P. T. Young, *Series of Height One Multiple Zeta Functions* (Corollary 3)][young2024heightone]
-/

namespace MetaMathlibExt

open Finset Filter Complex HeightOneMultipleZeta
open scoped Topology

private abbrev d (n : ℕ) : ℝ := (n : ℝ) + 1

private lemma hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity

private lemma hdC (n : ℕ) : (d n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd n).ne'

private lemma coeff_step (n j : ℕ) : harmonicCoeff (n + 1) (j + 1) =
    harmonicCoeff n (j + 1) + harmonicCoeff n j / d n := by
  rw [harmonicCoeff_succ, sum_range_succ, ← harmonicCoeff_succ]

-- Removing j Taylor coefficients from the finite product and dividing by z^j.
private noncomputable def rowTail : ℕ → ℕ → ℂ → ℂ
  | 0, j, _ => if j = 0 then 1 else 0
  | n + 1, 0, z => rowTail n 0 z * (1 + z / d n)
  | n + 1, j + 1, z => rowTail n (j + 1) z + rowTail n j z / d n

private lemma tail_at_zero (n j : ℕ) : rowTail n j 0 = (harmonicCoeff n j : ℂ) := by
  induction n generalizing j with
  | zero => cases j with
    | zero => simp [rowTail, harmonicCoeff]
    | succ j => simp [rowTail, harmonicCoeff_succ]
  | succ n ih => cases j with
    | zero => simp [rowTail, ih, harmonicCoeff]
    | succ j => simp only [rowTail, ih, coeff_step, ofReal_add, ofReal_div]

private lemma tail_split (n j : ℕ) (z : ℂ) :
    rowTail n j z = harmonicCoeff n j + z * rowTail n (j + 1) z := by
  induction n generalizing j with
  | zero => cases j with
    | zero => simp [rowTail, harmonicCoeff]
    | succ j => simp [rowTail, harmonicCoeff_succ]
  | succ n ih =>
    cases j with
    | zero =>
      have h := ih 0
      simp only [harmonicCoeff, powersetCard_zero, sum_singleton, prod_empty, ofReal_one] at h
      simp only [rowTail, harmonicCoeff, powersetCard_zero, sum_singleton, prod_empty, ofReal_one]
      linear_combination h
    | succ j =>
      simp only [rowTail, coeff_step, ofReal_add, ofReal_div, d, ofReal_natCast, ofReal_one]
      have h := ih j
      linear_combination ih (j + 1) + ((n : ℂ) + 1)⁻¹ * h

private lemma tail_diff (n j : ℕ) : Differentiable ℂ (rowTail n j) := by
  induction n generalizing j with
  | zero => exact differentiable_const _
  | succ n ih => cases j with
    | zero => exact (ih 0).mul (differentiable_const _ |>.add (differentiable_id.div_const _))
    | succ j => exact (ih _).add ((ih j).div_const _)

private lemma tail_product (z : ℂ) (n : ℕ) :
    rowTail n 0 z * n.factorial = ∏ i ∈ range n, (z + (i + 1)) := by
  induction n with
  | zero => simp [rowTail]
  | succ n ih =>
    rw [rowTail, Nat.factorial_succ, Nat.cast_mul, prod_range_succ, ← ih]
    simp only [d, ofReal_add, ofReal_natCast, ofReal_one, Nat.cast_succ]
    field_simp
    ring

private noncomputable def scale (n : ℕ) (z : ℂ) := (d n : ℂ) ^ (-z)

private lemma product_limit {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n => scale n z * rowTail (n + 1) 0 z) atTop (𝓝 (Gamma (z + 1))⁻¹) := by
  have hz' : z ≠ 0 := fun h => by simp [h] at hz
  have hG := ((GammaSeq_tendsto_Gamma z).mul_const z).inv₀
    (mul_ne_zero (Gamma_ne_zero_of_re_pos hz) hz')
  rw [mul_comm (Gamma z), ← Gamma_add_one z hz'] at hG
  apply (hG.comp (tendsto_add_atTop_nat 1)).congr
  intro n
  simp only [Function.comp_apply, GammaSeq, prod_range_succ', Nat.cast_zero, add_zero,
    Nat.cast_succ, ← tail_product, scale, d, ofReal_add, ofReal_natCast, ofReal_one, cpow_neg]
  field_simp [hz', Nat.factorial_ne_zero]

private lemma tail_majorant {q : ℝ} (hq : 0 < q) {z : ℂ} (hz : ‖z‖ ≤ q) (n j : ℕ) :
    ‖rowTail n j z‖ * q ^ j ≤ ‖rowTail n 0 q‖ := by
  induction n generalizing j with
  | zero => cases j <;> simp [rowTail]
  | succ n ih =>
    have hnorm : ‖1 + (q : ℂ) / d n‖ = 1 + q / d n := by
      rw [← ofReal_div, ← ofReal_one, ← ofReal_add, norm_real, Real.norm_eq_abs, abs_of_pos]
      positivity [hd n]
    rw [rowTail, norm_mul, hnorm]
    cases j with
    | zero =>
      simp only [rowTail, pow_zero, mul_one, norm_mul]
      apply mul_le_mul (by simpa using ih 0) _ (norm_nonneg _) (norm_nonneg _)
      refine (norm_add_le ..).trans ?_
      simp only [norm_one, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (hd n)]
      gcongr
    | succ j =>
      rw [rowTail]
      calc
        _ ≤ (‖rowTail n (j + 1) z‖ + ‖rowTail n j z / d n‖) * q ^ (j + 1) := by
          gcongr
          exact norm_add_le ..
        _ = ‖rowTail n (j + 1) z‖ * q ^ (j + 1) + (‖rowTail n j z‖ * q ^ j) * (q / d n) := by
          rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (hd n), pow_succ]
          ring
        _ ≤ ‖rowTail n 0 q‖ + ‖rowTail n 0 q‖ * (q / d n) := by
          gcongr
          · exact ih _
          · exact ih _
        _ = _ := by ring

private lemma norm_scale (n : ℕ) (z : ℂ) : ‖scale n z‖ = d n ^ (-z.re) :=
  Complex.norm_cpow_eq_rpow_re_of_pos (hd n) _

private lemma tail_growth {q : ℝ} (hq : 0 < q) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n z, ‖z‖ ≤ q → ‖rowTail (n + 1) j z‖ ≤ C * d n ^ q := by
  obtain ⟨B, hB⟩ := (product_limit (z := q) hq).norm.bddAbove_range
  have hBn (n : ℕ) := hB (Set.mem_range_self n)
  simp only [norm_mul, norm_scale, ofReal_re, Real.rpow_neg (hd _).le] at hBn
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB (Set.mem_range_self 0))
  refine ⟨B / q ^ j, by positivity, fun n z hz => ?_⟩
  have hh := tail_majorant hq hz (n + 1) j
  have h := hBn n
  rw [inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos (hd n) q)] at h
  calc
    _ ≤ (B * d n ^ q) / q ^ j := (le_div_iff₀ (pow_pos hq _)).mpr (hh.trans h)
    _ = _ := by ring

private lemma coeff_growth {q : ℝ} (hq : 0 < q) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n, harmonicCoeff n j ≤ C * d n ^ q := by
  obtain ⟨C, hC, h⟩ := tail_growth hq j
  have h' (n : ℕ) := h n 0 (by simpa using hq.le)
  simp only [tail_at_zero, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (harmonicCoeff_nonneg ..)] at h'
  refine ⟨max C (harmonicCoeff 0 j), hC.trans (le_max_left ..), ?_⟩
  intro n
  cases n with
  | zero => simp [d]
  | succ n =>
    refine (h' n).trans (mul_le_mul (le_max_left ..) ?_ (Real.rpow_nonneg (hd n).le _) ?_)
    · exact Real.rpow_le_rpow (hd n).le (by simp [d]) hq.le
    · exact hC.trans (le_max_left ..)

private lemma power_sum {a : ℝ} (ha : a < -1) : Summable (fun n => d n ^ a) := by
  simpa only [d, Nat.cast_succ] using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr ha)

private lemma scale_coeff_limit {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    Tendsto (fun n => scale n z * (harmonicCoeff (n + 1) j : ℂ)) atTop (𝓝 0) := by
  let q := z.re / 2
  have hq : 0 < q := half_pos hz
  obtain ⟨C, _, h⟩ := tail_growth hq j
  have hh (n : ℕ) := h n 0 (by simpa using hq.le)
  simp only [tail_at_zero] at hh
  have hdlim : Tendsto d atTop atTop := by
    simpa only [Function.comp_def, d, Nat.cast_succ] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  apply squeeze_zero_norm (a := fun n => C * d n ^ (-q))
  · intro n
    rw [norm_mul, norm_scale]
    refine (mul_le_mul_of_nonneg_left (hh n) (Real.rpow_nonneg (hd n).le _)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add (hd n)]
    congr 2
    dsimp [q]
    ring
  · simpa using ((tendsto_rpow_neg_atTop hq).comp hdlim).const_mul C

private lemma tail_limit {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    Tendsto (fun n => scale n z * rowTail (n + 1) j z) atTop (𝓝 ((Gamma (z + 1))⁻¹ / z ^ j)) := by
  have hz' : z ≠ 0 := fun h => by simp [h] at hz
  induction j with
  | zero => simpa using product_limit hz
  | succ j ih =>
    have h := (ih.sub (scale_coeff_limit hz j)).div_const z
    rw [sub_zero, div_div, ← pow_succ] at h
    apply h.congr
    intro n
    rw [tail_split (n + 1) j, div_eq_iff hz']
    ring

private lemma dirichlet_sum {z : ℂ} (hz : 0 < z.re) (p : ℕ) :
    HasSum (fun n => scale n z * (harmonicCoeff n p : ℂ) / d n)
      (heightOneMultipleZeta (1 + z) p) := by
  obtain ⟨C, _, h⟩ := coeff_growth (half_pos hz) p
  have hs := (power_sum (a := -z.re + z.re / 2 - 1) (by linarith)).mul_left C
  have hb (n : ℕ) : ‖scale n z * (harmonicCoeff n p : ℂ) / d n‖ ≤
      C * d n ^ (-z.re + z.re / 2 - 1) := by
    simp only [norm_div, norm_mul, norm_scale, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (harmonicCoeff_nonneg ..), abs_of_pos (hd n)]
    rw [Real.rpow_sub_one (hd n).ne', ← mul_div_assoc, Real.rpow_add (hd n)]
    apply div_le_div_of_nonneg_right _ (hd n).le
    simpa only [mul_left_comm] using
      mul_le_mul_of_nonneg_left (h n) (Real.rpow_nonneg (hd n).le (-z.re))
  have he (n : ℕ) : scale n z * (harmonicCoeff n p : ℂ) / d n =
      ((n : ℂ) + 1) ^ (-(1 + z)) * ∑ T ∈ (Icc 1 n).powersetCard p, ∏ m ∈ T, (1 / (m : ℂ)) := by
    rw [neg_add, add_comm (-1 : ℂ), cpow_add _ _ (by exact_mod_cast Nat.succ_ne_zero n),
      cpow_neg_one]
    simp [scale, harmonicCoeff, d, div_eq_mul_inv, mul_right_comm]
  simpa only [heightOneMultipleZeta, ← he] using (hs.of_norm_bounded hb).hasSum

private noncomputable def logStep (n : ℕ) := Real.log (d (n + 1) / d n)

private lemma d_step (n : ℕ) : d (n + 1) = d n + 1 := by simp [d]

private lemma logStep_bounds (n : ℕ) :
    1 / d (n + 1) ≤ logStep n ∧ logStep n ≤ 1 / d n := by
  have hp := div_pos (hd (n + 1)) (hd n)
  constructor
  · refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos hp)
    rw [inv_div, d_step]
    field_simp
    ring
  · refine (Real.log_le_sub_one_of_pos hp).trans_eq ?_
    rw [d_step]
    field_simp
    ring

private lemma logStep_error (n : ℕ) : logStep n - 1 / d (n + 1) ≤ (1 / d n) ^ 2 := by
  refine (sub_le_sub_right (logStep_bounds n).2 _).trans ?_
  rw [d_step, div_pow, one_pow]
  have hp := hd n
  field_simp
  linarith

private lemma scale_exp (n : ℕ) (z : ℂ) :
    scale n z = exp (-z * (Real.log (d n) : ℂ)) := by
  rw [scale, cpow_def_of_ne_zero (hdC n), ofReal_log (hd n).le, mul_comm]

private noncomputable def gap (n : ℕ) (z : ℂ) : ℂ :=
  scale (n + 1) z * (exp (z * logStep n) - 1 - z / d (n + 1))

private lemma gap_eq (n : ℕ) (z : ℂ) :
    gap n z = scale n z - scale (n + 1) z * (1 + z / d (n + 1)) := by
  have he : scale (n + 1) z * exp (z * logStep n) = scale n z := by
    rw [scale_exp, scale_exp, ← exp_add, logStep, Real.log_div (hd _).ne' (hd _).ne', ofReal_sub]
    congr 1
    ring
  rw [gap]
  linear_combination he

private lemma gap_deriv (n : ℕ) : HasDerivAt (gap n)
    ((logStep n - 1 / d (n + 1) : ℝ) : ℂ) 0 := by
  have h := (((hasDerivAt_id (0 : ℂ)).mul_const (logStep n : ℂ)).cexp.sub_const 1).sub
    ((hasDerivAt_id (0 : ℂ)).div_const (d (n + 1)))
  have hscale : Differentiable ℂ (scale (n + 1)) := by
    simp only [funext (scale_exp (n + 1))]
    fun_prop
  convert (hscale 0).hasDerivAt.mul h using 1
  · funext z
    rfl
  · simp [scale]

private lemma gap_bound (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    ‖gap n z‖ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * d n ^ (1 / 4 : ℝ) * (2 * (1 / d n) ^ 2) := by
  have ht : 1 ≤ d n := by simp [d]
  have ht' : 1 ≤ d (n + 1) := by rw [d_step]; linarith
  have hre : -z.re ≤ 1 / 4 := by linarith [(abs_le.mp (abs_re_le_norm z)).1]
  have hsmall : ‖z‖ ≤ 1 := by linarith
  have hL := logStep_bounds n
  have hpos : 0 ≤ logStep n := (one_div_pos.mpr (hd _)).le.trans hL.1
  have hnorm : ‖z * (logStep n : ℂ)‖ ≤ 1 / d n := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    exact (mul_le_of_le_one_left hpos hsmall).trans hL.2
  have hunit : 1 / d n ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one ht
  have herr := norm_exp_sub_one_sub_id_le (hnorm.trans hunit)
  have hlin : ‖z * (logStep n : ℂ) - z / d (n + 1)‖ ≤ (1 / d n) ^ 2 := by
    rw [div_eq_mul_one_div, ← mul_sub, ← ofReal_one, ← ofReal_div, ← ofReal_sub, norm_mul,
      norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hL.1)]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hL.1) hsmall).trans (logStep_error n)
  have hb : ‖exp (z * logStep n) - 1 - z / d (n + 1)‖ ≤ 2 * (1 / d n) ^ 2 := by
    have he := norm_add_le (exp (z * logStep n) - 1 - z * logStep n)
      (z * logStep n - z / d (n + 1))
    rw [sub_add_sub_cancel] at he
    linarith [herr.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)]
  rw [gap, norm_mul, norm_scale]
  apply mul_le_mul _ hb (norm_nonneg _) (by positivity [hd n])
  rw [← Real.mul_rpow (by norm_num) (hd n).le]
  exact (Real.rpow_le_rpow_of_exponent_le ht' hre).trans
    (Real.rpow_le_rpow (hd _).le (by rw [d_step]; linarith) (by norm_num))

private noncomputable def correction (j n : ℕ) (z : ℂ) := gap n z * rowTail (n + 1) j z

private lemma correction_diff (j n : ℕ) : Differentiable ℂ (correction j n) := by
  apply Differentiable.mul _ (tail_diff (n + 1) j)
  simp only [funext (gap_eq n), funext (scale_exp n), funext (scale_exp (n + 1))]
  fun_prop

private lemma correction_bound (j : ℕ) : ∃ u : ℕ → ℝ, Summable u ∧
    ∀ n z, z ∈ Metric.ball (0 : ℂ) (1 / 4) → ‖correction j n z‖ ≤ u n := by
  obtain ⟨C, hC, h⟩ := tail_growth (q := 1 / 4) (by norm_num) j
  refine ⟨_, (power_sum (a := -(3 / 2)) (by norm_num)).mul_left (2 ^ (1 / 4 : ℝ) * 2 * C), ?_⟩
  intro n z hz
  have hz' := (mem_ball_zero_iff.mp hz).le
  rw [correction, norm_mul]
  refine (mul_le_mul (gap_bound n hz') (h n z hz') (norm_nonneg _)
    (by positivity [hd n])).trans_eq ?_
  rw [show -(3 / 2 : ℝ) = 1 / 4 + 1 / 4 + (-2) by norm_num, Real.rpow_add (hd n),
    Real.rpow_add (hd n), Real.rpow_neg (hd n).le, Real.rpow_two, ← inv_pow, one_div]
  ring

private noncomputable def regular (j : ℕ) (z : ℂ) := ∑' n, correction j n z

private noncomputable def momentTerm (j n : ℕ) : ℝ :=
  (logStep n - 1 / d (n + 1)) * harmonicCoeff (n + 1) j

private lemma regular_analytic (j : ℕ) : AnalyticAt ℂ (regular j) 0 := by
  obtain ⟨u, hu, h⟩ := correction_bound j
  exact (differentiableOn_tsum_of_summable_norm hu (fun n => (correction_diff j n).differentiableOn)
    Metric.isOpen_ball h).analyticAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))

private lemma regular_deriv (j : ℕ) :
    HasSum (fun n => (momentTerm j n : ℂ)) (deriv (regular j) 0) := by
  obtain ⟨u, hu, h⟩ := correction_bound j
  refine (hasSum_deriv_of_summable_norm hu (fun n => (correction_diff j n).differentiableOn)
    Metric.isOpen_ball h (Metric.mem_ball_self (by norm_num))).congr_fun fun n => ?_
  have hd' := (gap_deriv n).mul ((tail_diff (n + 1) j 0).hasDerivAt)
  change (momentTerm j n : ℂ) = deriv (gap n * rowTail (n + 1) j) 0
  rw [hd'.deriv, tail_at_zero]
  simp [gap, scale, momentTerm]

private lemma height_eq {z : ℂ} (hz : 0 < z.re) (hsmall : z ∈ Metric.ball 0 (1 / 4)) (p : ℕ) :
    heightOneMultipleZeta (1 + z) p = (Gamma (z + 1))⁻¹ / z ^ (p + 1) + regular (p + 1) z := by
  let Z (n : ℕ) := scale n z * (harmonicCoeff n p : ℂ) / d n
  let T (n : ℕ) := scale n z * rowTail (n + 1) (p + 1) z
  have step (n : ℕ) : Z (n + 1) = T (n + 1) - T n + correction (p + 1) n z := by
    dsimp only [Z, T, correction]
    rw [gap_eq, rowTail]
    linear_combination (scale (n + 1) z / (d (n + 1) : ℂ)) * (tail_split (n + 1) p z).symm
  have hstart : Z 0 = T 0 := by
    simp only [Z, T, rowTail, scale, d, Nat.cast_zero, zero_add, ofReal_one, one_cpow,
      one_mul, div_one, Nat.succ_ne_zero, ↓reduceIte, zero_add, ← tail_at_zero]
  have hfin (N : ℕ) : ∑ n ∈ range (N + 1), Z n = T N + ∑ n ∈ range N, correction (p + 1) n z := by
    rw [sum_range_succ', hstart]
    simp_rw [step, sum_add_distrib, sum_range_sub T]
    ring
  obtain ⟨u, hu, h⟩ := correction_bound (p + 1)
  have hs := (hu.of_norm_bounded fun n => h n z hsmall).hasSum.tendsto_sum_nat
  have hleft := (dirichlet_sum hz p).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique (hleft.congr hfin) ((tail_limit hz (p + 1)).add hs)

private noncomputable def kernel (p n : ℕ) (x : ℝ) :=
  harmonicCoeff n p / (d n * (d n + x))

private noncomputable def integrand (p : ℕ) (x : ℝ) :=
  (x : ℂ) * multipleHurwitzZeta (1 - x) (((p + 1 : ℕ) : ℂ) + 2) -
    multipleHurwitzZeta (1 - x) ((p : ℂ) + 2)

private lemma integral_rows (p : ℕ) : HasSum
    (fun n => ∫ x in (0 : ℝ)..1, ((x * kernel (p + 1) n x - kernel p n x : ℝ) : ℂ))
    (∫ x in (0 : ℝ)..1, integrand p x) := by
  have h0 (k : ℕ) : Summable (fun n => kernel k n 0) := by
    exact Complex.summable_ofReal.mp (hasSum_kernel (x := 0) (by simp) k).summable
  have hk (k n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
      0 ≤ kernel k n x ∧ kernel k n x ≤ kernel k n 0 := by
    have hp := hd n
    simp only [kernel, add_zero]
    constructor
    · exact div_nonneg (harmonicCoeff_nonneg ..) (mul_nonneg hp.le (by linarith))
    · exact div_le_div_of_nonneg_left (harmonicCoeff_nonneg ..) (mul_pos hp hp)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx) hp.le)
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => kernel (p + 1) n 0 + kernel p n 0)
  · intro n
    unfold kernel
    fun_prop
  · intro n
    refine MeasureTheory.ae_of_all _ fun x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    rw [norm_real, Real.norm_eq_abs]
    have h := abs_sub_le (x * kernel (p + 1) n x) 0 (kernel p n x)
    simp only [sub_zero, zero_sub, abs_neg] at h
    refine h.trans ?_
    rw [abs_mul, abs_of_nonneg hx.1.le, abs_of_nonneg (hk _ _ hx.1.le).1,
      abs_of_nonneg (hk _ _ hx.1.le).1]
    exact add_le_add ((mul_le_of_le_one_left (hk _ _ hx.1.le).1 hx.2).trans (hk _ _ hx.1.le).2)
      (hk _ _ hx.1.le).2
  · exact .of_forall fun _ _ => (h0 _).add (h0 _)
  · exact intervalIntegrable_const
  · refine MeasureTheory.ae_of_all _ fun x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hs k := hasSum_kernel (x := x) ⟨hx.1.le, hx.2⟩ k
    simpa only [ofReal_sub, ofReal_mul, kernel, integrand, d] using
      ((hs (p + 1)).mul_left (x : ℂ)).sub (hs p)

private lemma integral_row (p n : ℕ) :
    (∫ x in (0 : ℝ)..1, x * kernel (p + 1) n x - kernel p n x) =
      harmonicCoeff n (p + 1) / d n - harmonicCoeff (n + 1) (p + 1) / d (n + 1) -
        momentTerm (p + 1) n := by
  have hp := hd n
  have he (x : ℝ) (hx : x ∈ Set.uIcc 0 1) : x * kernel (p + 1) n x - kernel p n x =
      harmonicCoeff n (p + 1) / d n - (1 / (d n + x)) * harmonicCoeff (n + 1) (p + 1) := by
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hdx : 0 < d n + x := add_pos_of_pos_of_nonneg hp hx.1
    rw [coeff_step, kernel, kernel]
    field_simp
    ring
  have hcont : ContinuousOn (fun x : ℝ => 1 / (d n + x)) (Set.uIcc 0 1) :=
    continuousOn_const.div (continuous_const.add continuous_id).continuousOn fun x hx => by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
      exact (add_pos_of_pos_of_nonneg hp hx.1).ne'
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_sub intervalIntegrable_const
    (hcont.intervalIntegrable.mul_const _), intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const]
  have hlog := intervalIntegral.integral_comp_add_left (a := 0) (b := 1) (fun x : ℝ => 1 / x) (d n)
  simp only [add_zero] at hlog
  rw [hlog, integral_one_div_of_pos hp (by linarith), momentTerm, logStep, d_step]
  simp only [sub_zero, one_smul]
  ring

private lemma regular_integral (p : ℕ) :
    -deriv (regular (p + 1)) 0 = ∫ x in (0 : ℝ)..1, integrand p x := by
  let B (n : ℕ) : ℂ := (harmonicCoeff n (p + 1) / d n : ℝ)
  have hB : Tendsto B atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have h := scale_coeff_limit (z := 1) (by norm_num) (p + 1)
    apply squeeze_zero_norm _ (tendsto_zero_iff_norm_tendsto_zero.mp h)
    intro n
    simp only [B, norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (harmonicCoeff_nonneg ..)
      (hd _).le), norm_mul, norm_scale, one_re, Real.rpow_neg_one,
      abs_of_nonneg (harmonicCoeff_nonneg ..),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (harmonicCoeff_nonneg ..) (hd n) (by rw [d_step]; linarith)
  have hs := (integral_rows p).add (regular_deriv (p + 1))
  have he (n : ℕ) : (∫ x in (0 : ℝ)..1, ((x * kernel (p + 1) n x - kernel p n x : ℝ) : ℂ)) +
      (momentTerm (p + 1) n : ℂ) = B n - B (n + 1) := by
    rw [intervalIntegral.integral_ofReal, integral_row, ofReal_sub, ofReal_sub, sub_add_cancel]
  have htel := (hs.congr_fun (fun n => (he n).symm)).tendsto_sum_nat
  simp only [sum_range_sub' B] at htel
  have hzero : B 0 = 0 := by simp [B, harmonicCoeff_succ]
  have ht := tendsto_nhds_unique htel (tendsto_const_nhds.sub hB)
  rw [hzero, sub_zero] at ht
  linear_combination -ht

private noncomputable def invGammaShift (z : ℂ) := (Gamma (z + 1))⁻¹

private noncomputable def taylorCoeff (i : ℕ) :=
  iteratedDeriv i invGammaShift 0 / (i.factorial : ℂ)

private lemma gamma_principal (j : ℕ) : ∃ c : ℕ → ℂ, ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
    deriv G 0 = taylorCoeff (j + 1) ∧ ∀ z ≠ 0,
      invGammaShift z / z ^ j = ∑ i ∈ range j, c i / z ^ (i + 1) + G z := by
  have ha : AnalyticAt ℂ invGammaShift 0 :=
    ((differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)).analyticAt 0)
  obtain ⟨H, hH, he⟩ := ha.exists_eq_sum_add_pow_mul (j + 2)
  let G (z : ℂ) := taylorCoeff j + z * taylorCoeff (j + 1) + z ^ 2 * H z
  refine ⟨fun i => taylorCoeff (j - 1 - i), G, ?_, ?_, fun z hz => ?_⟩
  · exact (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).add
      ((analyticAt_id.pow 2).mul hH)
  · have h := (((hasDerivAt_id (0 : ℂ)).mul_const (taylorCoeff (j + 1))).const_add
      (taylorCoeff j)).add (((hasDerivAt_id (0 : ℂ)).pow 2).mul hH.differentiableAt.hasDerivAt)
    change deriv ((fun x : ℂ => taylorCoeff j + x * taylorCoeff (j + 1)) + id ^ 2 * H) 0 = _
    simpa using h.deriv
  · have hterm (i : ℕ) : (z ^ i / i.factorial) • iteratedDeriv i invGammaShift 0 =
        taylorCoeff i * z ^ i := by rw [smul_eq_mul, taylorCoeff]; ring
    have h := he z
    simp only [hterm, smul_eq_mul, sum_range_succ] at h
    rw [h, div_eq_iff (pow_ne_zero j hz), add_mul, sum_mul]
    have hsum : ∑ i ∈ range j, taylorCoeff (j - 1 - i) / z ^ (i + 1) * z ^ j =
        ∑ i ∈ range j, taylorCoeff i * z ^ i := by
      rw [← sum_range_reflect (fun i => taylorCoeff i * z ^ i)]
      refine sum_congr rfl fun i hi => ?_
      have hpow : z ^ j = z ^ (j - 1 - i) * z ^ (i + 1) := by
        rw [← pow_add, show j - 1 - i + (i + 1) = j by have hi' := mem_range.mp hi; omega]
      rw [hpow]
      field_simp [hz]
    rw [hsum]
    simp only [G, pow_add, pow_one]
    ring

/-- **Linear Laurent coefficient of the height one multiple zeta function.** Let $j \ge 1$ be an
integer, write $\zeta(s, \{1\}^{j-1})$ for the height one multiple zeta function and $\zeta_r(s)$
for the multiple Hurwitz zeta function of order $r$. There are complex numbers
$c_0, \dots, c_{j-1}$ and a function $F$ analytic at $s = 1$ such that
$\zeta(s, \{1\}^{j-1}) = \sum_{i=0}^{j-1} c_i (s - 1)^{-(i+1)} + F(s)$ for all $s$ near $1$
with $\operatorname{Re} s > 1$, and
$$-F'(1) = \int_0^1 \bigl((1 - r) \, \zeta_r(j + 2) - \zeta_r(j + 1)\bigr) \, dr - a_{j+1},$$
where $a_{j+1}$ is the coefficient of $s^{j+1}$ in the Taylor expansion of $1/\Gamma(s + 1)$
at $s = 0$.

The number $-F'(1)$ generalizes the first Stieltjes constant $\gamma_1$: for $j = 1$ and
$\operatorname{Re} s > 1$, $\zeta(s, \{1\}^0)$ equals the Riemann zeta function $\zeta(s)$, whose
Laurent expansion at $s = 1$ is $\zeta(s) = \frac{1}{s - 1} + \gamma - \gamma_1 (s - 1) + \cdots$
with Euler's constant $\gamma$, so $-F'(1) = \gamma_1$.

Source: Paul Thomas Young, *Series of Height One Multiple Zeta Functions*, INTEGERS 24
(2024), Article A43, Corollary 3 (`integers-2024-A43-cor-3`). -/
public theorem heightOneMultipleZeta_laurent_linear_coeff (j : ℕ) (hj : 1 ≤ j) :
    ∃ c : ℕ → ℂ, ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧
      (∀ᶠ s in nhdsWithin (1 : ℂ) {s | 1 < s.re},
        heightOneMultipleZeta s (j - 1) =
          ∑ i ∈ Finset.range j, c i / (s - 1) ^ (i + 1) + F s) ∧
      -deriv F 1 =
        (∫ r in (0 : ℝ)..1, ((1 - (r : ℂ)) * multipleHurwitzZeta r ((j : ℂ) + 2) -
          multipleHurwitzZeta r ((j : ℂ) + 1))) -
        iteratedDeriv (j + 1) (fun s : ℂ => (Complex.Gamma (s + 1))⁻¹) 0 /
          ((j + 1).factorial : ℂ) := by
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, j = p + 1 := ⟨j - 1, by omega⟩
  obtain ⟨c, G, hG, hG', hsplit⟩ := gamma_principal (p + 1)
  let F (s : ℂ) := G (s - 1) + regular (p + 1) (s - 1)
  have ha := hG.add (regular_analytic (p + 1))
  have hshift : AnalyticAt ℂ (fun s : ℂ => s - 1) 1 := analyticAt_id.sub analyticAt_const
  have hF : AnalyticAt ℂ F 1 := (show AnalyticAt ℂ (G + regular (p + 1)) (1 - 1) by
    simpa only [sub_self] using ha).comp (f := fun s : ℂ => s - 1) hshift
  refine ⟨c, F, hF, ?_, ?_⟩
  · have hball : Metric.ball (1 : ℂ) (1 / 4) ∈ nhdsWithin 1 {s : ℂ | 1 < s.re} :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hball] with s hs hb
    have hz : 0 < (s - 1).re := by simpa only [sub_re, one_re, sub_pos] using hs
    have hnorm : s - 1 ∈ Metric.ball 0 (1 / 4) := mem_ball_zero_iff.mpr (mem_ball_iff_norm.mp hb)
    have he := height_eq hz hnorm p
    rw [add_sub_cancel, ← invGammaShift, hsplit (s - 1) (fun h => by simp [h] at hz)] at he
    simpa only [Nat.add_sub_cancel, add_assoc, F] using he
  · have houter : HasDerivAt (G + regular (p + 1))
        (deriv G 0 + deriv (regular (p + 1)) 0) (1 - 1) := by
      simpa only [sub_self] using hG.differentiableAt.hasDerivAt.add
        (regular_analytic (p + 1)).differentiableAt.hasDerivAt
    have hder : deriv F 1 = deriv G 0 + deriv (regular (p + 1)) 0 := by
      change deriv ((G + regular (p + 1)) ∘ fun s : ℂ => s - 1) 1 = _
      simpa only [mul_one] using (houter.comp 1 (h := fun s : ℂ => s - 1)
        ((hasDerivAt_id (1 : ℂ)).sub_const 1)).deriv
    have hi := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) (integrand p) 1
    rw [sub_self, sub_zero, ← regular_integral] at hi
    have hi' : (∫ r in (0 : ℝ)..1, ((1 - (r : ℂ)) *
        multipleHurwitzZeta r (((p + 1 : ℕ) : ℂ) + 2) -
        multipleHurwitzZeta r (((p + 1 : ℕ) : ℂ) + 1))) = -deriv (regular (p + 1)) 0 := by
      rw [← hi]
      apply intervalIntegral.integral_congr
      intro r _
      norm_num [integrand, add_assoc]
    rw [hder, hG', hi']
    change -(_ + _) = _ - taylorCoeff (p + 1 + 1)
    ring

end MetaMathlibExt
