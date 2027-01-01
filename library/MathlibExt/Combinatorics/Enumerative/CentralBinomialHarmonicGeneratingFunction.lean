/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section
namespace MetaMathlibExt

/-! # Generating function of central binomial times harmonic numbers -/

-- Helper: recurrence for Ring.choose, proved from descPochhammer characterization.
-- Used to identify binomial-series coefficients with centralBinom.
private lemma choose_succ_mul (a : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * Ring.choose a (n + 1) = (a - n) * Ring.choose a n := by
  have h1 := Ring.choose_eq_smul (R := ℝ) (a := a) (n := n + 1)
  have h0 := Ring.choose_eq_smul (R := ℝ) (a := a) (n := n)
  have hD := descPochhammer_succ_right ℤ n
  have hfact : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hP : (descPochhammer ℤ (n + 1)).smeval a
      = (descPochhammer ℤ n).smeval a * (a - n) := by
    rw [hD, Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast]
    simp [pow_zero, pow_one]
  have hfact_ne : ((n.factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [h1, h0, hP, hfact]
  simp only [smul_eq_mul]
  field_simp

-- Helper: Ring.choose (-1/2) n * (-4)^n equals centralBinom n.
-- By induction using choose_succ_mul and Nat.succ_mul_centralBinom_succ.
private lemma choose_neg_half_mul (n : ℕ) :
    Ring.choose (-1/2 : ℝ) n * (-4) ^ n = (Nat.centralBinom n : ℝ) := by
  induction n with
  | zero => simp [Nat.centralBinom_zero]
  | succ n ih =>
    have hrec := choose_succ_mul (-1/2 : ℝ) n
    have hcb := Nat.succ_mul_centralBinom_succ n
    have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hcbR : ((n : ℝ) + 1) * ((Nat.centralBinom (n + 1) : ℕ) : ℝ)
        = 2 * (2 * (n : ℝ) + 1) * ((Nat.centralBinom n : ℕ) : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hcb
      push_cast at this ⊢
      linarith [this]
    have hfactor : ((-1/2 : ℝ) - (n : ℝ)) * (-4) = 2 * (2 * (n : ℝ) + 1) := by ring
    have hstep : Ring.choose (-1/2 : ℝ) (n + 1) * (-4) ^ (n + 1)
        = (2 * (2 * (n : ℝ) + 1) / ((n : ℝ) + 1))
          * (Ring.choose (-1/2 : ℝ) n * (-4) ^ n) := by
      rw [pow_succ]
      field_simp
      nlinarith [hrec, hfactor]
    rw [hstep, ih]
    field_simp
    linarith [hcbR]

-- Helper: binomialSeries applied to a constant vector.
private lemma binomialSeries_coeff (a z : ℝ) (n : ℕ) :
    ((binomialSeries ℝ a n) fun _ => z) = Ring.choose a n * z ^ n := by
  rw [binomialSeries_apply]
  simp [List.ofFn_const, List.prod_replicate, smul_eq_mul]

/-- If `|y| < 1 / 4`, then `0 < 1 - 4 * y`. -/
private lemma one_sub_four_mul_pos {y : ℝ} (hy : |y| < 1 / 4) : 0 < 1 - 4 * y := by
  have := (abs_lt.mp hy).2
  linarith

-- Helper: generating function of centralBinom itself.
-- From the binomial series for (1+z)^(-1/2) at z = -4y.
private lemma hasSum_centralBinom (y : ℝ) (hy : |y| < 1 / 4) :
    HasSum (fun n : ℕ => (Nat.centralBinom n : ℝ) * y ^ n)
      (1 / Real.sqrt (1 - 4 * y)) := by
  have hz : |(-4 : ℝ) * y| < 1 := by
    have h : |(-4 : ℝ) * y| = 4 * |y| := by rw [abs_mul]; norm_num
    rw [h]; linarith
  have hmem : (-4 * y) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs,
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    exact hz
  have hbase := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (-1/2 : ℝ))).hasSum_sub hmem
  simp only [sub_zero] at hbase
  have hterm : ∀ n : ℕ, ((binomialSeries ℝ (-1/2 : ℝ) n) fun _ => -4 * y)
      = (Nat.centralBinom n : ℝ) * y ^ n := by
    intro n
    rw [binomialSeries_coeff]
    have hcn := choose_neg_half_mul n
    have : Ring.choose (-1/2 : ℝ) n * (-4 * y) ^ n
        = (Ring.choose (-1/2 : ℝ) n * (-4) ^ n) * y ^ n := by ring
    rw [this, hcn]
  simp_rw [hterm] at hbase
  have hpos := one_sub_four_mul_pos hy
  have hval : ((1 : ℝ) + -4 * y) ^ (-1/2 : ℝ) = 1 / Real.sqrt (1 - 4 * y) := by
    have heq : (1 : ℝ) + -4 * y = 1 - 4 * y := by ring
    rw [heq]
    have hpos' : (0 : ℝ) ≤ 1 - 4 * y := le_of_lt hpos
    have e1 : (-1/2 : ℝ) = -((1/2 : ℝ)) := by ring
    rw [e1, Real.rpow_neg hpos', Real.sqrt_eq_rpow, inv_eq_one_div]
  rw [hval] at hbase
  exact hbase

-- Helper: harmonic numbers are nonnegative (as reals).
private lemma harmonic_nonnegR (n : ℕ) : (0 : ℝ) ≤ ((harmonic n : ℚ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := harmonic_succ n
    have h1 : ((harmonic (n+1) : ℚ) : ℝ)
        = ((harmonic n : ℚ) : ℝ) + (((n+1 : ℕ) : ℚ) : ℝ)⁻¹ := by
      rw [h]; push_cast; ring
    rw [h1]
    positivity

-- Helper: harmonic n ≤ n (as reals), for the radius domination n*(4q)^n.
private lemma harmonic_leR (n : ℕ) : (((harmonic n : ℚ) : ℝ)) ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := harmonic_succ n
    have h1 : ((harmonic (n+1) : ℚ) : ℝ)
        = ((harmonic n : ℚ) : ℝ) + (((n+1 : ℕ) : ℚ) : ℝ)⁻¹ := by
      rw [h]; push_cast; ring
    rw [h1]
    have h2 : ((((n+1 : ℕ) : ℚ)) : ℝ)⁻¹ ≤ 1 := by
      have hle : (1:ℝ) ≤ (((n+1 : ℕ) : ℚ) : ℝ) := by
        have : (1:ℕ) ≤ n+1 := Nat.le_add_left 1 n
        exact_mod_cast this
      calc ((((n+1 : ℕ) : ℚ)) : ℝ)⁻¹ ≤ (1:ℝ)⁻¹ := inv_anti₀ (by norm_num) hle
        _ = 1 := inv_one
    have hcast : (((n+1 : ℕ)) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    linarith

-- Helper: coefficient recurrence (n+1) c_{n+1} = 2(2n+1) c_n + b_{n+1},
-- from harmonic_succ and Nat.succ_mul_centralBinom_succ.
private lemma coeff_recurrence (n : ℕ) :
    ((n : ℝ) + 1) * ((Nat.centralBinom (n+1) : ℝ) * ((harmonic (n+1) : ℚ) : ℝ))
      = 2 * (2 * (n : ℝ) + 1) * ((Nat.centralBinom n : ℝ) * ((harmonic n : ℚ) : ℝ))
        + (Nat.centralBinom (n+1) : ℝ) := by
  have hcb := Nat.succ_mul_centralBinom_succ n
  have hcbR : ((n : ℝ) + 1) * ((Nat.centralBinom (n + 1) : ℕ) : ℝ)
      = 2 * (2 * (n : ℝ) + 1) * ((Nat.centralBinom n : ℕ) : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hcb
    push_cast at h ⊢
    linarith [h]
  have hh := harmonic_succ n
  have hhR : ((harmonic (n+1) : ℚ) : ℝ)
      = ((harmonic n : ℚ) : ℝ) + (((n+1 : ℕ) : ℚ) : ℝ)⁻¹ := by
    rw [hh]; push_cast; ring
  have hcast : ((((n+1 : ℕ) : ℚ)) : ℝ) = (n : ℝ) + 1 := by norm_cast
  have hexpand : ((n : ℝ) + 1) * ((Nat.centralBinom (n+1) : ℝ) *
      (((harmonic n : ℚ) : ℝ) + ((((n+1 : ℕ) : ℚ)) : ℝ)⁻¹))
      = (((n : ℝ) + 1) * (Nat.centralBinom (n+1) : ℝ)) * ((harmonic n : ℚ) : ℝ)
        + (Nat.centralBinom (n+1) : ℝ) := by
    rw [hcast]
    field_simp
  have hcbR2 : ((n : ℝ) + 1) * ((Nat.centralBinom (n+1) : ℕ) : ℝ)
      = 2 * (2 * (n : ℝ) + 1) * ((Nat.centralBinom n : ℕ) : ℝ) := hcbR
  rw [hhR, hexpand, hcbR2]
  ring

-- Helper: ODE summand identity following from coeff_recurrence.
private lemma ode_term (n : ℕ) (y : ℝ) :
    ((n : ℝ) + 1) * ((Nat.centralBinom (n+1) : ℝ) * ((harmonic (n+1) : ℚ) : ℝ)) * y^(n+1)
      - 4 * ((n : ℝ) * ((Nat.centralBinom n : ℝ) * ((harmonic n : ℚ) : ℝ)) * y^(n+1))
      - 2 * (((Nat.centralBinom n : ℝ) * ((harmonic n : ℚ) : ℝ)) * y^(n+1))
      = (Nat.centralBinom (n+1) : ℝ) * y^(n+1) := by
  rw [coeff_recurrence]
  ring

-- The generating function F is the sum of this series.
private noncomputable abbrev centralHarmSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun n => (Nat.centralBinom n : ℝ) * (harmonic n : ℝ))

-- Helper: norm domination of the harmonic-weighted central binomial series,
-- giving summability against any q < 1/4 via n * (4q)^n.
private lemma summable_centralHarm_bound (q : ℝ) (hq0 : 0 ≤ q) (hq : q < 1 / 4) :
    Summable (fun n : ℕ => ‖centralHarmSeries n‖ * q ^ n) := by
  have h4q : ‖(4 : ℝ) * q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul]
    norm_num
    rw [abs_of_nonneg hq0]
    linarith
  have hgeo : Summable (fun n : ℕ => (n : ℝ) * ((4 : ℝ) * q) ^ n) := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := (4 : ℝ) * q) h4q
    exact h.summable
  apply Summable.of_nonneg_of_le (f := fun n : ℕ => (n : ℝ) * ((4 : ℝ) * q) ^ n)
  · intro n
    positivity
  · intro n
    rw [centralHarmSeries, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    have hcb : ((Nat.centralBinom n : ℝ)) ≤ (4 ^ n : ℝ) := by
      exact_mod_cast Nat.centralBinom_le_four_pow n
    have hcb_nn : (0:ℝ) ≤ (Nat.centralBinom n : ℝ) := by positivity
    have hH_nn := harmonic_nonnegR n
    have hH_le := harmonic_leR n
    rw [abs_of_nonneg (mul_nonneg hcb_nn hH_nn)]
    calc (Nat.centralBinom n : ℝ) * ((harmonic n : ℚ) : ℝ) * q ^ n
        ≤ (4 ^ n : ℝ) * (n : ℝ) * q ^ n := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq0 n)
          exact mul_le_mul hcb hH_le hH_nn (by positivity)
      _ = (n : ℝ) * ((4 : ℝ) * q) ^ n := by ring
  · exact hgeo

-- Bound the radius from below by an intermediate q with |y| < q < 1/4.
private lemma mem_radius_of_abs_lt {y : ℝ} (hy : |y| < 1 / 4) :
    y ∈ Metric.eball (0 : ℝ) centralHarmSeries.radius := by
  obtain ⟨q, hyq, hq⟩ := exists_between hy
  have hq0 := (abs_nonneg y).trans_lt hyq
  let r : NNReal := ⟨q, hq0.le⟩
  have hrad := centralHarmSeries.le_radius_of_summable_norm (r := r)
    (summable_centralHarm_bound q hq0.le hq)
  apply Metric.eball_subset_eball hrad
  rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs,
    ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff hq0).mpr hyq

private lemma radius_pos : 0 < centralHarmSeries.radius := by
  simpa [Metric.mem_eball] using mem_radius_of_abs_lt (y := 0) (by norm_num)

-- Helper: F(y) = ∑ centralBinom(n) H_n y^n as the sum of the scalar power series.
private lemma hasSum_F (y : ℝ) (hy : |y| < 1 / 4) :
    HasSum (fun n : ℕ => (Nat.centralBinom n : ℝ) * ((harmonic n : ℚ) : ℝ) * y ^ n)
      (centralHarmSeries.sum y) := by
  refine (centralHarmSeries.hasSum (mem_radius_of_abs_lt hy)).congr_fun fun n => ?_
  rw [centralHarmSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

-- Helper: y * F'(y) as an explicit HasSum, from the termwise-differentiated series.
private lemma hasSum_yF' (y : ℝ) (hy : |y| < 1 / 4) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) *
        ((Nat.centralBinom (n+1) : ℝ) * ((harmonic (n+1) : ℚ) : ℝ)) * y ^ (n + 1))
      (y * deriv centralHarmSeries.sum y) := by
  have hsum := (centralHarmSeries.hasFPowerSeriesOnBall radius_pos).fderiv.hasSum
    (mem_radius_of_abs_lt hy)
  rw [zero_add] at hsum
  have hmap := ((ContinuousLinearMap.apply ℝ ℝ) y).hasSum hsum
  simp only [ContinuousLinearMap.apply_apply, fderiv_eq_smul_deriv, smul_eq_mul] at hmap
  refine hmap.congr_fun fun n => ?_
  rw [FormalMultilinearSeries.derivSeries_apply_diag, centralHarmSeries,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

-- Helper: the linear ODE in multiplied form, by comparing HasSum expressions.
private lemma ode_mul (y F E G : ℝ)
    (hF : HasSum (fun n : ℕ => (Nat.centralBinom n : ℝ) * ((harmonic n : ℚ) : ℝ) * y ^ n) F)
    (hE : HasSum (fun n : ℕ => ((n : ℝ) + 1) *
      ((Nat.centralBinom (n+1) : ℝ) * ((harmonic (n+1) : ℚ) : ℝ)) * y ^ (n + 1)) E)
    (hG : HasSum (fun n : ℕ => (Nat.centralBinom n : ℝ) * y ^ n) G) :
    E - 4 * (y * E) - 2 * (y * F) = G - 1 := by
  have h_yE : HasSum (fun n : ℕ => (n : ℝ) *
      ((Nat.centralBinom n : ℝ) * ((harmonic n : ℚ) : ℝ)) * y ^ (n + 1)) (y * E) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one]
    refine (hE.mul_left y).congr_fun fun n => ?_
    ring
  have h_yF : HasSum (fun n : ℕ => (Nat.centralBinom n : ℝ) * ((harmonic n : ℚ) : ℝ) * y ^ (n + 1))
      (y * F) := by
    refine (hF.mul_left y).congr_fun fun n => ?_
    ring
  have h_G1 : HasSum (fun n : ℕ => (Nat.centralBinom (n + 1) : ℝ) * y ^ (n + 1)) (G - 1) := by
    simpa [Nat.centralBinom_zero] using (hasSum_nat_add_iff' 1).mpr hG
  exact ((hE.sub (h_yE.mul_left 4)).sub (h_yF.mul_left 2)).unique
    (h_G1.congr_fun fun n => ode_term n y)

-- Helper: the ODE in divided form for y ≠ 0.
private lemma ode_div (y : ℝ) (hy : |y| < 1 / 4) (hy0 : y ≠ 0) :
    (1 - 4 * y) * deriv centralHarmSeries.sum y - 2 * centralHarmSeries.sum y
      = 4 / (Real.sqrt (1 - 4 * y) * (1 + Real.sqrt (1 - 4 * y))) := by
  have hode := ode_mul y _ _ _ (hasSum_F y hy) (hasSum_yF' y hy) (hasSum_centralBinom y hy)
  have hpos := one_sub_four_mul_pos hy
  have hs_pos := Real.sqrt_pos.mpr hpos
  calc
    _ = (1 / Real.sqrt (1 - 4 * y) - 1) / y := by
      rw [eq_div_iff hy0]
      linear_combination hode
    _ = _ := by
      field_simp
      nlinarith [Real.sq_sqrt hpos.le]

-- The constant and linear coefficients give the initial values of F and F'.
private lemma F_zero : centralHarmSeries.sum 0 = 0 := by
  rw [centralHarmSeries, ← FormalMultilinearSeries.ofScalarsSum,
    FormalMultilinearSeries.ofScalarsSum_zero]
  simp

private lemma F_deriv_zero : deriv centralHarmSeries.sum 0 = 2 := by
  rw [(centralHarmSeries.hasFPowerSeriesOnBall radius_pos).hasFPowerSeriesAt.deriv,
    centralHarmSeries, FormalMultilinearSeries.ofScalars_apply_eq]
  norm_num [show Nat.centralBinom 1 = 2 from rfl]

/-- Let `F(t) = ∑ C(2n, n) H_n t^n` and
`D(t) = √(1 - 4t) F(t) - 2 log ((1 + √(1 - 4t)) / (2 √(1 - 4t)))`. If `0 < 1 - 4y` and `y` lies in
the disk of convergence of `F`, then `D` has derivative
`((1 - 4y) F'(y) - 2 F(y) - 4 / (√(1 - 4y) (1 + √(1 - 4y)))) / √(1 - 4y)` at `y`. -/
private lemma D_hasDerivAt (y : ℝ) (hpos : 0 < 1 - 4 * y)
    (hmem : y ∈ Metric.eball (0 : ℝ) centralHarmSeries.radius) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 - 4 * t) * centralHarmSeries.sum t
        - 2 * Real.log ((1 + Real.sqrt (1 - 4 * t)) / (2 * Real.sqrt (1 - 4 * t))))
      (((1 - 4 * y) * deriv centralHarmSeries.sum y - 2 * centralHarmSeries.sum y
        - 4 / (Real.sqrt (1 - 4 * y) * (1 + Real.sqrt (1 - 4 * y))))
        / Real.sqrt (1 - 4 * y)) y := by
  have hs_pos := Real.sqrt_pos.mpr hpos
  have h1s_ne : 1 + Real.sqrt (1 - 4 * y) ≠ 0 := by positivity
  have h2s_ne : 2 * Real.sqrt (1 - 4 * y) ≠ 0 := by positivity
  have hF := (centralHarmSeries.analyticOnNhd y hmem).differentiableAt.hasDerivAt
  have hinner : HasDerivAt (fun t : ℝ => 1 - 4 * t) (-4) y := by
    simpa using ((hasDerivAt_id' y).const_mul 4).const_sub 1
  have hs := hinner.sqrt hpos.ne'
  have hdiv := (hs.const_add 1).fun_div (hs.const_mul 2) h2s_ne
  have hlog := hdiv.log (div_ne_zero h1s_ne h2s_ne)
  refine ((hs.mul hF).sub (hlog.const_mul 2)).congr_deriv ?_
  field_simp
  linear_combination (2 * Real.sqrt (1 - 4 * y) * (1 + Real.sqrt (1 - 4 * y))
    * deriv centralHarmSeries.sum y) * Real.sq_sqrt hpos.le

/--
**Central binomial–harmonic generating function.** Let $H_n = \sum_{k=1}^{n} 1/k$ be the $n$th
harmonic number. For every real number $x$ with $|x| < 1/4$, the series
$\sum_{n=1}^{\infty} \binom{2n}{n} H_n x^n$ converges unconditionally, with sum
$$
\sum_{n=1}^{\infty} \binom{2n}{n} H_n x^n =
\frac{2}{\sqrt{1-4x}} \log \frac{1 + \sqrt{1-4x}}{2\sqrt{1-4x}}.
$$

Proves `Wanted` entry `hasSum_centralBinomial_harmonic`.

Source: Hongwei Chen, "Interesting Series Associated with Central Binomial
Coefficients, Catalan Numbers and Harmonic Numbers," Journal of Integer Sequences
19 (2016), Article 16.1.5, Theorem (label eq:h_gf), lines 147–151,
https://cs.uwaterloo.ca/journals/JIS/VOL19/Chen/chen21.tex.
-/
theorem hasSum_centralBinomial_harmonic (x : ℝ) (hx : |x| < 1 / 4) :
  HasSum
    (fun n : ℕ => (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) * (harmonic (n + 1) : ℝ) *
      x ^ (n + 1))
    (2 / Real.sqrt (1 - 4 * x) *
      Real.log ((1 + Real.sqrt (1 - 4 * x)) / (2 * Real.sqrt (1 - 4 * x)))) := by
  let D (t : ℝ) := Real.sqrt (1 - 4 * t) * centralHarmSeries.sum t
    - 2 * Real.log ((1 + Real.sqrt (1 - 4 * t)) / (2 * Real.sqrt (1 - 4 * t)))
  have hD : ∀ y ∈ Set.Ioo (-(1 / 4)) (1 / 4), HasDerivAt D 0 y := by
    intro y hy
    have hy' : |y| < 1 / 4 := abs_lt.mpr hy
    refine (D_hasDerivAt y (one_sub_four_mul_pos hy') (mem_radius_of_abs_lt hy')).congr_deriv ?_
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [F_zero, F_deriv_zero]
      norm_num
    · rw [ode_div y hy' hy0, sub_self, zero_div]
  have hconst : D x = D 0 :=
    IsOpen.is_const_of_deriv_eq_zero (f := D) isOpen_Ioo isPreconnected_Ioo
      (fun y hy => (hD y hy).differentiableAt.differentiableWithinAt)
      (fun _ hy => (hD _ hy).deriv) (Set.mem_Ioo.mpr (abs_lt.mp hx)) (by norm_num)
  have hD0 : D 0 = 0 := by norm_num [D, F_zero]
  have hclosed : centralHarmSeries.sum x = 2 / Real.sqrt (1 - 4 * x) *
      Real.log ((1 + Real.sqrt (1 - 4 * x)) / (2 * Real.sqrt (1 - 4 * x))) := by
    rw [div_mul_eq_mul_div, eq_div_iff (Real.sqrt_pos.mpr (one_sub_four_mul_pos hx)).ne', mul_comm]
    exact sub_eq_zero.mp (hconst.trans hD0)
  simpa [hclosed, Nat.centralBinom_eq_two_mul_choose] using
    (hasSum_nat_add_iff' 1).mpr (hasSum_F x hx)

end MetaMathlibExt
end
