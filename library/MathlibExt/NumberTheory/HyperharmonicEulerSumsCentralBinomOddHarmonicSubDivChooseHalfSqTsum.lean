/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Binomial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import MathlibExt.NumberTheory.HyperharmonicEulerSums
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.CatalanOddMultipleHarmonicDivTsum
import MathlibExt.NumberTheory.CentralBinomialBetaPartialFractions


/-!
# Odd harmonic central binomial sums with reciprocal binomial weights

The main theorem evaluates the sum with numerator `oddMultipleHarmonic 1 n -
oddMultipleHarmonic 1 m`, for positive natural numbers `m`. Differentiation of a
parameterized beta series evaluates its odd harmonic factors. Partial fractions
then handle the reciprocal binomial weight.

## References

* Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
  INTEGERS 26 (2026), Article A81, Corollary 9, second identity.
-/

namespace MetaMathlibExt

open Finset Filter MeasureTheory Set
open scoped Topology

/-- For real `r` and natural `n`, the multichoose coefficient is the product of the
`n` consecutive factors starting at `r`, divided by `n!`. -/
public lemma multichoose_product (r : ℝ) (n : ℕ) :
    Ring.multichoose r n = (∏ i ∈ range n, (r + i)) / n.factorial := by
  have hprod : (ascPochhammer ℕ n).smeval r = ∏ i ∈ range n, (r + i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_right, Polynomial.smeval_mul, ih, prod_range_succ]
      simp [Polynomial.smeval_add, Polynomial.smeval_X, Polynomial.smeval_natCast]
  apply (eq_div_iff (by positivity : (n.factorial : ℝ) ≠ 0)).mpr
  rw [mul_comm, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer, hprod]

/-- For nonnegative real `r`, every multichoose coefficient of `r` is nonnegative. -/
public lemma multichoose_nonnegative (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ Ring.multichoose r n := by
  rw [multichoose_product]
  exact div_nonneg (prod_nonneg fun i _ => add_nonneg hr (Nat.cast_nonneg i)) (by positivity)

private lemma multichoose_mono (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) (n : ℕ) :
    Ring.multichoose r n ≤ Ring.multichoose s n := by
  rw [multichoose_product, multichoose_product]
  apply div_le_div_of_nonneg_right _ (by positivity)
  gcongr
private lemma multichoose_derivative (r : ℝ) (hr : 0 < r) (n : ℕ) :
    HasDerivAt (fun s : ℝ => Ring.multichoose s n)
      (Ring.multichoose r n * ∑ i ∈ range n, (r + i)⁻¹) r := by
  have hd : HasDerivAt (fun s : ℝ => ∏ i ∈ range n, (s + i))
      ((∏ i ∈ range n, (r + i)) * ∑ i ∈ range n, (r + i)⁻¹) r := by
    induction n with
    | zero => simpa using hasDerivAt_const r (1 : ℝ)
    | succ n ih =>
      simp_rw [prod_range_succ, sum_range_succ]
      have hn : r + (n : ℝ) ≠ 0 := by positivity
      convert ih.mul ((hasDerivAt_id' r).add_const (n : ℝ)) using 1
      field_simp
  simpa only [multichoose_product, ← mul_div_assoc, div_mul_eq_mul_div] using
    hd.div_const (n.factorial : ℝ)
private lemma multichoose_derivative_bound (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) (n : ℕ) :
    ε * (Ring.multichoose r n * ∑ i ∈ range n, (r + i)⁻¹) ≤
      Ring.multichoose (r + ε) n := by
  rw [multichoose_product, multichoose_product]
  have hprod (n : ℕ) :
      (∏ i ∈ range n, (r + i)) * (1 + ε * ∑ i ∈ range n, (r + i)⁻¹) ≤
        ∏ i ∈ range n, (r + ε + i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, prod_range_succ, sum_range_succ]
      have hn : 0 < r + (n : ℝ) := by positivity
      have hp : 0 ≤ ∏ i ∈ range n, (r + (i : ℝ)) :=
        prod_nonneg fun i _ => by positivity
      have hsum : 0 ≤ ∑ i ∈ range n, (r + (i : ℝ))⁻¹ :=
        sum_nonneg fun i _ => by positivity
      have hh := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ r + ε + n)
      calc
        _ ≤ ((∏ i ∈ range n, (r + i)) * (1 + ε * ∑ i ∈ range n, (r + i)⁻¹)) *
            (r + ε + n) := by
          field_simp
          simp only [one_div] at *
          nlinarith [mul_nonneg hsum (sq_nonneg ε)]
        _ ≤ _ := hh
  have hp : 0 ≤ ∏ i ∈ range n, (r + (i : ℝ)) := prod_nonneg fun i _ => by positivity
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mpr
  calc
    _ = ε * (∏ i ∈ range n, (r + i)) * ∑ i ∈ range n, (r + i)⁻¹ := by field_simp
    _ ≤ (∏ i ∈ range n, (r + i)) * (1 + ε * ∑ i ∈ range n, (r + i)⁻¹) := by nlinarith
    _ ≤ _ := hprod n

/-- The real beta function `B(a, b) = Γ(a) Γ(b) / Γ(a + b)` for real `a` and `b`,
with division by zero read as zero. -/
@[expose] public noncomputable def realBeta (a b : ℝ) : ℝ :=
  Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)

private lemma realBeta_cast (a b t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((t ^ (a - 1) * (1 - t) ^ (b - 1) : ℝ) : ℂ) =
      (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1) := by
  rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
  push_cast
  rfl
private lemma realBeta_integrable (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) (Ioo 0 1) := by
  have h := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ)) ha hb
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc] at h
  have he : (fun t : ℝ => (↑(t ^ (a - 1) * (1 - t) ^ (b - 1)) : ℂ)) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] (fun t : ℝ =>
        (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1)) :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono (realBeta_cast a b)
  simpa only [IntegrableOn, RCLike.re_eq_complex_re, Complex.ofReal_re] using (h.congr he.symm).re

/-- For positive real $a,b$, the integral of $t^{a-1}(1-t)^{b-1}$ over $(0,1)$ equals
$\Gamma(a)\Gamma(b)/\Gamma(a+b)$. -/
public lemma realBeta_integral (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) = realBeta a b := by
  apply Complex.ofReal_injective
  have h := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) ha hb
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    ← restrict_Ioo_eq_restrict_Ioc] at h
  have hcast : (∫ t in Ioo (0 : ℝ) 1, (↑(t ^ (a - 1) * (1 - t) ^ (b - 1)) : ℂ)) =
      ↑(∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1)) := integral_ofReal
  rw [← hcast, realBeta, Complex.ofReal_div, Complex.ofReal_mul,
    ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
    Complex.ofReal_add, ← h]
  exact setIntegral_congr_fun measurableSet_Ioo (realBeta_cast a b)

/-- For real `0 < r < 1` and `a > 0`, the series of multichoose coefficients of `r`
weighted by `1 / (n + a)` converges to the beta value `B(a, 1 - r)`. -/
public lemma multichoose_beta_hasSum (r a : ℝ) (hr : 0 < r) (hr1 : r < 1) (ha : 0 < a) :
    HasSum (fun n : ℕ => Ring.multichoose r n / ((n : ℝ) + a)) (realBeta a (1 - r)) := by
  let F (n : ℕ) (t : ℝ) := Ring.multichoose r n * t ^ (n + a - 1 : ℝ)
  have hterm (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
      F n t = t ^ (a - 1) * (Ring.multichoose r n * t ^ n) := by
    dsimp only [F]
    rw [show (n + a - 1 : ℝ) = (a - 1) + n by ring, Real.rpow_add ht.1, Real.rpow_natCast]
    ring
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      HasSum (fun n => F n t) (t ^ (a - 1) * (1 - t) ^ (-r)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have hmem : t ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]
      exact ENNReal.ofReal_lt_one.mpr ht.2
    have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero r).hasSum hmem
    rw [zero_add] at hs
    have hs' : HasSum (fun n : ℕ => Ring.multichoose r n * t ^ n) (1 / (1 - t) ^ r) := by
      apply hs.congr_fun
      intro n
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← Ring.multichoose_eq]
    simpa only [hterm t ht, Real.rpow_neg (sub_nonneg.mpr ht.2.le), one_div] using
      hs'.mul_left (t ^ (a - 1))
  have hi : Integrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (-r))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    change IntegrableOn (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (-r)) (Ioo 0 1)
    simpa only [sub_sub_cancel_left] using realBeta_integrable a (1 - r) ha (by linarith)
  have hs := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := F) (f := fun t => t ^ (a - 1) * (1 - t) ^ (-r)) F
    (fun n => (show Measurable (F n) by dsimp [F]; fun_prop).aestronglyMeasurable)
    (fun n => by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (multichoose_nonnegative r hr.le n)
        (Real.rpow_nonneg ht.1.le _))])
    (hpoint.mono fun _ h => h.summable)
    (hi.congr (hpoint.mono fun _ h => h.tsum_eq.symm)) hpoint
  rw [show (-r : ℝ) = (1 - r) - 1 by ring, realBeta_integral a (1 - r) ha (by linarith)] at hs
  refine hs.congr_fun fun n => ?_
  have hn : 0 < (n : ℝ) + a := by positivity
  simp only [F, MeasureTheory.integral_const_mul]
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : -1 < (n : ℝ) + a - 1)), sub_add_cancel,
    Real.one_rpow, Real.zero_rpow hn.ne', sub_zero, div_eq_mul_inv, one_div]

/-- For real $a$, the logarithmic derivative $\Gamma'(a)/\Gamma(a)$, with value zero
at the poles of the real Gamma function. -/
@[expose] public noncomputable def realPsi (a : ℝ) : ℝ := deriv Real.Gamma a / Real.Gamma a

/-- At positive real $a,b$, the derivative of $x\mapsto B(x,b)$ at $a$ is
$B(a,b)(\psi(a)-\psi(a+b))$, where $\psi=\Gamma'/\Gamma$. -/
public lemma realBeta_derivative (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun x => realBeta x b) (realBeta a b * (realPsi a - realPsi (a + b))) a := by
  have hGa := (Real.hasDerivAt_Gamma_of_pos ha).differentiableAt.hasDerivAt
  have hGab := ((Real.hasDerivAt_Gamma_of_pos (add_pos ha hb)).differentiableAt.hasDerivAt).comp
    a ((hasDerivAt_id' a).add_const b)
  have hne : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  convert (hGa.mul_const (Real.Gamma b)).div hGab hne using 1
  · rfl
  · dsimp [realBeta, realPsi]
    field_simp [hne, (Real.Gamma_pos_of_pos ha).ne']
private lemma multichoose_half_sq_tsum (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    (∑' n : ℕ, Ring.multichoose r n / ((n : ℝ) + 1 / 2) ^ 2) =
      -(realBeta (1 / 2) (1 - r) * (realPsi (1 / 2) - realPsi (1 / 2 + (1 - r)))) := by
  let g (n : ℕ) (a : ℝ) := Ring.multichoose r n / (n + a)
  let g' (n : ℕ) (a : ℝ) := -(Ring.multichoose r n / (n + a) ^ 2)
  have hu : Summable (fun n : ℕ => 16 * (1 / ((n : ℝ) + 1) ^ 2)) :=
    Real.summable_one_div_add_nat_succ_sq.mul_left _
  have hs : (1 / 2 : ℝ) ∈ Set.Ioi (1 / 4) := by norm_num
  have hbound (n : ℕ) (a : ℝ) (ha : a ∈ Set.Ioi (1 / 4)) :
      ‖g' n a‖ ≤ 16 * (1 / ((n : ℝ) + 1) ^ 2) := by
    have h0 : (n : ℝ) + 1 ≤ 4 * (n + a) := by
      have := Set.mem_Ioi.mp ha
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    have h1 : 0 < (n : ℝ) + a := by have := Set.mem_Ioi.mp ha; positivity
    dsimp only [g']
    rw [norm_neg, Real.norm_of_nonneg
      (div_nonneg (multichoose_nonnegative r hr.le n) (sq_nonneg _))]
    calc
      _ ≤ 1 / ((n : ℝ) + a) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        simpa only [Ring.multichoose_one] using multichoose_mono r 1 hr.le hr1.le n
      _ = 16 * (1 / (4 * ((n : ℝ) + a)) ^ 2) := by field_simp; ring
      _ ≤ 16 * (1 / ((n : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ (by positivity) h0 2)) (by norm_num)
  have hd : HasDerivAt (fun a => ∑' n, g n a) (∑' n, g' n (1 / 2)) (1 / 2) := by
    refine hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') hu isOpen_Ioi
      isPreconnected_Ioi ?_ hbound hs
      (multichoose_beta_hasSum r (1 / 2) hr hr1 (by norm_num)).summable hs
    intro n a ha
    have hna : (n : ℝ) + a ≠ 0 := by have := Set.mem_Ioi.mp ha; positivity
    simpa [g, g', neg_div] using (hasDerivAt_const a (Ring.multichoose r n)).fun_div
      ((hasDerivAt_id' a).const_add (n : ℝ)) hna
  have he : (fun a => ∑' n, g n a) =ᶠ[𝓝 (1 / 2 : ℝ)] (fun a => realBeta a (1 - r)) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with a ha
    exact (multichoose_beta_hasSum r a hr hr1 ha).tsum_eq
  have hv := (hd.congr_of_eventuallyEq he.symm).unique
    (realBeta_derivative (1 / 2) (1 - r) (by norm_num) (by linarith))
  simpa only [g', tsum_neg, neg_eq_iff_eq_neg] using hv

/-- For positive real $a$, the complex digamma function at $a$ equals the real
logarithmic derivative of Gamma at $a$, viewed in $\mathbb C$. -/
public lemma realPsi_complex (a : ℝ) (ha : 0 < a) :
    Complex.digamma (a : ℂ) = (realPsi a : ℂ) :=
  Complex.digamma_ofReal_of_pos a ha
private lemma realPsi_differentiable (a : ℝ) (ha : 0 < a) :
    DifferentiableAt ℝ realPsi a := by
  have hnon : ∀ n : ℕ, (a : ℂ) ≠ -(n : ℂ) := by
    intro n h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h'
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd := (Complex.analyticAt_digamma (a : ℂ) hnon).differentiableAt.hasDerivAt.real_of_complex
  have he : (fun t : ℝ => (Complex.digamma (t : ℂ)).re) =ᶠ[𝓝 a] realPsi := by
    filter_upwards [Ioi_mem_nhds ha] with t ht
    rw [realPsi_complex t ht, Complex.ofReal_re]
  exact (hd.congr_of_eventuallyEq he.symm).differentiableAt
private lemma realPsi_succ (a : ℝ) (ha : 0 < a) :
    realPsi (a + 1) = realPsi a + a⁻¹ := by
  rw [← one_div]
  exact Real.deriv_Gamma_div_Gamma_add_one a ha
private lemma realPsi_one_derivative : HasDerivAt realPsi (Real.pi ^ 2 / 6) 1 := by
  have hdiff := realPsi_differentiable 2 (by norm_num)
  have he : realPsi =ᶠ[𝓝 (2 : ℝ)] (deriv (fun x => Real.log (Real.Gamma x))) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)] with t ht
    exact (Real.deriv_log_Gamma t ht).symm
  have hv : deriv realPsi 2 = ∑' n : ℕ, 1 / (1 + (n : ℝ) + 1) ^ 2 := by
    rw [he.deriv_eq]
    simpa only [one_add_one_eq_two] using Real.deriv_deriv_log_Gamma_add_one 1 one_pos
  have hs := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
  have hv' : (∑' n : ℕ, 1 / (1 + (n : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
    convert hs.tsum_eq using 1
    · apply tsum_congr
      intro n
      push_cast
      congr 2
      ring
    · norm_num [sum_range_succ]
  have hd2 := hdiff.hasDerivAt
  rw [hv, hv'] at hd2
  have hd2' : HasDerivAt realPsi (Real.pi ^ 2 / 6 - 1) ((1 : ℝ) + 1) := by
    rw [one_add_one_eq_two]
    exact hd2
  have hd := hd2'.comp (h := fun t : ℝ => t + 1) 1 ((hasDerivAt_id' (1 : ℝ)).add_const 1)
  have hi := (hasDerivAt_id' (1 : ℝ)).inv (by norm_num : (1 : ℝ) ≠ 0)
  have he' : (fun x : ℝ => realPsi (x + 1) - x⁻¹) =ᶠ[𝓝 (1 : ℝ)] realPsi := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [realPsi_succ t ht]
    ring
  convert ((hd.sub hi).congr_of_eventuallyEq he'.symm) using 1
  norm_num
private lemma realPsi_half_sub_one : realPsi (1 / 2) - realPsi 1 = -2 * Real.log 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, ← realPsi_complex (1 / 2) (by norm_num),
    ← realPsi_complex 1 one_pos]
  norm_num [Complex.digamma_one_half, Complex.digamma_one]
private lemma realBeta_half_half : realBeta (1 / 2) (1 / 2) = Real.pi := by
  norm_num [realBeta, Real.Gamma_one_half_eq, ← pow_two, Real.sq_sqrt Real.pi_pos.le]
private lemma realBeta_derivative_right (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun x => realBeta a x) (realBeta a b * (realPsi b - realPsi (a + b))) b := by
  have hGb := (Real.hasDerivAt_Gamma_of_pos hb).differentiableAt.hasDerivAt
  have hGab := ((Real.hasDerivAt_Gamma_of_pos (add_pos ha hb)).differentiableAt.hasDerivAt).comp
    b ((hasDerivAt_id' b).const_add a)
  have hne : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  convert (hGb.const_mul (Real.Gamma a)).div hGab hne using 1
  · rfl
  · dsimp [realBeta, realPsi]
    field_simp [hne, (Real.Gamma_pos_of_pos hb).ne']
private lemma coefficient_derivative_bound (n : ℕ) (r : ℝ) (hr : r ∈ Ioo (3 / 8 : ℝ) (5 / 8)) :
    ‖Ring.multichoose r n * ∑ i ∈ range n, (r + i)⁻¹‖ ≤ 8 * Ring.multichoose (3 / 4 : ℝ) n := by
  have hr0 : 0 < r := lt_trans (by norm_num) hr.1
  have hn : 0 ≤ Ring.multichoose r n * ∑ i ∈ range n, (r + i)⁻¹ :=
    mul_nonneg (multichoose_nonnegative r hr0.le n) (sum_nonneg fun i _ => by positivity)
  rw [Real.norm_of_nonneg hn]
  have h := multichoose_derivative_bound r (1 / 8) hr0 (by norm_num) n
  have h' := multichoose_mono (r + 1 / 8) (3 / 4) (by positivity) (by linarith [hr.2]) n
  linarith
private lemma base_odd_multichoose_hasSum :
    HasSum (fun n : ℕ => Ring.multichoose (1 / 2 : ℝ) n *
      (∑ i ∈ range n, ((1 / 2 : ℝ) + i)⁻¹) / ((n : ℝ) + 1 / 2) ^ 2)
      (Real.pi * (4 * Real.log 2 ^ 2 - Real.pi ^ 2 / 6)) := by
  let g (n : ℕ) (r : ℝ) := Ring.multichoose r n / ((n : ℝ) + 1 / 2) ^ 2
  let g' (n : ℕ) (r : ℝ) := (Ring.multichoose r n * ∑ i ∈ range n, (r + i)⁻¹) /
    ((n : ℝ) + 1 / 2) ^ 2
  have hu0 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1 / 2) ^ 2) := by
    simpa only [Real.rpow_two, sq_abs] using
      (Real.summable_one_div_nat_add_rpow (1 / 2) 2).mpr (by norm_num)
  have hu := hu0.mul_left 8
  have hs : (1 / 2 : ℝ) ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by constructor <;> norm_num
  have hbound (n : ℕ) (r : ℝ) (hr : r ∈ Ioo (3 / 8 : ℝ) (5 / 8)) :
      ‖g' n r‖ ≤ 8 * (1 / ((n : ℝ) + 1 / 2) ^ 2) := by
    dsimp only [g']
    rw [norm_div, Real.norm_of_nonneg (sq_nonneg _)]
    have h := coefficient_derivative_bound n r hr
    have h' := multichoose_mono (3 / 4 : ℝ) 1 (by norm_num) (by norm_num) n
    rw [Ring.multichoose_one] at h'
    calc
      _ ≤ 8 * Ring.multichoose (3 / 4 : ℝ) n / ((n : ℝ) + 1 / 2) ^ 2 :=
        div_le_div_of_nonneg_right h (sq_nonneg _)
      _ ≤ 8 / ((n : ℝ) + 1 / 2) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := by ring
  have hg : Summable (fun n : ℕ => g n (1 / 2)) := by
    apply hu0.of_norm_bounded
    intro n
    dsimp only [g]
    rw [norm_div, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (multichoose_nonnegative (1 / 2) (by norm_num) n)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    simpa only [Ring.multichoose_one] using
      multichoose_mono (1 / 2 : ℝ) 1 (by norm_num) (by norm_num) n
  have hd : HasDerivAt (fun r => ∑' n, g n r) (∑' n, g' n (1 / 2)) (1 / 2) := by
    refine hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') hu isOpen_Ioo
      isPreconnected_Ioo ?_ hbound hs hg hs
    intro n r hr
    exact (multichoose_derivative r (lt_trans (by norm_num) hr.1) n).div_const _
  have he : (fun r => ∑' n, g n r) =ᶠ[𝓝 (1 / 2 : ℝ)] (fun r =>
      -(realBeta (1 / 2) (1 - r) * (realPsi (1 / 2) - realPsi (1 / 2 + (1 - r))))) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    exact multichoose_half_sq_tsum r hr.1 hr.2
  have hB := (realBeta_derivative_right (1 / 2) (1 - 1 / 2) (by norm_num) (by norm_num)).comp
    (1 / 2) ((hasDerivAt_const (1 / 2 : ℝ) 1).sub (hasDerivAt_id' (1 / 2 : ℝ)))
  have hψ : HasDerivAt realPsi (Real.pi ^ 2 / 6) ((1 / 2 : ℝ) + (1 - 1 / 2)) := by
    convert realPsi_one_derivative using 1
    norm_num
  have hψ' := hψ.comp (1 / 2) (((hasDerivAt_const (1 / 2 : ℝ) 1).sub
    (hasDerivAt_id' (1 / 2 : ℝ))).const_add (1 / 2))
  have hD := (hasDerivAt_const (1 / 2 : ℝ) (realPsi (1 / 2))).sub hψ'
  have hBD := (hB.mul hD).neg
  dsimp only [Function.comp_def, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply] at hBD
  norm_num only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hBD
  rw [realBeta_half_half, realPsi_half_sub_one] at hBD
  have hv := (hd.congr_of_eventuallyEq he.symm).unique hBD
  have hsum : Summable (fun n => g' n (1 / 2)) := hu.of_norm_bounded (fun n => hbound n _ hs)
  have hval : (∑' n, g' n (1 / 2)) = Real.pi * (4 * Real.log 2 ^ 2 - Real.pi ^ 2 / 6) := by
    rw [hv]
    ring
  simpa only [g', hval] using hsum.hasSum

/-- For real $r$ and natural $n$, the multichoose coefficient $\binom{r+n-1}{n}$ viewed
in $\mathbb C$ equals the generalized hyperharmonic number $H_n^{[r]}(0)$. -/
public lemma multichoose_eq_hyperharmonic (r : ℝ) (n : ℕ) :
    ((Ring.multichoose r n : ℝ) : ℂ) = generalizedHyperharmonic n 0 (r : ℂ) := by
  rw [multichoose_product, generalizedHyperharmonic]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero,
    show (range n).powersetCard n = {range n} by simpa using powersetCard_self (range n),
    Finset.sum_singleton]
  push_cast
  rfl

/-- For positive real $a,b$, the derivative at $a$ of $t \mapsto B(t,b)$, viewed in
$\mathbb C$, is $B(a,b)(\psi(a)-\psi(a+b))$, where $\psi$ is the digamma function. -/
public lemma hasDerivAt_realBeta_ofReal (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun t : ℝ => (realBeta t b : ℂ))
      (realBeta a b * (Complex.digamma a - Complex.digamma ↑(a + b))) a := by
  rw [realPsi_complex a ha, realPsi_complex (a + b) (add_pos ha hb)]
  simpa only [Complex.ofReal_mul, Complex.ofReal_sub] using
    (realBeta_derivative a b ha hb).ofReal_comp

/-- For real $0 < x < 1$ and $y > 0$ the depth-zero hyperharmonic series
$\sum_{n\ge 0} H_n^{[1-x]}(0)/(n+y)$ converges to $B(x,y)$. -/
public lemma hasSum_generalizedHyperharmonic_zero_beta (x y : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : 0 < y) :
    HasSum (fun n : ℕ => generalizedHyperharmonic n 0 (1 - (x : ℂ)) / (n + (y : ℂ)))
      (realBeta x y : ℂ) := by
  have hs := Complex.hasSum_ofReal.mpr
    (multichoose_beta_hasSum (1 - x) y (sub_pos.mpr hx.2) (sub_lt_self _ hx.1) hy)
  rw [sub_sub_cancel, show realBeta y x = realBeta x y by
    unfold realBeta; rw [mul_comm, add_comm]] at hs
  simpa only [Complex.ofReal_div, multichoose_eq_hyperharmonic, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_natCast] using hs

/-- At `r = 1/2` the `n`-th multichoose coefficient is the central binomial coefficient
`(2n choose n)` divided by `4^n`. -/
public lemma multichoose_half (n : ℕ) :
    Ring.multichoose (1 / 2 : ℝ) n = ((2 * n).choose n : ℝ) / 4 ^ n := by
  apply Complex.ofReal_injective
  rw [multichoose_eq_hyperharmonic]
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [generalizedHyperharmonic_half_eq, oddMultipleHarmonic_zero]
  push_cast
  ring

private lemma odd_one_range (n : ℕ) :
    oddMultipleHarmonic 1 n = ∑ i ∈ range n, ((1 / 2 : ℝ) + i)⁻¹ := by
  rw [oddMultipleHarmonic, powersetCard_one, sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
  rw [← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Nat.cast_add, Nat.cast_one]
  apply sum_congr rfl
  intro i _
  congr 1
  ring
private lemma central_odd_half_sq_hasSum :
    HasSum (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic 1 n /
      (4 ^ n * ((n : ℝ) + 1 / 2) ^ 2))
      (Real.pi * (4 * Real.log 2 ^ 2 - Real.pi ^ 2 / 6)) := by
  refine base_odd_multichoose_hasSum.congr_fun fun n => ?_
  rw [multichoose_half, ← odd_one_range]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
private lemma central_odd_div_hasSum (a : ℝ) (ha : 0 < a) :
    HasSum (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic 1 n /
      (4 ^ n * ((n : ℝ) + a)))
      (realBeta a (1 / 2) * (realPsi (a + 1 / 2) - realPsi (1 / 2))) := by
  let g (n : ℕ) (r : ℝ) := Ring.multichoose r n / ((n : ℝ) + a)
  let g' (n : ℕ) (r : ℝ) := (Ring.multichoose r n * ∑ i ∈ range n, (r + i)⁻¹) /
    ((n : ℝ) + a)
  have hu := (multichoose_beta_hasSum (3 / 4) a (by norm_num) (by norm_num) ha).summable.mul_left 8
  have hs : (1 / 2 : ℝ) ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by constructor <;> norm_num
  have hbound (n : ℕ) (r : ℝ) (hr : r ∈ Ioo (3 / 8 : ℝ) (5 / 8)) :
      ‖g' n r‖ ≤ 8 * (Ring.multichoose (3 / 4 : ℝ) n / ((n : ℝ) + a)) := by
    dsimp only [g']
    rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + a), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (coefficient_derivative_bound n r hr) (by positivity)
  have hd : HasDerivAt (fun r => ∑' n, g n r) (∑' n, g' n (1 / 2)) (1 / 2) := by
    refine hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') hu isOpen_Ioo
      isPreconnected_Ioo ?_ hbound hs
      (multichoose_beta_hasSum (1 / 2) a (by norm_num) (by norm_num) ha).summable hs
    intro n r hr
    exact (multichoose_derivative r (lt_trans (by norm_num) hr.1) n).div_const _
  have he : (fun r => ∑' n, g n r) =ᶠ[𝓝 (1 / 2 : ℝ)] (fun r => realBeta a (1 - r)) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    exact (multichoose_beta_hasSum r a hr.1 hr.2 ha).tsum_eq
  have hB := (realBeta_derivative_right a (1 - 1 / 2) ha (by norm_num)).comp
    (1 / 2) ((hasDerivAt_const (1 / 2 : ℝ) 1).sub (hasDerivAt_id' (1 / 2 : ℝ)))
  norm_num only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hB
  have hv := (hd.congr_of_eventuallyEq he.symm).unique hB
  have hsum : Summable (fun n => g' n (1 / 2)) := hu.of_norm_bounded (fun n => hbound n _ hs)
  have hval : (∑' n, g' n (1 / 2)) = realBeta a (1 / 2) *
      (realPsi (a + 1 / 2) - realPsi (1 / 2)) := by
    rw [hv]
    ring
  have hsval := hsum.hasSum
  rw [hval] at hsval
  refine hsval.congr_fun fun n => ?_
  dsimp only [g']
  rw [multichoose_half, ← odd_one_range]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
private noncomputable def reciprocalWeight (m : ℕ) (x : ℝ) : ℝ :=
  (Ring.multichoose (x + 1) m)⁻¹
private lemma reciprocalWeight_nat (m n : ℕ) :
    reciprocalWeight m (n : ℝ) = ((n + m).choose m : ℝ)⁻¹ := by
  rw [reciprocalWeight, Ring.multichoose_eq]
  have harg : (n : ℝ) + 1 + (m : ℝ) - 1 = ((n + m : ℕ) : ℝ) := by push_cast; ring
  rw [harg, Ring.choose_natCast]
private lemma reciprocalWeight_half (m : ℕ) :
    reciprocalWeight m (-1 / 2) = 4 ^ m / ((2 * m).choose m : ℝ) := by
  rw [reciprocalWeight, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    multichoose_half, inv_div]
private lemma realBeta_nat_half (q : ℕ) (hq : 0 < q) :
    realBeta q (1 / 2) = 4 ^ q / ((q : ℝ) * ((2 * q).choose q : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hk : 0 < (k.succ : ℂ).re := by exact_mod_cast k.succ_pos
  have hh : 0 < (1 / 2 : ℂ).re := by norm_num
  have hval := Complex.betaIntegral_eq_Gamma_mul_div (k.succ : ℂ) (1 / 2) hk hh
  rw [← Complex.betaIntegral_symm (k.succ : ℂ) (1 / 2), Nat.cast_succ,
    Complex.betaIntegral_eval_nat_add_one_right hh] at hval
  have heq : realBeta (k.succ : ℝ) (1 / 2) = reciprocalWeight k.succ (-1 / 2) / (k.succ : ℝ) := by
    apply Complex.ofReal_injective
    rw [realBeta, reciprocalWeight, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      multichoose_product, inv_div, Complex.ofReal_div, Complex.ofReal_mul,
      ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
    push_cast
    rw [← hval, Nat.factorial_succ]
    push_cast
    field_simp [(by exact_mod_cast k.succ_ne_zero : (k : ℂ) + 1 ≠ 0)]
  rw [heq, reciprocalWeight_half]
  ring
private lemma realPsi_nat_half (q : ℕ) :
    realPsi ((q : ℝ) + 1 / 2) - realPsi (1 / 2) = oddMultipleHarmonic 1 q := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, ← realPsi_complex ((q : ℝ) + 1 / 2) (by positivity),
    ← realPsi_complex (1 / 2) (by norm_num), odd_one_range]
  push_cast
  have hhalf : ∀ n : ℕ, (1 / 2 : ℂ) ≠ -(n : ℂ) := by
    intro n h
    have h' := congrArg Complex.re h
    norm_num at h'
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [add_comm (q : ℂ), Complex.digamma_apply_add_nat hhalf]
  ring
private lemma reciprocalWeight_div_sq (m : ℕ) (hm : 0 < m) (x : ℝ) (hx : 0 ≤ x) :
    reciprocalWeight m x / (x + 1 / 2) ^ 2 =
      reciprocalWeight m (-1 / 2) / (x + 1 / 2) ^ 2 -
        reciprocalWeight m (-1 / 2) * oddMultipleHarmonic 1 m / (x + 1 / 2) +
      ∑ q ∈ Finset.Icc 1 m,
        -((-1 : ℝ) ^ q * (m.choose q : ℝ) * q) / ((q : ℝ) - 1 / 2) ^ 2 / (x + q) := by
  let c (q : ℕ) : ℝ := -((-1) ^ q * (m.choose q : ℝ) * q)
  have wprod (k : ℕ) (y : ℝ) : reciprocalWeight k y =
      k.factorial * ∏ i ∈ range k, (y + 1 + i)⁻¹ := by
    rw [reciprocalWeight, multichoose_product, inv_div, prod_inv_distrib]
    ring
  have alt (k : ℕ) (y : ℝ) (hy : 0 < y) :
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((-1) ^ i / (y + i)) =
        (k.factorial : ℝ) * ∏ i ∈ range (k + 1), (y + i)⁻¹ := by
    induction k generalizing y with
    | zero => simp [one_div]
    | succ k ih =>
      rw [Finset.sum_choose_succ_mul (fun i _ => (-1 : ℝ) ^ i / (y + i)) k, ih y hy]
      have hshift :
          ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((-1) ^ (i + 1) / (y + (↑(i + 1 : ℕ)))) =
            -(∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((-1) ^ i / (y + 1 + i))) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro i _
        push_cast
        rw [pow_succ]
        ring
      rw [hshift, ih (y + 1) (by positivity), Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      let W := ∏ i ∈ range (k + 2), (y + i)⁻¹
      have hleft : (∏ i ∈ range (k + 1), (y + i)⁻¹) = (y + (k : ℝ) + 1) * W := by
        have hn : (y + (k : ℝ) + 1) ≠ 0 := by positivity
        simp only [W, prod_range_succ (fun i : ℕ => (y + (i : ℝ))⁻¹) (k + 1), Nat.cast_add,
          Nat.cast_one, ← add_assoc]
        field_simp
      have hright : (∏ i ∈ range (k + 1), (y + 1 + i)⁻¹) = y * W := by
        simp only [W, prod_range_succ' (fun i : ℕ => (y + (i : ℝ))⁻¹) (k + 1), Nat.cast_add,
          Nat.cast_one, Nat.cast_zero, add_zero]
        rw [show (fun i : ℕ => (y + (i + 1 : ℝ))⁻¹) = (fun i : ℕ => (y + 1 + i)⁻¹) by
          funext i; congr 1; ring]
        field_simp
      rw [hleft, hright]
      change _ = _ * W
      ring
  have hpartial (y : ℝ) (hy : -1 < y) :
      reciprocalWeight m y = ∑ q ∈ Finset.Icc 1 m, c q / (y + q) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show Order.succ k.succ - 1 = k + 1 by rfl, wprod, Nat.factorial_succ, Nat.cast_mul,
      mul_assoc, ← alt k (y + 1) (by linarith), mul_sum]
    apply sum_congr rfl
    intro i _
    have hi : ((k : ℝ) + 1) * (k.choose i : ℝ) = ((k + 1).choose (i + 1) : ℝ) * (i + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq k i
    rw [show 1 + i = i + 1 by omega]
    dsimp only [c]
    rw [pow_succ]
    push_cast
    rw [show (y + ((i : ℝ) + 1)) = y + 1 + i by ring]
    linear_combination ((-1 : ℝ) ^ i / (y + 1 + i)) * hi
  have hwd : HasDerivAt (reciprocalWeight m)
      (-(reciprocalWeight m (-1 / 2) * oddMultipleHarmonic 1 m)) (-1 / 2) := by
    have hp := (multichoose_derivative ((-1 / 2 : ℝ) + 1) (by norm_num) m).comp
      (-1 / 2) ((hasDerivAt_id' (-1 / 2 : ℝ)).add_const 1)
    have hn : Ring.multichoose ((-1 / 2 : ℝ) + 1) m ≠ 0 := by
      rw [multichoose_product]
      apply ne_of_gt
      apply div_pos _ (by positivity)
      exact prod_pos fun i _ => by norm_num; positivity
    have hd := hp.inv hn
    norm_num only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hd
    rw [← odd_one_range] at hd
    have hn' : Ring.multichoose (1 / 2 : ℝ) m ≠ 0 := by
      simpa only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hn
    convert hd using 1
    · rfl
    · dsimp [reciprocalWeight]
      norm_num only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
      field_simp [hn']
    · norm_num
  have hcoeff : ∑ q ∈ Finset.Icc 1 m, c q / ((q : ℝ) - 1 / 2) ^ 2 =
      reciprocalWeight m (-1 / 2) * oddMultipleHarmonic 1 m := by
    have ht : HasDerivAt (fun y : ℝ => ∑ q ∈ Finset.Icc 1 m, c q / (y + q))
        (∑ q ∈ Finset.Icc 1 m, -(c q / ((q : ℝ) - 1 / 2) ^ 2)) (-1 / 2) := by
      apply HasDerivAt.fun_sum
      intro q hq
      have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
      have hne : (-1 / 2 : ℝ) + q ≠ 0 := by linarith
      have h := (hasDerivAt_const (-1 / 2 : ℝ) (c q)).fun_div
        ((hasDerivAt_id' (-1 / 2 : ℝ)).add_const (q : ℝ)) hne
      simpa [sub_eq_add_neg, add_comm, neg_div] using h
    have he : (fun y : ℝ => ∑ q ∈ Finset.Icc 1 m, c q / (y + q)) =ᶠ[𝓝 (-1 / 2 : ℝ)]
        reciprocalWeight m := by
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < -1 / 2 by norm_num)] with y hy
      exact (hpartial y hy).symm
    have h := (ht.congr_of_eventuallyEq he.symm).unique hwd
    simpa only [sum_neg_distrib, neg_inj] using h
  change _ = _ + ∑ q ∈ Finset.Icc 1 m, c q / ((q : ℝ) - 1 / 2) ^ 2 / (x + q)
  rw [← hcoeff, hpartial x (by linarith), hpartial (-1 / 2) (by norm_num)]
  simp only [sum_div, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
  have hqhalf : (q : ℝ) - 1 / 2 ≠ 0 := by linarith
  have hqadd : x + (q : ℝ) ≠ 0 := by linarith
  have hxhalf : x + 1 / 2 ≠ 0 := by linarith
  rw [show (-1 / 2 : ℝ) + q = q - 1 / 2 by ring]
  rw [show x + (q : ℝ) = (x + 1 / 2) + ((q : ℝ) - 1 / 2) by ring] at hqadd ⊢
  generalize x + 1 / 2 = u at hxhalf hqadd ⊢
  generalize (q : ℝ) - 1 / 2 = v at hqhalf hqadd ⊢
  field_simp
  ring

private lemma half_sq_summable (k : ℕ) :
    Summable (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
      (4 ^ n * ((n : ℝ) + 1 / 2) ^ 2)) := by
  have hs := (hyperharmonicEulerSum_duality k 1 (1 / 2) (1 / 2)
    (by norm_num) (by
      norm_num
      linarith [Nat.cast_nonneg (α := ℝ) k])).1
  have hfull : Summable (fun n : ℕ => generalizedHyperharmonic n k (1 / 2 : ℂ) /
      ((n : ℂ) + 1 / 2) ^ 2) := by
    apply (summable_nat_add_iff k).mp
    norm_num only [Nat.cast_one, show (1 : ℤ) + 1 = 2 by norm_num,
      show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num] at hs
    exact hs
  have hr := (Complex.hasSum_re hfull.hasSum).summable
  apply hr.congr
  intro n
  rw [generalizedHyperharmonic_half_eq]
  simp only [div_mul_eq_mul_div, div_div]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_pow,
    ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
private lemma weighted_half_sq_summable (k m : ℕ) :
    Summable (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
      (4 ^ n * ((n + m).choose m : ℝ) * ((n : ℝ) + 1 / 2) ^ 2)) := by
  apply (half_sq_summable k).norm.of_norm_bounded
  intro n
  have hc : (1 : ℝ) ≤ (n + m).choose m := by
    have h := Nat.choose_pos (Nat.le_add_left m n)
    exact_mod_cast h
  have hi : 0 ≤ (((n + m).choose m : ℝ))⁻¹ := by positivity
  have hi' : (((n + m).choose m : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  have he : ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
      (4 ^ n * ((n + m).choose m : ℝ) * ((n : ℝ) + 1 / 2) ^ 2) =
      (((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
        (4 ^ n * ((n : ℝ) + 1 / 2) ^ 2)) * (((n + m).choose m : ℝ))⁻¹ := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he, norm_mul, Real.norm_of_nonneg hi]
  exact mul_le_of_le_one_right (norm_nonneg _) hi'

@[expose] public section

open Real

/-- **Odd harmonic central binomial sum over $\binom{n+m}{m} (n + 1/2)^2$.** Let $m \ge 1$ be an
integer and write $O_j = O_j(1) = \sum_{i=1}^{j} 1/(i - 1/2)$ for the depth-one odd harmonic
number. Then
$$\sum_{n \ge 0} \frac{\binom{2n}{n} (O_n - O_m)}{4^n \binom{n+m}{m} (n + 1/2)^2} =
\frac{4^m \pi}{\binom{2m}{m}} \Bigl(\bigl(O_m - 2 \log 2\bigr)^2 - \frac{\pi^2}{6}\Bigr) +
\sum_{q=1}^{m} \frac{(-4)^q \binom{m}{q} (O_m - O_q)}{\binom{2q}{q} (q - 1/2)^2}.$$

Here $\pi^2 / 6 = \zeta(2)$.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Corollary 9, second identity (`integers-2026-A81-cor-9`). -/
public theorem centralBinom_oddHarmonic_sub_div_choose_half_sq_tsum (m : ℕ)
    (hm : 0 < m) :
    ∑' n : ℕ, ((2 * n).choose n : ℝ) * (oddMultipleHarmonic 1 n - oddMultipleHarmonic 1 m) /
        (4 ^ n * ((n + m).choose m : ℝ) * ((n : ℝ) + 1 / 2) ^ 2) =
      4 ^ m * π / ((2 * m).choose m : ℝ) *
          ((oddMultipleHarmonic 1 m - 2 * Real.log 2) ^ 2 - π ^ 2 / 6) +
        ∑ q ∈ Finset.Icc 1 m,
          (-4 : ℝ) ^ q * (m.choose q : ℝ) * (oddMultipleHarmonic 1 m - oddMultipleHarmonic 1 q) /
            (((2 * q).choose q : ℝ) * ((q : ℝ) - 1 / 2) ^ 2) := by
  let A := reciprocalWeight m (-1 / 2)
  let C (q : ℕ) := -((-1 : ℝ) ^ q * (m.choose q : ℝ) * q) / ((q : ℝ) - 1 / 2) ^ 2
  let T (q : ℕ) := (-4 : ℝ) ^ q * (m.choose q : ℝ) /
    (((2 * q).choose q : ℝ) * ((q : ℝ) - 1 / 2) ^ 2)
  have hbase : HasSum (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic 1 n /
      (4 ^ n * ((n : ℝ) + 1 / 2))) (2 * π * Real.log 2) := by
    have h := central_odd_div_hasSum (1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, realBeta_half_half] at h
    have he : realPsi 1 - realPsi (1 / 2) = 2 * Real.log 2 := by
      linarith [realPsi_half_sub_one]
    rw [he] at h
    convert h using 1
    ring
  have hfin := hasSum_sum (s := Finset.Icc 1 m) (f := fun q n =>
      C q * (((2 * n).choose n : ℝ) * oddMultipleHarmonic 1 n / (4 ^ n * (n + (q : ℝ)))))
    (a := fun q => C q * (realBeta q (1 / 2) * oddMultipleHarmonic 1 q)) (by
      intro q hq
      have hq0 : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans_le (Finset.mem_Icc.mp hq).1
      have h := central_odd_div_hasSum q hq0
      rw [realPsi_nat_half] at h
      exact h.mul_left _)
  have hs := ((central_odd_half_sq_hasSum.mul_left A).sub
    (hbase.mul_left (A * oddMultipleHarmonic 1 m))).add hfin
  have hraw : HasSum (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic 1 n /
      (4 ^ n * ((n + m).choose m : ℝ) * ((n : ℝ) + 1 / 2) ^ 2))
      (A * (π * (4 * Real.log 2 ^ 2 - π ^ 2 / 6)) -
        (A * oddMultipleHarmonic 1 m) * (2 * π * Real.log 2) +
          ∑ q ∈ Finset.Icc 1 m, C q * (realBeta q (1 / 2) * oddMultipleHarmonic 1 q)) := by
    refine hs.congr_fun fun n => ?_
    have h := reciprocalWeight_div_sq m hm (n : ℝ) (Nat.cast_nonneg n)
    rw [reciprocalWeight_nat] at h
    calc
      _ = (((2 * n).choose n : ℝ) * oddMultipleHarmonic 1 n / 4 ^ n) *
          (((n + m).choose m : ℝ)⁻¹ / ((n : ℝ) + 1 / 2) ^ 2) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = _ := by
        rw [h, mul_add, mul_sub, Finset.mul_sum]
        dsimp only [A, C]
        congr 1
        · simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        · apply Finset.sum_congr rfl
          intro q _
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
  have hfinval : (∑ q ∈ Finset.Icc 1 m, C q * (realBeta q (1 / 2) * oddMultipleHarmonic 1 q)) =
      -(∑ q ∈ Finset.Icc 1 m, T q * oddMultipleHarmonic 1 q) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have hq0 : 0 < q := zero_lt_one.trans_le (Finset.mem_Icc.mp hq).1
    rw [realBeta_nat_half q hq0]
    dsimp only [C, T]
    rw [show (-4 : ℝ) ^ q = (-1 : ℝ) ^ q * 4 ^ q by rw [← mul_pow]; norm_num]
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
    field_simp
  rw [hfinval] at hraw
  have hsum0 := weighted_half_sq_summable 0 m
  simp only [oddMultipleHarmonic_zero, mul_one] at hsum0
  have hz := hsum0.hasSum
  rw [centralBinom_div_choose_half_sq_tsum m hm] at hz
  have hlhs : HasSum (fun n : ℕ => ((2 * n).choose n : ℝ) *
      (oddMultipleHarmonic 1 n - oddMultipleHarmonic 1 m) /
      (4 ^ n * ((n + m).choose m : ℝ) * ((n : ℝ) + 1 / 2) ^ 2))
      (A * (π * (4 * Real.log 2 ^ 2 - π ^ 2 / 6)) -
        (A * oddMultipleHarmonic 1 m) * (2 * π * Real.log 2) -
          (∑ q ∈ Finset.Icc 1 m, T q * oddMultipleHarmonic 1 q) -
        oddMultipleHarmonic 1 m *
          (4 ^ m * π / ((2 * m).choose m : ℝ) * (2 * Real.log 2 - oddMultipleHarmonic 1 m) -
            ∑ q ∈ Finset.Icc 1 m, T q)) := by
    refine (hraw.sub (hz.mul_left (oddMultipleHarmonic 1 m))).congr_fun fun n => ?_
    ring
  rw [hlhs.tsum_eq]
  have hcorr : (∑ q ∈ Finset.Icc 1 m,
      (-4 : ℝ) ^ q * (m.choose q : ℝ) * (oddMultipleHarmonic 1 m - oddMultipleHarmonic 1 q) /
        (((2 * q).choose q : ℝ) * ((q : ℝ) - 1 / 2) ^ 2)) =
      oddMultipleHarmonic 1 m * (∑ q ∈ Finset.Icc 1 m, T q) -
        ∑ q ∈ Finset.Icc 1 m, T q * oddMultipleHarmonic 1 q := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    dsimp only [T]
    ring
  rw [hcorr]
  dsimp only [A]
  rw [reciprocalWeight_half]
  ring

end

end MetaMathlibExt
