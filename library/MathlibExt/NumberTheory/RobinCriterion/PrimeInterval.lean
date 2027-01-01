/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.ThetaRange
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A reciprocal-square sum on a prime interval

For `y ≥ 1000`, partial summation with the inverse-square weight on `(y,10y]` uses the lower
theta bound in the integral and at the right endpoint, and the upper bound at the left
endpoint.
-/

namespace MetaMathlibExt.Robin

/-- Primes in the interval `(y,10y]` for a nonnegative lower endpoint `y`. -/
@[expose] public noncomputable def intervalPrimes (y : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊y⌋₊ ⌊10 * y⌋₊).filter Nat.Prime

/-- Membership in the interval of primes for `y ≥ 0`, including the upper
endpoint and excluding the lower endpoint. -/
public theorem mem_intervalPrimes {p : ℕ} {y : ℝ} (hy : 0 ≤ y) :
    p ∈ intervalPrimes y ↔ p.Prime ∧ y < p ∧ (p : ℝ) ≤ 10 * y := by
  rw [intervalPrimes, Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt hy,
    Nat.le_floor_iff (by positivity), and_comm]

private theorem integral_estimate {y : ℝ} (hy : 1000 ≤ y)
    (hi : MeasureTheory.IntegrableOn
      (fun t => -2 / t ^ 3 * Chebyshev.theta t) (Set.Icc y (10 * y))) :
    (∫ t in Set.Ioc y (10 * y), -2 / t ^ 3 * Chebyshev.theta t) ≤
      1.6 / (10 * y) - 1.6 / y := by
  have hle : y ≤ 10 * y := by linarith
  have hy0 : 0 < y := by linarith
  have hc : ContinuousOn (fun t : ℝ => -1.6 / t ^ 2) (Set.Icc y (10 * y)) :=
    continuousOn_const.div (continuousOn_id.pow _) (fun t ht => pow_ne_zero _
      (hy0.trans_le ht.1).ne')
  have hd (t : ℝ) (ht : t ∈ Set.uIcc y (10 * y)) :
      HasDerivAt (fun t => 1.6 / t) (-1.6 / t ^ 2) t := by
    rw [Set.uIcc_of_le hle] at ht
    have h := ((hasDerivAt_id' t).inv (hy0.trans_le ht.1).ne').const_mul 1.6
    simpa only [Pi.inv_apply, div_eq_mul_inv, neg_mul, mul_neg, one_mul] using h
  have hI := hc.integrableOn_Icc (μ := MeasureTheory.volume)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
      (hI.mono_set Set.Ioc_subset_Icc_self))
  rw [intervalIntegral.integral_of_le hle] at he
  refine le_trans (MeasureTheory.setIntegral_mono_on (hi.mono_set Set.Ioc_subset_Icc_self)
    (hI.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc ?_) he.le
  intro t ht
  have ht0 := hy0.trans ht.1
  have h := (theta_range (hy.trans ht.1.le)).1
  field_simp
  linarith

private theorem weighted_primes {y : ℝ} (hy : 1000 ≤ y) :
    0.32 / y ≤ ∑ p ∈ intervalPrimes y, (p : ℝ)⁻¹ ^ 2 * Real.log p := by
  have hy0 : 0 < y := by linarith
  let c := fun n : ℕ => if n.Prime then Real.log n else 0
  have he (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hd : deriv (fun u : ℝ => u ^ (-2 : ℤ)) = fun t => -2 / t ^ 3 := by
    rw [deriv_zpow']
    norm_num [zpow_neg, div_eq_mul_inv]
  have hc : ContinuousOn (deriv (fun u : ℝ => u ^ (-2 : ℤ))) (Set.Icc y (10 * y)) := by
    rw [hd]
    exact continuousOn_const.div (continuousOn_id.pow _) (fun t ht => pow_ne_zero _
      (hy0.trans_le ht.1).ne')
  have hi := hc.integrableOn_Icc (μ := MeasureTheory.volume)
  have hI := integrableOn_mul_sum_Icc c (m := 0) hy0.le hi
  have h := sum_mul_eq_sub_sub_integral_mul c hy0.le (by linarith : y ≤ 10 * y)
    (fun t ht => (hasDerivAt_zpow (-2) t (.inl (hy0.trans_le ht.1).ne')).differentiableAt) hi
  simp_rw [he, hd] at hI h
  simp only [zpow_neg, zpow_ofNat, ← inv_pow] at h
  have h₁ : 0.08 / y ≤ (10 * y)⁻¹ ^ 2 * Chebyshev.theta (10 * y) := by
    field_simp
    rw [mul_comm y 10]
    linarith [(theta_range (by linarith : 1000 ≤ 10 * y)).1]
  have h₂ : y⁻¹ ^ 2 * Chebyshev.theta y ≤ 1.2 / y := by
    field_simp
    linarith [(theta_range hy).2]
  have h₃ := integral_estimate hy hI
  rw [intervalPrimes, Finset.sum_filter]
  simp only [c, mul_ite, mul_zero] at h
  rw [h]
  refine le_trans (b := 0.08 / y - 1.2 / y - (1.6 / (10 * y) - 1.6 / y)) ?_
    (sub_le_sub (sub_le_sub h₁ h₂) h₃)
  exact le_of_eq (by ring)

/-- For `y ≥ 1000`, the sum of `1/p²` on `(y,10y]`, multiplied by `log(10y)`,
is at least `0.32/y`. -/
public theorem intervalPrimes_lower {y : ℝ} (hy : 1000 ≤ y) :
    0.32 / y ≤ (∑ p ∈ intervalPrimes y, (p : ℝ)⁻¹ ^ 2) * Real.log (10 * y) := by
  rw [Finset.sum_mul]
  refine (weighted_primes hy).trans (Finset.sum_le_sum ?_)
  intro p hp
  have hy0 : 0 < y := by linarith
  obtain ⟨_, hl, hu⟩ := (mem_intervalPrimes hy0.le).mp hp
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (hy0.trans hl) hu) (sq_nonneg _)

end MetaMathlibExt.Robin
