/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import MathlibExt.Probability.Statistics.Survival.ProcessInference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wald interval for the difference of two proportions

We use the unpooled plug-in variance and the upper standard normal quantile for a two-sided
interval. We characterize when the interval collapses to a point and give an equivalent
squared membership test that remains valid at zero standard error. Nothing here asserts
finite-sample coverage or truncates the interval to the range of the parameter.

## References

* [NIST, *Difference of Proportion Confidence Limits*
  (Dataplot Reference Manual, vol. 1, Wald or normal approximation)][nistDataplotDiffProp].
-/

@[expose] public section

open ProbabilityTheory Set
open MathlibExt.Probability.Statistics.ProcessInference

namespace MathlibExt.Probability.Statistics.WaldDifference

noncomputable section

/-- Plug-in variance of a sample proportion based on `x` successes in `m` trials. -/
def varianceTerm (m x : ℕ) : ℝ :=
  let p := (x : ℝ) / m
  p * (1 - p) / m

/-- Unpooled variance estimate for the difference, in sample-size/success-count pairs. -/
def variance (m x n y : ℕ) : ℝ := varianceTerm m x + varianceTerm n y

/-- Two-sided standard normal critical value for error probability `α`. -/
def critical (α : ℝ) : ℝ := cdfQuantile (gaussianReal 0 1) (1 - α / 2)

/-- **Wald interval for the difference of two proportions.** For `m,n > 0`, `x ≤ m`,
`y ≤ n` and `0 < α < 1`, center the closed interval at `x/m - y/n` and use the
`1 - α/2` standard normal quantile times the unpooled standard error as its radius.
The formula is total; values outside these parameter ranges have no statistical meaning.

Source: [NIST, *Difference of Proportion Confidence Limits*
(Dataplot Reference Manual, vol. 1, Wald or normal approximation)][nistDataplotDiffProp]. -/
def interval (m x n y : ℕ) (α : ℝ) : Set ℝ :=
  waldInterval ((x : ℝ) / m - (y : ℝ) / n) (Real.sqrt (variance m x n y)) (critical α)

variable {m x n y : ℕ} {α d : ℝ}

/-- The normal multiplier is strictly positive throughout the confidence-level range. -/
theorem critical_pos (hα : α ∈ Ioo (0 : ℝ) 1) : 0 < critical α :=
  cdfQuantile_gaussianReal_pos ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- For `0 < m` and `x ≤ m` the sample contributes a nonnegative variance. -/
theorem varianceTerm_nonneg (hm : 0 < m) (hx : x ≤ m) : 0 ≤ varianceTerm m x := by
  have h : (x : ℝ) / m ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < m)).2 (by exact_mod_cast hx)
  exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h)) (by positivity)

/-- For `0 < m` the contribution vanishes exactly at `x = 0` and `x = m`, that is, for an
all-failure or all-success sample. -/
theorem varianceTerm_eq_zero_iff (hm : 0 < m) : varianceTerm m x = 0 ↔ x = 0 ∨ x = m := by
  have h : (m : ℝ) ≠ 0 := by positivity
  simp only [varianceTerm, div_eq_zero_iff, h, or_false, mul_eq_zero, Nat.cast_eq_zero,
    sub_eq_zero]
  rw [eq_div_iff h, one_mul, eq_comm (a := (m : ℝ)), Nat.cast_inj]

/-- The contribution is at most `1 / (4 * m)`, whatever the observed count. For positive even `m`
equality holds at `x = m / 2`. -/
theorem varianceTerm_le (m x : ℕ) : varianceTerm m x ≤ (1 / 4 : ℝ) / m := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
  nlinarith [sq_nonneg ((x : ℝ) / m - 1 / 2)]

/-- For `0 < m`, `0 < n` and valid counts `x ≤ m`, `y ≤ n`, the two contributions cannot cancel. -/
theorem variance_eq_zero_iff (hm : 0 < m) (hx : x ≤ m) (hn : 0 < n) (hy : y ≤ n) :
    variance m x n y = 0 ↔ (x = 0 ∨ x = m) ∧ (y = 0 ∨ y = n) := by
  rw [variance, add_eq_zero_iff_of_nonneg (varianceTerm_nonneg hm hx)
    (varianceTerm_nonneg hn hy), varianceTerm_eq_zero_iff hm, varianceTerm_eq_zero_iff hn]

/-- Membership is a closed inequality on the distance to the estimate. For `0 < α < 1` it therefore
includes equality at either endpoint. -/
theorem mem_interval_iff : d ∈ interval m x n y α ↔
    |(x : ℝ) / m - (y : ℝ) / n - d| ≤ critical α * Real.sqrt (variance m x n y) :=
  mem_waldInterval_iff

/-- For `0 < m`, `0 < n`, valid counts `x ≤ m`, `y ≤ n` and `0 < α < 1`, the acceptance inequality
can be squared. This avoids dividing by a possibly zero standard error. -/
theorem mem_interval_iff_sq (hm : 0 < m) (hx : x ≤ m) (hn : 0 < n) (hy : y ≤ n)
    (hα : α ∈ Ioo (0 : ℝ) 1) : d ∈ interval m x n y α ↔
      ((x : ℝ) / m - (y : ℝ) / n - d) ^ 2 ≤ critical α ^ 2 * variance m x n y := by
  have hv : 0 ≤ variance m x n y :=
    add_nonneg (varianceTerm_nonneg hm hx) (varianceTerm_nonneg hn hy)
  rw [mem_interval_iff, ← sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (critical_pos hα).le (Real.sqrt_nonneg _)), sq_abs, mul_pow, Real.sq_sqrt hv]

/-- For `0 < α < 1` both endpoints belong, even when the plug-in variance vanishes. -/
theorem endpoints_mem (m x n y : ℕ) (hα : α ∈ Ioo (0 : ℝ) 1) :
    let est := (x : ℝ) / m - (y : ℝ) / n
    let r := critical α * Real.sqrt (variance m x n y)
    est - r ∈ interval m x n y α ∧ est + r ∈ interval m x n y α := by
  have h := mul_nonneg (critical_pos hα).le (Real.sqrt_nonneg (variance m x n y))
  exact ⟨left_mem_Icc.mpr (by linarith), right_mem_Icc.mpr (by linarith)⟩

/-- For `0 < m`, `0 < n`, valid counts `x ≤ m`, `y ≤ n` and `0 < α < 1`, the interval is a singleton
precisely when neither sample contains both outcomes. -/
theorem interval_eq_singleton_iff (hm : 0 < m) (hx : x ≤ m) (hn : 0 < n) (hy : y ≤ n)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    interval m x n y α = {((x : ℝ) / m - (y : ℝ) / n)} ↔
      (x = 0 ∨ x = m) ∧ (y = 0 ∨ y = n) := by
  rw [← variance_eq_zero_iff hm hx hn hy]
  constructor
  · intro h
    have he := (endpoints_mem m x n y hα).2
    rw [h, mem_singleton_iff, add_eq_left, mul_eq_zero,
      or_iff_right (critical_pos hα).ne'] at he
    exact (Real.sqrt_eq_zero (add_nonneg (varianceTerm_nonneg hm hx)
      (varianceTerm_nonneg hn hy))).mp he
  · intro hv
    simp [interval, waldInterval, hv]

/-- Reversing the samples reflects the whole interval, including its endpoints. -/
theorem mem_interval_swap : d ∈ interval n y m x α ↔ -d ∈ interval m x n y α := by
  rw [mem_interval_iff, mem_interval_iff, variance, variance, add_comm (varianceTerm n y),
    ← abs_neg ((y : ℝ) / n - (x : ℝ) / m - d)]
  rw [show -((y : ℝ) / n - (x : ℝ) / m - d) = (x : ℝ) / m - (y : ℝ) / n - -d by ring]

end

end MathlibExt.Probability.Statistics.WaldDifference
