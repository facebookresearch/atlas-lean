/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.PricedSum
import MathlibExt.NumberTheory.RobinCriterion.LargeReduction
import MathlibExt.NumberTheory.Harmonic.EulerMascheroniDecimal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Checking a price bound at two endpoints

Let `n > 5040` and `100 < a` with `a/100 ≤ log n ≤ b/100`. For prices satisfying
`HighPrice z d`, successful tests `endpointTest z d` at both `a` and `b` give Robin's strict
inequality at `n` by concavity of `log (log x)` on `x > 1`.
-/

namespace MetaMathlibExt.Robin

/-- Require `lowerLog a 100 ≥ 10000000` and compare the affine cost at `a/100` with the scaled
sum of `0.577`, the lower estimate for the iterated logarithm, and the extra amount `d` in
units of `10^(-7)`. -/
@[expose] public def endpointTest (z d a : ℕ) : Prop :=
  10000000 ≤ lowerLog a 100 ∧
    chargeSum z d + z * a * 100000 ≤
      (5770000 + lowerLog (lowerLog a 100) 10000000 + d) * 10000000

private noncomputable def difference (z d : ℕ) (x : ℝ) : ℝ :=
  chargeSum z d + z * 10000000 * x -
    (100000000000000 * (0.577 + Real.log (Real.log x)) + 10000000 * d)

private theorem endpoint {a z d : ℕ} (ha : 100 < a) (h : endpointTest z d a) :
    difference z d (a / 100) ≤ 0 := by
  obtain ⟨hl, hb⟩ := h
  have h₁ := lowerLog_le (by decide : 0 < 100) ha.le
  have h₂ := lowerLog_le (by decide : 0 < 10000000) hl
  push_cast at h₁ h₂
  have hp : 0 < (lowerLog a 100 : ℝ) := by exact_mod_cast (by omega : 0 < lowerLog a 100)
  have hu := Real.log_le_log (by positivity)
    ((div_le_iff₀ (by norm_num : (0 : ℝ) < 10000000)).mpr
      (by rw [mul_comm]; exact h₁ : (lowerLog a 100 : ℝ) ≤ Real.log (a / 100) * 10000000))
  have ht : (chargeSum z d : ℝ) + z * (a : ℝ) * 100000 ≤
      (5770000 + (lowerLog (lowerLog a 100) 10000000 : ℝ) + d) * 10000000 := by
    exact_mod_cast hb
  unfold difference
  linarith

private theorem convex_difference (z d : ℕ) :
    ConvexOn ℝ (Set.Ioi 1) (difference z d) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := strictConcaveOn_log_Ioi.concaveOn
  have hx' := Real.log_pos hx
  have hy' := Real.log_pos hy
  have hlo := h.2 (zero_lt_one.trans hx) (zero_lt_one.trans hy) ha hb hab
  have hhi := h.2 hx' hy' ha hb hab
  have hpos : 0 < a * Real.log x + b * Real.log y := by
    rcases ha.eq_or_lt with he | he
    · rw [← he, zero_add] at hab
      rw [hab, ← he]
      simpa using hy'
    exact add_pos_of_pos_of_nonneg (mul_pos he hx') (mul_nonneg hb hy'.le)
  simp only [smul_eq_mul] at hlo hhi ⊢
  have hlog := hhi.trans (Real.log_le_log hpos hlo)
  unfold difference
  linear_combination 100000000000000 * hlog -
    (chargeSum z d - 100000000000000 * 0.577 - 10000000 * d : ℝ) * hab

/-- Two successful endpoint tests and the price truncation conditions imply
the strict Robin inequality for every `n > 5040` with `a/100 ≤ log n ≤ b/100`,
provided `100 < a`. -/
public theorem robin_of_endpoints {z d a b n : ℕ} (ha : 100 < a)
    (h : HighPrice z d ∧ endpointTest z d a ∧ endpointTest z d b)
    (hn : 5040 < n) (hx : (a : ℝ) / 100 ≤ Real.log n) (hy : Real.log n ≤ (b : ℝ) / 100) :
    (ArithmeticFunction.sigma 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  have h₁ : 1 < (a : ℝ) / 100 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), one_mul]
    exact_mod_cast ha
  have hab := hx.trans hy
  have hab' : a ≤ b := by exact_mod_cast (div_le_div_iff_of_pos_right
    (by norm_num : (0 : ℝ) < 100)).mp hab
  have hs : Real.log n ∈ segment ℝ (a / 100 : ℝ) (b / 100 : ℝ) := by
    rw [segment_eq_Icc hab]
    exact ⟨hx, hy⟩
  have hb := ((convex_difference z d).le_on_segment h₁ (h₁.trans_le hab) hs).trans
    (max_le (endpoint ha h.2.1) (endpoint (ha.trans_le hab') h.2.2))
  rw [← logSigma_lt_iff (by omega) (h₁.trans_le hx)]
  unfold difference at hb
  linarith [priced_logSigma h.1 hn, Real.eulerMascheroniConstant_mem_Ioo_decimal.1]

end MetaMathlibExt.Robin
