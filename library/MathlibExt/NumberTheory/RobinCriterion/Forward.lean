/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.PriceIntervals
public import MathlibExt.NumberTheory.RobinCriterion.IntermediateLog
public import MathlibExt.NumberTheory.RobinCriterion.LargeLog

/-!
# Robin's inequality from the Riemann hypothesis

For natural numbers `n > 5040` with `log n ≤ 450`, eight price intervals prove Robin's strict
inequality. The first interval charges powers missing from 5040, and the remaining intervals
use zero extra charge. For `log n > 450` use the smoothed mean estimate under the Riemann
hypothesis and the savings from primes.
-/

namespace MetaMathlibExt.Robin

private theorem checks850 :
    HighPrice 500000 170000 ∧ endpointTest 500000 170000 850 ∧ endpointTest 500000 170000 1000 := by
  unfold HighPrice endpointTest
  decide +kernel

private theorem checks1000 :
    HighPrice 273349 0 ∧ endpointTest 273349 0 1000 ∧ endpointTest 273349 0 1780 := by
  unfold HighPrice endpointTest
  decide +kernel

private theorem checks1780 :
    HighPrice 121148 0 ∧ endpointTest 121148 0 1780 ∧ endpointTest 121148 0 3318 := by
  unfold HighPrice endpointTest
  decide +kernel

private theorem checks3318 :
    HighPrice 52865 0 ∧ endpointTest 52865 0 3318 ∧ endpointTest 52865 0 6419 := by
  unfold HighPrice endpointTest
  decide +kernel

private theorem checks6419 :
    HighPrice 23709 0 ∧ endpointTest 23709 0 6419 ∧ endpointTest 23709 0 12190 := by
  unfold HighPrice endpointTest
  decide +kernel

private theorem checks12190 :
    HighPrice 11454 0 ∧ endpointTest 11454 0 12190 ∧ endpointTest 11454 0 21809 := by
  unfold HighPrice endpointTest
  decide +kernel

private theorem checks21809 :
    HighPrice 6096 0 ∧ endpointTest 6096 0 21809 ∧ endpointTest 6096 0 36079 := by
  unfold HighPrice endpointTest
  decide +kernel

private theorem checks36079 :
    HighPrice 4108 0 ∧ endpointTest 4108 0 36079 ∧ endpointTest 4108 0 45000 := by
  unfold HighPrice endpointTest
  decide +kernel

/-- The strict Robin inequality holds for every natural number above 5040 with
logarithm at most 450. -/
public theorem robin_of_small_log {n : ℕ} (hn : 5040 < n) (hu : Real.log n ≤ 450) :
    (ArithmeticFunction.sigma 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  have hl : ((850 : ℕ) : ℝ) / 100 ≤ Real.log n := by
    have h := lowerLog_le (a := 5041) (b := 1) (by decide) (by decide)
    rw [show lowerLog 5041 1 = 85253584 by decide +kernel] at h
    apply le_trans _ (Real.log_le_log (by norm_num : (0 : ℝ) < (5041 : ℕ)) (Nat.cast_le.mpr hn))
    push_cast at h ⊢
    rw [div_one] at h
    linarith
  rcases le_total (Real.log n) (((1000 : ℕ) : ℝ) / 100) with h | hl
  · exact robin_of_endpoints (by decide) checks850 hn hl h
  rcases le_total (Real.log n) (((1780 : ℕ) : ℝ) / 100) with h | hl
  · exact robin_of_endpoints (by decide) checks1000 hn hl h
  rcases le_total (Real.log n) (((3318 : ℕ) : ℝ) / 100) with h | hl
  · exact robin_of_endpoints (by decide) checks1780 hn hl h
  rcases le_total (Real.log n) (((6419 : ℕ) : ℝ) / 100) with h | hl
  · exact robin_of_endpoints (by decide) checks3318 hn hl h
  rcases le_total (Real.log n) (((12190 : ℕ) : ℝ) / 100) with h | hl
  · exact robin_of_endpoints (by decide) checks6419 hn hl h
  rcases le_total (Real.log n) (((21809 : ℕ) : ℝ) / 100) with h | hl
  · exact robin_of_endpoints (by decide) checks12190 hn hl h
  rcases le_total (Real.log n) (((36079 : ℕ) : ℝ) / 100) with h | hl
  · exact robin_of_endpoints (by decide) checks21809 hn hl h
  exact robin_of_endpoints (by decide) checks36079 hn hl (by norm_num; exact hu)

/-- Under the Riemann hypothesis the strict Robin inequality holds for every
natural number greater than 5040. -/
public theorem robin_of_rh (rh : RiemannHypothesis) (n : ℕ) (hn : 5040 < n) :
    (ArithmeticFunction.sigma 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  rcases le_total (Real.log n) 450 with h | h
  · exact robin_of_small_log hn h
  rcases le_total (Real.log n) 500000 with hu | hu
  · exact robin_of_intermediate_log rh (by omega) h hu
  exact robin_of_large_log rh (by omega) hu

end MetaMathlibExt.Robin
