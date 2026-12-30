/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.PowerSeries.LogConvexSequences
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for positive log-convex sequences

Geometric sequences attain equality at every index. The pointwise product of two such sequences
multiplies the ratios. A positive combination of sequences of different ratios need not have
equality in the midpoint inequality.
-/

open MathlibExt.Algebra.PowerSeries.KaluzaCoefficientBoundsWanted (HasPositiveLogConvexCoefficients)

namespace PowerSeries

private theorem geometric {r : ℝ} (hr : 0 < r) :
    HasPositiveLogConvexCoefficients (mk fun n => r ^ n) := by
  simp only [HasPositiveLogConvexCoefficients, coeff_mk]
  refine ⟨pow_pos hr _, fun n => ⟨pow_pos hr _, le_of_eq ?_⟩⟩
  rw [← pow_mul, ← pow_add]
  ring_nf

example : HasPositiveLogConvexCoefficients (mk fun n => (6 : ℝ) ^ n) := by
  have h := hasPositiveLogConvexCoefficients_mk_mul (geometric (r := 2) (by norm_num))
    (geometric (r := 3) (by norm_num))
  simpa only [← mul_pow, show (2 : ℝ) * 3 = 6 by norm_num] using h

example :
    let a := fun n : ℕ => 3 * (2 : ℝ) ^ n + 5 ^ n
    HasPositiveLogConvexCoefficients (mk a) ∧ a 1 ^ 2 < a 0 * a 2 := by
  refine ⟨hasPositiveLogConvexCoefficients_mk_add
    (hasPositiveLogConvexCoefficients_mk_smul (geometric (by norm_num)) (by norm_num))
    (geometric (by norm_num)), ?_⟩
  norm_num

end PowerSeries
