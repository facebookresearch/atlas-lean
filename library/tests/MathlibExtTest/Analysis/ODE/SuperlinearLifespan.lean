/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.SuperlinearLifespan
import Mathlib.Tactic.NormNum

/-! # A nonintegral exponent in the lifespan estimate -/

open Set

example {y v : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (h0 : y 0 = 1)
    (hc : ContinuousOn y (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < y t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt y (v t) t)
    (h : ∀ t ∈ Ioo 0 T, 2 * y t ^ (3 / 2 : ℝ) ≤ v t) : T < 1 := by
  have bound := Real.sub_lt_of_mul_rpow_le_deriv hT (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (1 : ℝ) < 3 / 2) hc hp hd h
  norm_num [h0] at bound
  exact bound
