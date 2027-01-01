/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorGrid

open MetaMathlibExt.Somer Real

-- An integral grid has no loss from clearing denominators.
example {h : ℕ} (hh : 1000 ≤ (h : ℝ)) (he : 32 * (h : ℝ) ^ 13 ≤ exp h) :
    ((h ^ 10 : ℕ) : ℝ) * (h ^ 3 : ℕ) * (exp (2 * h : ℝ) ^ (h ^ 10) * 2 ^ (h ^ 3)) ≤
      exp (5 * (h : ℝ) ^ 11) := by
  simpa using coefficient_bound hh he (b := 1) (by simp)
