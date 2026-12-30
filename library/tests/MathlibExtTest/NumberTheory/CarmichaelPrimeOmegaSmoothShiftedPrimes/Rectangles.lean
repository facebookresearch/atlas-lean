/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CarmichaelPrimeOmegaSmoothShiftedPrimes.Rectangles
import Mathlib.Tactic

open Real MetaMathlibExt.SmoothShiftedPrimes

example (m n : ℕ) : weight ((m : ℝ) * n) (m * n) = 0 := by simp [weight]

example (T : ℝ) (hT : 1 ≤ T) : weight T 1 = log T := by
  simp [weight, max_eq_left (log_nonneg hT)]
