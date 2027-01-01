/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.BellottiWongZeroCount
import Mathlib.Tactic.Linarith

/-!
# Tests for the zero-counting function
-/

namespace MetaMathlibExt

-- The lower endpoint of the ordinate interval is excluded even at height zero.
example (T : ℝ) (hT : T ≤ 0) : zetaZeroCount T = 0 := by
  unfold zetaZeroCount
  apply Finset.sum_eq_zero
  intro ρ hρ
  rw [Set.Finite.mem_toFinset] at hρ
  obtain ⟨_, _, _, hpos, hle⟩ := hρ
  linarith

-- At the first allowed height the log-log term vanishes.
example : (zetaZeroCount (Real.exp 1) : ℝ) ≤
    Real.exp 1 / (2 * Real.pi) * Real.log (Real.exp 1 / (2 * Real.pi * Real.exp 1)) +
      0.10076 + 8.08344 := by
  simpa only [Real.log_exp, Real.log_one, mul_one, mul_zero, add_zero] using
    bellotti_wong_zero_count_bound (Real.exp 1) le_rfl

end MetaMathlibExt
