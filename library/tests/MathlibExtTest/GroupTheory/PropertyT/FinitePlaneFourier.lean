/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.PropertyT.FinitePlaneFourier

import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for the Fourier decomposition along an additive map of the finite plane

The pairing on `ZMod p × ZMod p` and the orthogonality of its characters, in `ZMod 5` and
`ZMod 7`.
-/

open MathlibExt.GroupTheory.PropertyT

namespace MathlibExtTest.GroupTheory.PropertyT.FinitePlaneFourier

/-- `1 * 3 + 2 * 4 = 11 = 4` in `ZMod 7`. -/
example : planeDot ((1, 2) : ZMod 7 × ZMod 7) (3, 4) = 4 := by
  decide

/-- Orthogonality at `c = 0`: the sum is `p² = 25`. -/
example : ∑ ξ : ZMod 5 × ZMod 5, ZMod.stdAddChar (planeDot ξ 0) = 25 := by
  rw [sum_stdAddChar_planeDot]
  norm_num

/-- Orthogonality at `c ≠ 0`: the sum vanishes. -/
example : ∑ ξ : ZMod 5 × ZMod 5, ZMod.stdAddChar (planeDot ξ (1, 0)) = 0 := by
  rw [sum_stdAddChar_planeDot]
  simp only [show ((1, 0) : ZMod 5 × ZMod 5) ≠ 0 by decide, ↓reduceIte]

end MathlibExtTest.GroupTheory.PropertyT.FinitePlaneFourier

end
