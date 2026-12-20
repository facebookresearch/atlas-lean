/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedCharacterSecondMoment

open DirichletCharacter

example {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) (h : χ ≠ 1) :
    ∑ x : ZMod p, ‖χ x‖ ^ 2 = (p : ℝ) - 1 := by
  simpa using shifted_second_moment χ h ({0} : Finset (ZMod p))

#print axioms shifted_second_moment
