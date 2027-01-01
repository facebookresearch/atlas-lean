/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeDegreeCountsForTheTernaryQuadraticFunctionField

open MetaMathlibExt

example (E : Type*) [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod 3) E]
    (h : Module.finrank (ZMod 3) E = 4) :
    ∑ x : E, quadraticChar E (x ^ 3 - x) = -18 := by
  have H := ternary_cubic_minus_linear_character_sum E
  dsimp only at H
  rw [h] at H
  norm_num at H
  exact H
