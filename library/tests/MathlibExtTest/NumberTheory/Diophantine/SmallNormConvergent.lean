/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Diophantine.SmallNormConvergent
import Mathlib.Tactic.NormNum.IsSquare

/-! # A nonprimitive negative-norm solution -/

open scoped Real

-- The pair (8, 2) does not itself give the reduced numerator and denominator.
example : ∃ k : ℕ, (GenContFract.of (√17 : ℝ)).convs k = 4 := by
  have h := Pell.exists_convergent_of_small_norm (d := 17) (x := 8) (y := 2) (N := -4)
    (by norm_num) (by decide) (by decide) (by decide) (by norm_num [Real.lt_sqrt])
  norm_num at h
  exact h
