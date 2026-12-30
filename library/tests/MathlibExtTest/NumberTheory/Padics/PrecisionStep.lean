/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Padics.PrecisionStep
import Mathlib.Tactic.NormNum

/-! # Tests of the linear term at the next precision -/

open Polynomial

/-- At $a=1$ the square has value one and nonunit derivative two in the 2-adic integers.
The first step gives the residue of $1+4t$ modulo four. -/
example (t : ℤ_[2]) :
    PadicInt.toZModPow 2 ((1 + 2 * t) ^ 2) = PadicInt.toZModPow 2 (1 + 4 * t) := by
  have h := PrecisionStep.reduce 2 1 le_rfl (X ^ 2) 1 t
  norm_num [derivative_X_pow] at h ⊢
  exact h

/-- The increment $9t$ at $a=1$ gives a nonzero linear coefficient modulo 27. -/
example (t : ℤ_[3]) :
    PadicInt.toZModPow 3 ((1 + 9 * t) ^ 3 + (1 + 9 * t)) =
      PadicInt.toZModPow 3 (2 + 36 * t) := by
  have h := PrecisionStep.reduce 3 2 (by decide) (X ^ 3 + X) 1 t
  norm_num [derivative_X_pow] at h ⊢
  exact h

/-- At the first precision a square at the origin has zero linear term. -/
example (t : ℤ_[2]) : PadicInt.toZModPow 2 ((2 * t) ^ 2) = 0 := by
  have h := PrecisionStep.reduce 2 1 le_rfl (X ^ 2) 0 t
  norm_num [derivative_X_pow, eval_pow, eval_mul] at h ⊢
  exact h
