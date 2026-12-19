/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.Perm.Basic
import MathlibExt.GroupTheory.GroupGeneralizedPostCorrespondence

/-! # Tests for generalized Post correspondence in groups -/

open GroupGeneralizedPostCorrespondence

section AbstractInstances

variable {G : Type*} [Group G]

-- The identity word is allowed even when the two assignments differ.
example (left right : Fin 1 → G) (a b c d : G) (h : a * b = c * d) :
    Solvable left right a b c d :=
  ⟨1, by simpa [IsSolution] using h⟩

-- Both sides evaluate the same negative letter using their own generator.
example (a b : G) : Solvable (fun _ : Fin 1 => a) (fun _ => b) a 1 b 1 := by
  refine ⟨FreeGroup.mk [(0, false)], ?_⟩
  simp [IsSolution, FreeGroup.lift_mk]

example (left : Fin 1 → G) (a : G) (ha : a ≠ 1) : ¬ Solvable left left a 1 1 1 := by
  rintro ⟨w, hw⟩
  have h : a * FreeGroup.lift left w = 1 * FreeGroup.lift left w := by
    simpa only [IsSolution, mul_one] using hw
  exact ha (mul_right_cancel h)

end AbstractInstances

section NoncommutativeOrder

private abbrev P := Equiv.Perm (Fin 3)
private def a : P := Equiv.swap 0 1
private def b : P := Equiv.swap 1 2
private def trivialInput : Fin 1 → P := fun _ => 1

-- The order matters in a concrete noncommutative target: the two products send
-- `0` to different points.
example : ¬ IsSolution trivialInput trivialInput a b b a 1 := by
  have h : a * b ≠ b * a := by
    intro hab
    have eval := congrArg (fun p : P => p (0 : Fin 3)) hab
    have hab0 : (a * b) (0 : Fin 3) = 1 := by decide
    have hba0 : (b * a) (0 : Fin 3) = 2 := by decide
    exact (by decide : (1 : Fin 3) ≠ 2) (hab0.symm.trans (eval.trans hba0))
  simpa [IsSolution] using h

end NoncommutativeOrder
