/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.MatrixVectorReachability
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Regression tests for vector reachability and vector mortality. -/

open Cslib.Decidability.MatrixVectorReachability

private def upper : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
private def lower : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]
private def u : Fin 2 → ℤ := ![1, 0]
private def mid : Fin 2 → ℤ := ![0, 1]

-- Right multiplication uses the initial vector as a row.
example : Matrix.vecMul u upper = mid := by decide
example : Matrix.vecMul mid lower = u := by decide
example : Matrix.vecMul u lower = 0 := by decide

-- These two words with the same letters act differently on the same input.
example : reachable [upper, lower] u u :=
  (reachable_iff_exists_fold _ _ _).2 ⟨0, [1], by decide⟩

example : mortal [upper, lower] u :=
  (reachable_iff_exists_fold _ _ _).2 ⟨1, [0], by decide⟩

example : reachable [upper, lower] u u := by
  have h₁ : reachable [upper, lower] u mid := by
    convert reachable_of_mem (A := [upper, lower]) (M := upper) (by simp) u using 1
    decide
  have h₂ : reachable [upper, lower] mid u := by
    convert reachable_of_mem (A := [upper, lower]) (M := lower) (by simp) mid using 1
    decide
  exact reachable_trans h₁ h₂

example : ¬reachable [] u u := not_reachable_nil _ _
