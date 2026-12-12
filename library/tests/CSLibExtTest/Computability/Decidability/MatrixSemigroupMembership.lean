/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.MatrixSemigroupMembership
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Regression tests for matrix semigroup membership. -/

open Cslib.Decidability Cslib.Decidability.MatrixSemigroupMembership

example : ¬membership ([], (1 : IntMatrix 1)) := not_membership_nil _

private def upper : IntMatrix 2 := !![0, 1; 0, 0]
private def lower : IntMatrix 2 := !![0, 0; 1, 0]

example : upper * lower ≠ lower * upper := by decide

example : membership ([upper, lower], upper * lower) :=
  (Matrix.mem_generatedSemigroup_iff ([upper, lower] : List (IntMatrix 2)).get).2 ⟨0, [1], rfl⟩

example : membership ([upper, lower], lower * upper) :=
  (Matrix.mem_generatedSemigroup_iff ([upper, lower] : List (IntMatrix 2)).get).2 ⟨1, [0], rfl⟩

example : membership ([upper, lower], upper * lower) ↔
    membership ([lower, upper, upper], upper * lower) := by
  apply membership_congr_generators
  intro M
  simp [or_comm]

example : membership ([upper], 0) ↔ MatrixMortal ([upper].toFinset) :=
  membership_zero_iff_matrixMortal _

example : membership ([upper], 0) :=
  (Matrix.mem_generatedSemigroup_iff ([upper] : List (IntMatrix 2)).get).2
    ⟨0, [0], by decide⟩
