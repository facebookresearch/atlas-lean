/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PerceptronHinge
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the perceptron mistake bound without separability

The contradictory one-dimensional sample makes two mistakes and has positive total hinge loss
against the comparison vector. Closed checks also instantiate the general theorem.
-/

set_option autoImplicit false

namespace CSLibExtTest.MachineLearning.PerceptronHinge

open Matrix Cslib.MachineLearning.Perceptron

private abbrev Pt := Fin 1 → ℚ

private def contradictory : List (Pt × Bool) := [(![1], true), (![1], false)]

example : run 0 0 contradictory = (0, 2) := by
  norm_num [contradictory, run, step, sign, dotProduct]

example : totalHingeLoss (![1] : Pt) 1 contradictory = 2 := by
  norm_num [contradictory, totalHingeLoss, hingeLoss, sign, dotProduct]

example :
    let k : ℚ := ((run 0 0 contradictory).2 : ℚ)
    let D := totalHingeLoss (![1] : Pt) 1 contradictory
    let w := (run 0 0 contradictory).1
    (k - D ≤ (![1] : Pt) ⬝ᵥ w ∧ (D ≤ k → (k - D) ^ 2 ≤ ((![1] : Pt) ⬝ᵥ ![1]) * k)) ∧
      k ≤ ((![1] : Pt) ⬝ᵥ ![1]) + 2 * D := by
  simpa using mistakes_le_add_hingeLoss (u := (![1] : Pt)) (γ := (1 : ℚ)) (R := (1 : ℚ))
    contradictory (by
      intro e he
      simp only [contradictory, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> norm_num [dotProduct]) (by norm_num)

end CSLibExtTest.MachineLearning.PerceptronHinge
