/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.DavenportSchinzelLengths

/-!
# Tests for the lengths of Davenport–Schinzel sequences

* The values `λ₁(3) = 3`, `λ₂(1) = 1` and `λ₂(3) = 5`.
* The sequence `0, 1, 0, 2, 0` over three symbols is of order two and attains `λ₂(3) = 5`, and
  appending a sixth entry breaks order two.
* Superadditivity for order two, `λ₂(2) + λ₂(3) ≤ λ₂(5)`, agrees with the values `3 + 5 ≤ 9`, and
  for order three it gives `2 λ₃(2) ≤ λ₃(4)`.
-/

namespace Cslib.Algorithms.Lean.Geometry.DavenportSchinzel

example : extremalLength 3 1 = 3 := (extremalLength_one_and_two (by omega)).1

example : extremalLength 1 2 = 1 := (extremalLength_one_and_two le_rfl).2

example : extremalLength 3 2 = 5 := (extremalLength_one_and_two (by omega)).2

-- Kernel computation checks all ordered pairs of symbols against the pattern `a, b, a, b`.
example : IsDavenportSchinzel 2 ([0, 1, 0, 2, 0] : List (Fin 3)) := by
  unfold IsDavenportSchinzel
  decide

-- The entries `0, 2, 0, 2` alternate.
example : ¬ IsDavenportSchinzel 2 ([0, 1, 0, 2, 0, 2] : List (Fin 3)) := by
  unfold IsDavenportSchinzel
  decide

/-- Superadditivity for order two matches the values: `λ₂(2) + λ₂(3) = 3 + 5 ≤ 9 = λ₂(5)`. -/
example : extremalLength 2 2 + extremalLength 3 2 ≤ extremalLength 5 2 ∧
    extremalLength 2 2 + extremalLength 3 2 = 8 ∧ extremalLength 5 2 = 9 := by
  refine ⟨extremalLength_add_extremalLength_le (by omega) (by omega) (by omega), ?_, ?_⟩
  · rw [(extremalLength_one_and_two (by omega : 1 ≤ 2)).2,
      (extremalLength_one_and_two (by omega : 1 ≤ 3)).2]
  · exact (extremalLength_one_and_two (by omega)).2

/-- Superadditivity for order three doubles the alphabet. -/
example : 2 * extremalLength 2 3 ≤ extremalLength 4 3 := by
  have h : extremalLength 2 3 + extremalLength 2 3 ≤ extremalLength (2 + 2) 3 :=
    extremalLength_add_extremalLength_le (by omega) (by omega) (by omega)
  rw [show 2 + 2 = 4 from rfl] at h
  omega

end Cslib.Algorithms.Lean.Geometry.DavenportSchinzel
