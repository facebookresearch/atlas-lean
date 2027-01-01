/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Logic.Snake
import Mathlib.Tactic.NormNum

/-! # Boundary cases of the finite and infinite snakes -/

namespace MathlibExtTest.Logic.Snake

open MathlibExt.Logic.Snake

example : (snake 0).carrier = {(0, 0)} := carrier_zero

example : (2, 0) ∈ (snake 2).B ∧ (2, 0) ∈ (snake 2).E ∧
    ¬ (snake 2).V (2, 0) (2, 0) := by
  norm_num [snake, onSet]

example : (snake 2).V (1, 1) (1, 2) ∧ (snake 2).H (1, 2) (2, 2) ∧
    (snake 2).V (2, 2) (2, 1) ∧ ¬ (snake 2).H (2, 1) (3, 1) := by
  norm_num [snake, onSet]

example : (snake 2).P (1, 1) (2, 1) := by
  apply path_trans (y := (2, 2))
  · norm_num [snake, onSet, Precedes]
  · norm_num [snake, onSet, Precedes]

-- Stopping at the bottom of column one leaves its top two rows outside the segment.
private def cutUp := initialSegment ⟨(1, 0), by simp [snake, onSet]⟩

example : (1, 0) ∈ cutUp.T 2 ∧ (1, 0) ∉ cutUp.T 0 ∧ (1, 1) ∉ cutUp.carrier ∧
    ¬ cutUp.V (1, 0) (1, 1) := by
  norm_num [cutUp, initialSegment, snake, onSet, Precedes]

-- Column two is visited from the top down. Row zero has yet to be visited.
private def cutDown := initialSegment ⟨(2, 1), by simp [snake, onSet]⟩

example : (2, 2) ∈ cutDown.T 0 ∧ (2, 1) ∈ cutDown.T 1 ∧ (2, 0) ∉ cutDown.B ∧
    ¬ cutDown.V (2, 1) (2, 0) := by
  norm_num [cutDown, initialSegment, snake, onSet, Precedes]

example : initialSegment (finalPair 1) = snake 1 := initialSegment_finalPair 1

-- The two turns and the two steps inside a column.
example : successor (finalPair 0) = (1, 0) := rfl
example : successor ⟨(1, 0), by simp [snake, onSet]⟩ = (1, 1) := rfl
example : successor (finalPair 1) = (2, 2) := rfl
example : successor ⟨(2, 2), by simp [snake, onSet]⟩ = (2, 1) := rfl

end MathlibExtTest.Logic.Snake
