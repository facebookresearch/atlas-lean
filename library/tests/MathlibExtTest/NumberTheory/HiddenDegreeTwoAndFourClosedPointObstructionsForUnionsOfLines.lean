/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HiddenDegreeTwoAndFourClosedPointObstructionsForUnionsOfLines

import Mathlib

open MetaMathlibExt

example (a b c : ℕ)
    (h : ∀ r ∈ ({1, 2, 4, 8} : Finset ℕ),
      (a + (if 2 ∣ r then 2 * b else 0) + (if 4 ∣ r then 4 * c else 0)) * (2 ^ r + 1) ≤
        1 + 2 ^ r + 2 ^ (2 * r) + 2 ^ (3 * r)) :
    a ≤ 5 ∧ a + 2 * b ≤ 17 ∧ a + 2 * b + 4 * c ≤ 257 := by
  have hc := hidden_degree_two_and_four_closed_point_obstructions_for_unions_of_lines.1 a b c
  apply of_decide_eq_true
  apply hc.mp
  intro i
  fin_cases i <;> apply h <;> decide
