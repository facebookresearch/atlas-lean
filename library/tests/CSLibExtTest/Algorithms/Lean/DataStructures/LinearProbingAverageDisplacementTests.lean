/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.LinearProbingAverageDisplacement
public meta import CSLibExt.Algorithms.Lean.DataStructures.LinearProbingAnalysis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic

/-! # Tests for the average displacement of linear probing in a fixed table -/

namespace Cslib.Algorithms.Lean.LinearProbingAverageDisplacementTests

open scoped BigOperators

open LinearProbing

-- Occupied cells 1 and 3 of four: the displacements from cells 0, 1, 2, 3 are 0, 1, 0, 1, and
-- the gaps after the free cells 0 and 2 are both 1, so the block formula gives (2 + 2) / 8.
#guard (List.finRange 4).map (displacement ({1, 3} : Finset (Fin 4))) = [0, 1, 0, 1]

-- Occupied cells 1 and 2 of four: the displacements are 0, 2, 1, 0, with gaps 2 and 0.
#guard (List.finRange 4).map (displacement ({1, 2} : Finset (Fin 4))) = [0, 2, 1, 0]

-- Occupied cells 1, 3 and 4 of five, scanned across the end of the table from cell 3.
#guard (List.finRange 5).map (displacement ({1, 3, 4} : Finset (Fin 5))) = [0, 1, 0, 2, 1]

private theorem card_compl_four : (({1, 3} : Finset (Fin 4))ᶜ).card = 2 := by decide

private theorem card_compl_five : (({1, 3, 4} : Finset (Fin 5))ᶜ).card = 2 := by decide

-- Two free cells among four: `N = 4`, `k = 2` and `x = 2`, so the bound is `1/2`.
example : (1 : ℝ) / 2 ≤ 𝔼 h, (displacement ({1, 3} : Finset (Fin 4)) h : ℝ) := by
  have h := sub_one_div_two_le_expect_displacement (S := ({1, 3} : Finset (Fin 4)))
    ⟨0, by decide⟩ (x := 2) (by rw [card_compl_four]; norm_num)
  linarith

-- The bound of order `x` at `x = 2`.
example : (2 : ℝ) / 4 ≤ 𝔼 h, (displacement ({1, 3} : Finset (Fin 4)) h : ℝ) :=
  div_four_le_expect_displacement (S := ({1, 3} : Finset (Fin 4))) ⟨0, by decide⟩ (x := 2)
    (by rw [card_compl_four]; norm_num) le_rfl

-- The equality case at `x = 2` asks for both gaps to be `1`.
example : 𝔼 h, (displacement ({1, 3} : Finset (Fin 4)) h : ℝ) = (2 - 1) / 2 ↔
    ∀ f ∈ ({1, 3} : Finset (Fin 4))ᶜ, (displacement {1, 3} (finRotate 4 f) : ℝ) = 2 - 1 :=
  expect_displacement_eq_sub_one_div_two_iff ⟨0, by decide⟩ (by rw [card_compl_four]; norm_num)

-- Two free cells among five: `N - k = 3 = 2 * 1 + 1`, so `q = 1`, `r = 1`, and the bound among
-- integer gaps is `(2 * 1 * 2 + 2 * 1 * 2) / 10 = 4/5`, attained by the gaps 1 and 2 above.
example : (4 : ℝ) / 5 ≤ 𝔼 h, (displacement ({1, 3, 4} : Finset (Fin 5)) h : ℝ) := by
  have h := (balanced_le_expect_displacement (S := ({1, 3, 4} : Finset (Fin 5)))
    ⟨0, by decide⟩ (q := 1) (r := 1) (by rw [card_compl_five]) (by rw [card_compl_five])).1
  rw [card_compl_five] at h
  norm_num at h
  linarith

end Cslib.Algorithms.Lean.LinearProbingAverageDisplacementTests
