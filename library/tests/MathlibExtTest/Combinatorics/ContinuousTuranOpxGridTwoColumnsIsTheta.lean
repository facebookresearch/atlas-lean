/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranOpxGridTwoColumnsIsTheta
import Mathlib.Data.Finset.Card

/-!
# Tests for the continuous Turán number of a two-column grid

Apply `opx_grid_two_columns_isTheta` to the non-degenerate grid `{0, 1} × {0, 1, 2}`
and record the upper and lower asymptotic bounds it yields.

Statements from Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024),
Article A1, Corollary 3.7, first sentence.
-/

namespace MathlibExtTest.Combinatorics.ContinuousTuranOpxGridTwoColumnsIsTheta

private theorem card_x : ({0, 1} : Finset ℝ).card = 2 := by
  rw [Finset.card_insert_of_notMem (by norm_num [Finset.mem_singleton]),
    Finset.card_singleton]

private theorem card_y : ({0, 1, 2} : Finset ℝ).card = 3 := by
  have h1 : (1 : ℝ) ∉ ({2} : Finset ℝ) := by norm_num [Finset.mem_singleton]
  have h0 : (0 : ℝ) ∉ ({1, 2} : Finset ℝ) := by
    norm_num [Finset.mem_insert, Finset.mem_singleton]
  rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
    Finset.card_singleton]

private theorem card_y_le : 2 ≤ ({0, 1, 2} : Finset ℝ).card := by
  rw [card_y]; norm_num

example : (fun n : ℕ => MetaMathlibExt.opx n ((({0, 1} : Finset ℝ) : Set ℝ) ×ˢ
    (({0, 1, 2} : Finset ℝ) : Set ℝ))) =Θ[Filter.atTop]
    (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
  MetaMathlibExt.opx_grid_two_columns_isTheta card_x card_y_le

example : (fun n : ℕ => MetaMathlibExt.opx n ((({0, 1} : Finset ℝ) : Set ℝ) ×ˢ
    (({0, 1, 2} : Finset ℝ) : Set ℝ))) =O[Filter.atTop]
    (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
  (MetaMathlibExt.opx_grid_two_columns_isTheta card_x card_y_le).isBigO

example : (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) =O[Filter.atTop]
    (fun n : ℕ => MetaMathlibExt.opx n ((({0, 1} : Finset ℝ) : Set ℝ) ×ˢ
      (({0, 1, 2} : Finset ℝ) : Set ℝ))) :=
  (MetaMathlibExt.opx_grid_two_columns_isTheta card_x card_y_le).symm.isBigO

end MathlibExtTest.Combinatorics.ContinuousTuranOpxGridTwoColumnsIsTheta
