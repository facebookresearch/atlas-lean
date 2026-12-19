/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranOpxGridIsBigO
import Mathlib.Tactic.NormNum

/-!
# Tests for the continuous Turán upper bound of a grid

The examples cover empty coordinate sets and irregularly spaced grids with one, two,
three, and four columns.
-/

namespace MathlibExtTest.Combinatorics.ContinuousTuranOpxGridIsBigO

open MetaMathlibExt

example :
    (fun n : ℕ => opx n ((∅ : Set ℝ) ×ˢ ({0, 1, 7} : Set ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (2 : ℝ)) := by
  simpa using opx_grid_isBigO ∅ ({0, 1, 7} : Finset ℝ)

example :
    (fun n : ℕ => opx n (({-3, 0, 4, 9} : Set ℝ) ×ˢ (∅ : Set ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (7 / 4 : ℝ)) := by
  convert opx_grid_isBigO ({-3, 0, 4, 9} : Finset ℝ) ∅ using 1 <;> norm_num

example :
    (fun n : ℕ => opx n (({-3} : Set ℝ) ×ˢ ({0, 1, 7} : Set ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ)) := by
  convert opx_grid_isBigO ({-3} : Finset ℝ) ({0, 1, 7} : Finset ℝ) using 1 <;> norm_num

example :
    (fun n : ℕ => opx n (({-3, 4} : Set ℝ) ×ˢ ({0, 1, 7} : Set ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  convert opx_grid_isBigO ({-3, 4} : Finset ℝ) ({0, 1, 7} : Finset ℝ) using 1 <;> norm_num

example :
    (fun n : ℕ => opx n (({-3, 0, 4} : Set ℝ) ×ˢ ({0, 1, 7, 9} : Set ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) := by
  convert opx_grid_isBigO ({-3, 0, 4} : Finset ℝ) ({0, 1, 7, 9} : Finset ℝ) using 1 <;> norm_num

example :
    (fun n : ℕ => opx n (({-3, 0, 4, 9} : Set ℝ) ×ˢ ({-2, 0, 1, 7, 11} : Set ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (7 / 4 : ℝ)) := by
  convert opx_grid_isBigO ({-3, 0, 4, 9} : Finset ℝ)
    ({-2, 0, 1, 7, 11} : Finset ℝ) using 1 <;> norm_num

end MathlibExtTest.Combinatorics.ContinuousTuranOpxGridIsBigO
