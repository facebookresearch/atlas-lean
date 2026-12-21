/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumFivePower
import Mathlib.Tactic.FinCases

/-! # Tests for unit-square-weighted zero sums modulo powers of five -/

namespace MetaMathlibExt

open scoped BigOperators

-- The four-term boundary case modulo 5 uses two weights of 4 and two of 1.
example :
    (∀ i : Fin 4, IsUnit (![2, 2, 1, 1] i : ZMod 5)) ∧
      ∑ i : Fin 4, (![2, 2, 1, 1] i : ZMod 5) ^ 2 * ![1, 1, 1, 1] i = 0 := by
  constructor
  · intro i
    fin_cases i
    · exact (ZMod.isUnit_iff_coprime 2 5).mpr (by decide)
    · exact (ZMod.isUnit_iff_coprime 2 5).mpr (by decide)
    · exact isUnit_one
    · exact isUnit_one
  · decide

private def terms : Fin 5 → ZMod 25 := ![1, 1, 1, 1, 5]

-- The same two signs give a sum of 15 modulo 25, not yet zero. Correcting the
-- first root from 2 to 17 gives a unit root with square 14, so the sum is zero.
example :
    (∑ i : Fin 5, (![2, 2, 1, 1, 1] i : ZMod 25) ^ 2 * terms i ≠ 0) ∧
      (∀ i : Fin 5, IsUnit (![17, 2, 1, 1, 1] i : ZMod 25)) ∧
      ∑ i : Fin 5, (![17, 2, 1, 1, 1] i : ZMod 25) ^ 2 * terms i = 0 := by
  refine ⟨by decide, ?_, by decide⟩
  intro i
  fin_cases i
  · exact (ZMod.isUnit_iff_coprime 17 25).mpr (by decide)
  · exact (ZMod.isUnit_iff_coprime 2 25).mpr (by decide)
  · exact isUnit_one
  · exact isUnit_one
  · exact isUnit_one

example : HasWeightedZeroSum (unitSquareSet 25) terms := by
  refine unitSquareWeightedZeroSum_modFivePower_of_four_units 2 5 (by decide) terms ?_
  refine ⟨Finset.univ.erase 4, by decide, ?_⟩
  intro i hi
  fin_cases i
  · exact isUnit_one
  · exact isUnit_one
  · exact isUnit_one
  · exact isUnit_one
  · exact (Finset.notMem_erase 4 _ hi).elim

end MetaMathlibExt
