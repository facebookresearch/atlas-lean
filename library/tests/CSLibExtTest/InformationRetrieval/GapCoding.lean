/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationRetrieval.GapCoding

open Cslib.InformationRetrieval
open Cslib.Algorithms.Lean.Parallel.PrefixSum

example : gaps [] = [] ∧ prefixSums [] = [] := ⟨gaps_nil, prefixSums_nil⟩

example : gaps [0] = [0] ∧ prefixSums [7] = [7] := by simp [gaps, prefixSums]

-- After the descent from 9 to 2, the next difference starts at 2.
example : gaps [9, 2, 5, 5, 0, 1] = [9, 0, 3, 0, 0, 1] := by decide

example : ((gaps [9, 2, 5])[2]'(by decide) : ℤ) = 5 - 2 :=
  intCast_getElem_gaps_succ [9, 2, 5] 1 (by decide) (by decide)

example : prefixSums [0, 4, 0, 1] = [0, 4, 4, 5] := by simp [prefixSums]

-- The inclusive product in additive notation stops before the last input.
example :
    (prefixProd (fun j => Multiplicative.ofAdd ([2, 3, 4, 7].getD j 0)) 2).toAdd = 9 := by
  rw [← getElem_prefixSums_eq_prefixProd [2, 3, 4, 7] 2 (by decide)]
  rw [getElem_prefixSums] <;> decide
