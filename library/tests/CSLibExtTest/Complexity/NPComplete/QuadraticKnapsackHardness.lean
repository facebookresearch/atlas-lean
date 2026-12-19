/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.QuadraticKnapsackHardness

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticKnapsack

open BitstringEncoding Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec quadraticKnapsackDec :=
  satDec_polyManyOneRed_quadraticKnapsack

-- With no numbers and target zero the switch alone fits the positive capacity.
example : transform (encodeSS [] 0) =
    bitEncode (([1], 1, [[0]], 0) : QuadraticKnapsackInstance) := transform_encode [] 0

-- A zero gets positive weight. Both copies of 3 are needed, but only the switch row pays.
example : transform (encodeSS [0, 3, 3] 6) = bitEncode
    (([1, 1, 6, 6], 13, [[0, 0, 3, 3], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], 6) :
      QuadraticKnapsackInstance) := transform_encode [0, 3, 3] 6

example : QuadraticKnapsackFeasible (fromSum [0, 3, 3] 6) :=
  ⟨{0, 2, 3}, by decide, by decide, by decide⟩

-- The fixed no-instance used by the vertex-cover reduction stays a no-instance.
example : quadraticKnapsackDec (transform noSS) = false := by
  rw [noSS, ← transform_correct, Bool.eq_false_iff]
  simp [subsetSumDec_encodeSS_eq_true]

end MetaMathlibExt.Complexity.NPComplete.QuadraticKnapsack
