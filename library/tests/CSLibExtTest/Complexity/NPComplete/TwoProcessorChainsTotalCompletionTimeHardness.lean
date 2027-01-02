/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTimeHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.Karp.ColorComplete

/-! # Tests of the reduction to two processors with chains and total completion time -/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTime

open Cslib.CookLevin Cslib.Complexity.Karp Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTime

example : Cslib.Complexity.PolyManyOneRed satDec twoProcessorChainsTotalCompletionTimeDec :=
  satDec_polyManyOneRed_twoProcessorChainsTotalCompletionTime

-- A size-three block consists of a long job and two unit jobs in the same chain.
example : instanceOf [((0, 1), 3)] =
    (2, [(4, 1), (1, 1), (1, 1)], 10, [(0, 1), (0, 2), (1, 2)]) := by decide

-- An isolated row supplies three passes even in the absence of edges.
example : clock (rows []) =
    [((4, 0), 27), ((4, 0), 12), ((4, 0), 40), ((4, 0), 12),
     ((4, 0), 27), ((4, 0), 12), ((4, 0), 40), ((4, 0), 12),
     ((4, 0), 27), ((4, 0), 12), ((4, 0), 40), ((4, 0), 12), ((4, 0), 12)] := by decide

private theorem result (x : List Bool) :
    twoProcessorChainsTotalCompletionTimeDec (build (reduceCol x)) = satDec x := by
  obtain ⟨n, es, he, hb⟩ :=
    MetaMathlibExt.Complexity.NPComplete.GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, he, build_correct hb]

example : twoProcessorChainsTotalCompletionTimeDec (build (reduceCol (encodeCNF []))) = true := by
  rw [result, satDec_encodeCNF]
  exact ⟨fun _ => true, by simp⟩

example : twoProcessorChainsTotalCompletionTimeDec (build (reduceCol (encodeCNF [[]]))) =
    false := by
  rw [result, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  rintro ⟨v, hv⟩
  simpa using hv [] (by simp)

example : twoProcessorChainsTotalCompletionTimeDec (build (reduceCol [true])) = false := by
  rw [result]; exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTime
