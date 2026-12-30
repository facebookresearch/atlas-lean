/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PrecedenceWeightedCompletionHardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion

open BitstringEncoding Partition

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    precedenceWeightedCompletionDec :=
  satDec_polyManyOneRed_precedenceWeightedCompletion

-- Even the empty list has the common job, but its weight is zero.
example : output (bitEncode ([] : List ℕ)) = ([(1, 0)], [], 0) := by
  rw [output_encode]
  rfl

-- Equal entries have separate precedence edges and can straddle the common job.
example : output (bitEncode ([1, 1] : List ℕ)) =
    ([(1, 4), (1, 4), (0, 264), (0, 264), (33, 0)],
      [(0, 2), (1, 3), (4, 2), (4, 3)], 18380) := by
  rw [output_encode]
  rfl

example : PrecedenceWeightedCompletionFeasible (target [1, 1]) :=
  complete _ ⟨[1], (List.Sublist.refl [1]).cons 1, rfl⟩

-- Bad SUBSET-SUM framing maps to the singleton [1], whose total is odd.
example : ¬PrecedenceWeightedCompletionFeasible (output (reduceFromSubsetSum [])) := by
  rw [show reduceFromSubsetSum [] = bitEncode ([1] : List ℕ) from rfl, output_encode]
  intro hf
  obtain ⟨ys, _, hy⟩ := sound _ hf
  simp only [List.sum_cons, List.sum_nil] at hy
  omega

end MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion
