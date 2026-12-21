/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SerialBatchingWeightedCompletionReduction
import CSLibExt.Computability.Complexity.Karp.SubsetSum

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedCompletion

open BitstringEncoding Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    serialBatchingWeightedCompletionDec :=
  satDec_polyManyOneRed_serialBatchingWeightedCompletion

-- The zero target has an empty binary payload. It still gives positive setup and two pads.
example : writeInstance (encodeSS [] 0) = bitEncode
    ((16, [(16, 16), (2, 2), (2, 2)], 716) : SerialBatchingWeightedCompletionInstance) := by
  rw [writeInstance_encode]
  rfl

-- Equal occurrences can be separated, but the single job of the same total cannot be split.
example : SerialBatchingWeightedCompletionFeasible (gadget [2, 2] 2 8) := by
  apply (gadget_iff _ _ _ (by decide) (by decide)).mpr
  exact ⟨[2], (List.Sublist.refl [2]).cons 2, rfl⟩

example : ¬ SerialBatchingWeightedCompletionFeasible (gadget [4] 2 8) := by
  rw [gadget_iff _ _ _ (by decide) (by decide)]
  rintro ⟨s, hs, he⟩
  rcases List.sublist_cons_iff.mp hs with h | ⟨r, rfl, _⟩
  · simp [List.sublist_nil.mp h] at he
  · rw [List.sum_cons] at he
    omega

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedCompletion
