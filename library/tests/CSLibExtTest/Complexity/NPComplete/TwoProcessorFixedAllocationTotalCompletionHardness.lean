/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletionHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Fixed allocations and total completion time

The same reduction must accept the empty conjunction, reject an empty clause and reject
an unterminated length prefix.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletion

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletion

example : Cslib.Complexity.NPHard twoProcessorFixedAllocationTotalCompletionDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_twoProcessorFixedAllocationTotalCompletion

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    twoProcessorFixedAllocationTotalCompletionDec (f (encodeCNF [])) = true ∧
    twoProcessorFixedAllocationTotalCompletionDec (f (encodeCNF [[]])) = false ∧
    twoProcessorFixedAllocationTotalCompletionDec (f [true]) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_twoProcessorFixedAllocationTotalCompletion
  refine ⟨f, hf, ?_⟩
  rw [← he, ← he, ← he]
  refine ⟨(satDec_encodeCNF []).mpr ⟨fun _ => true, by simp⟩, ?_,
    satDec_of_decodeCNF_eq_none (by rfl)⟩
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨v, hv⟩ := (satDec_encodeCNF [[]]).mp h
  simpa using hv [] (by simp)

end CSLibExtTest.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletion
