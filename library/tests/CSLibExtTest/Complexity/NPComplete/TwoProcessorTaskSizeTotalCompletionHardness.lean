/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletionHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the two-processor scheduling reduction

Check hardness transfer and, following `CSLibExtTest.Complexity.NPComplete.BinaryCsp`, use
one map for positive, negative and malformed inputs. Here the empty conjunction is true,
but a conjunction with an empty clause is false.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletion

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletion

example : Cslib.Complexity.NPHard twoProcessorTaskSizeTotalCompletionDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_twoProcessorTaskSizeTotalCompletion

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    twoProcessorTaskSizeTotalCompletionDec (f (encodeCNF [])) = true ∧
    twoProcessorTaskSizeTotalCompletionDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → twoProcessorTaskSizeTotalCompletionDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoProcessorTaskSizeTotalCompletion
  refine ⟨f, hf, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)

end CSLibExtTest.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletion
