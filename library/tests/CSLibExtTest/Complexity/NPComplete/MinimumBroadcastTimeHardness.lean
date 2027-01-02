/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! Tests for the SAT reduction to MINIMUM BROADCAST TIME. -/

namespace CSLibExtTest.Complexity.NPComplete.MinimumBroadcastTime

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime

/-- The empty conjunction is satisfiable, but an empty clause and an empty input are rejected. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    minimumBroadcastTimeDec (f (encodeCNF [])) = true ∧
    minimumBroadcastTimeDec (f (encodeCNF [[]])) = false ∧
    minimumBroadcastTimeDec (f []) = false := by
  obtain ⟨f, ht, hf⟩ := satDec_polyManyOneRed_minimumBroadcastTime
  refine ⟨f, ht, ?_, ?_, ?_⟩ <;> rw [← hf]
  · rw [satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.MinimumBroadcastTime
