/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitMultiTrackIntervalRecognitionHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the unit multi-track interval reduction
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitMultiTrackIntervalRecognition

open MetaMathlibExt.Complexity.NPComplete.UnitMultiTrackIntervalRecognition
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- At the minimum track count, one map accepts the empty conjunction but rejects
-- both a formula containing an empty clause and the undecodable empty string.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    unitMultiTrackIntervalRecognitionDec 2 (f (encodeCNF [])) = true ∧
    unitMultiTrackIntervalRecognitionDec 2 (f (encodeCNF [[]])) = false ∧
    unitMultiTrackIntervalRecognitionDec 2 (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_unitMultiTrackIntervalRecognition 2 le_rfl
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, satDec_of_decodeCNF_eq_none (x := []) rfl]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, rfl⟩
  rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  simp [CNFSat]

end CSLibExtTest.Complexity.NPComplete.UnitMultiTrackIntervalRecognition
