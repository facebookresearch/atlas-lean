/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominoTatamiCoveringHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to domino tatami covering
-/

namespace CSLibExtTest.Complexity.NPComplete.DominoTatamiCoveringHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.DominoTatamiCovering

/-- One polynomial-time map distinguishes an empty conjunction from an empty clause
and rejects the empty bit string, which isn't an encoding of either formula. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    dominoTatamiCoveringDec (f (encodeCNF [])) = true ∧
    dominoTatamiCoveringDec (f (encodeCNF [[]])) = false ∧
    dominoTatamiCoveringDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_dominoTatamiCovering
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨_, hs⟩
    simpa using hs [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.DominoTatamiCoveringHardness
