/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MonopolarGraphRecognitionHardness
import CSLibExt.Complexity.NPComplete.MonopolarGraphRecognitionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for SAT to MONOPOLAR GRAPH RECOGNITION -/

namespace CSLibExtTest.Complexity.NPComplete.MonopolarGraphRecognitionHardness

open MetaMathlibExt.Complexity.NPComplete.MonopolarGraphRecognition
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : Cslib.Complexity.NPComplete monopolarGraphRecognitionDec :=
  .mk monopolarGraphRecognition_mem_NP
    (.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_monopolarGraphRecognition)

-- One map accepts the empty conjunction and rejects an empty clause and a truncated input.
example : ∃ F : List Bool → List Bool, Cslib.Complexity.IsPolyTime F ∧
    monopolarGraphRecognitionDec (F (encodeCNF [])) = true ∧
    monopolarGraphRecognitionDec (F (encodeCNF [[]])) = false ∧
    monopolarGraphRecognitionDec (F [true]) = false := by
  obtain ⟨F, hF, h⟩ := satDec_polyManyOneRed_monopolarGraphRecognition
  refine ⟨F, hF, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => false, by simp⟩
  · rw [← Bool.not_eq_true, satDec_encodeCNF]
    exact fun ⟨_, hv⟩ => by simpa using hv [] (by simp)
  · exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.MonopolarGraphRecognitionHardness
