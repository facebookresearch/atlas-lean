/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.EptGraphRecognitionHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.EptGraphRecognition

open Cslib.Complexity.Karp Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- Repeated pairs give distinct clique vertices, even with an isolated input vertex.
example : WellFormed (build (3, [(0, 1), (0, 1)], 3)) ∧
    EptGraphRecognitionFeasible (build (3, [(0, 1), (0, 1)], 3)) := by
  have h : Good 3 [(0, 1), (0, 1)] := by simp [Good]
  refine ⟨split_wellFormed (witnesses_good h), (reduction_iff h).mpr ?_⟩
  exact (colorable_iff_exists_colProper h).mpr ⟨fun i => if i = 0 then 0 else 1,
    by simp [ColProper]⟩

-- The private witnesses rule out a representation for the four-clique input.
example : ¬EptGraphRecognitionFeasible
    (build (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 3)) := by
  have h : Good 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by simp [Good]
  exact fun hf => not_colorable_noCol ((reduction_iff h).mp hf)

-- One polynomial-time map handles both the empty conjunction and a truncated encoding.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    eptGraphRecognitionDec (f (encodeCNF [])) = true ∧
    eptGraphRecognitionDec (f [true]) = false := by
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_eptGraphRecognition
  refine ⟨f, hp, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => false, by simp⟩
  · exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.EptGraphRecognition
