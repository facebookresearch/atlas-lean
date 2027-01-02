/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Hardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to recognition of weak rectangle visibility graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Hardness

open MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition
open Cslib.Complexity Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

-- The answer is yes for `x₀`, and no for `x₀ ∧ ¬ x₀` and for a bit string that is not a formula.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    weakRectangleVisibilityRecognitionDec (f (encodeCNF [[(0, true)]])) = true ∧
    weakRectangleVisibilityRecognitionDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    weakRectangleVisibilityRecognitionDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_weakRectangleVisibilityRecognition
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · refine Bool.eq_false_iff.mpr fun hs => ?_
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hs
    simp at hv
  · exact satDec_of_decodeCNF_eq_none rfl

-- Membership in NP and the reduction are about the same language, so it is NP-complete.
example : NPComplete weakRectangleVisibilityRecognitionDec :=
  NPComplete.mk weakRectangleVisibilityRecognition_mem_NP
    (NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_weakRectangleVisibilityRecognition)

end CSLibExtTest.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Hardness
