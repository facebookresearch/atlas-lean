/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiCutSatDecPolyManyOneRedMultiCut
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT to MULTI-CUT reduction
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiCut

open Cslib.CookLevin Cslib.Complexity

example : ∃ reduce : List Bool → List Bool, IsPolyTime reduce ∧
    multiCutDec (reduce (encodeCNF [[(0, true)]])) = true ∧
    multiCutDec (reduce (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    multiCutDec (reduce []) = false := by
  obtain ⟨reduce, htime, hcorrect⟩ := satDec_polyManyOneRed_multiCut
  refine ⟨reduce, htime, ?_, ?_, ?_⟩
  · rw [← hcorrect, DenseSAT.ToBinary.satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp only [List.mem_singleton] at hC
    subst C
    exact ⟨0, true, by simp, rfl⟩
  · rw [← hcorrect, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have ht := hv [(0, true)] (by simp)
    have hf := hv [(0, false)] (by simp)
    simp_all
  · rw [← hcorrect]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.MultiCut
