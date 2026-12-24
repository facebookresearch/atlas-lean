/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3FreeSatDecPolyManyOneRedIndependentDominatingSetTwoP3Free
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction to independent domination in 2P₃-free graphs -/

namespace CSLibExtTest.Complexity.NPComplete
namespace IndependentDominatingSetTwoP3FreeSatDecPolyManyOneRedIndependentDominatingSetTwoP3Free

open MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3Free
open Cslib.CookLevin Cslib.Logic.LegacyPL
open Cslib.Complexity.DenseSAT.ToBinary

example : ∃ r : List Bool → List Bool, Cslib.Complexity.IsPolyTime r ∧
    independentDominatingSetTwoP3FreeDec
      (r (encodeCNF [[(0, true), (1, false)], [(0, false), (1, true)]])) = true ∧
    independentDominatingSetTwoP3FreeDec (r (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    independentDominatingSetTwoP3FreeDec (r [true]) = false := by
  obtain ⟨r, hp, hr⟩ := satDec_polyManyOneRed_independentDominatingSetTwoP3Free
  refine ⟨r, hp, ?_, ?_, ?_⟩
  · rw [← hr, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro C (rfl | rfl)
    · exact ⟨0, true, by simp⟩
    · exact ⟨1, true, by simp⟩
  · rw [← hr, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have hpos := hv [(0, true)] (by simp)
    have hneg := hv [(0, false)] (by simp)
    simp at hpos hneg
    simp_all
  · rw [← hr]
    exact satDec_of_decodeCNF_eq_none (by decide)

end IndependentDominatingSetTwoP3FreeSatDecPolyManyOneRedIndependentDominatingSetTwoP3Free
end CSLibExtTest.Complexity.NPComplete
