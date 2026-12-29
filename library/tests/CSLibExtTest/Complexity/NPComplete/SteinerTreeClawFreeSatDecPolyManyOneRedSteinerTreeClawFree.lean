/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SteinerTreeClawFreeSatDecPolyManyOneRedSteinerTreeClawFree
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Acceptance preservation for SAT to claw-free Steiner tree -/

namespace CSLibExtTest.Complexity.NPComplete
namespace SteinerTreeClawFreeSatDecPolyManyOneRedSteinerTreeClawFree

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.SteinerTreeClawFree
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

private theorem reduction_examples :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧
      steinerTreeClawFreeDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
      steinerTreeClawFreeDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      steinerTreeClawFreeDec (f [true]) = false := by
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_steinerTreeClawFree
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hm, hb⟩ := hv [(0, true)] (by simp)
    obtain ⟨y, c, hn, hc⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hm hn
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨rfl, rfl⟩ := hn
    simp [hb] at hc
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end SteinerTreeClawFreeSatDecPolyManyOneRedSteinerTreeClawFree
end CSLibExtTest.Complexity.NPComplete
