/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SteinerTreeLineGraphsSatDecPolyManyOneRedSteinerTreeLineGraphs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Checks for the line-graph Steiner tree decision problem -/

namespace CSLibExtTest.Complexity.NPComplete
namespace SteinerTreeLineGraphsSatDecPolyManyOneRedSteinerTreeLineGraphs

open MetaMathlibExt.Complexity.NPComplete.SteinerTreeLineGraphs
open Cslib.CookLevin

example : steinerTreeLineGraphsDec [] = false := rfl

example : Cslib.Complexity.NPHard steinerTreeLineGraphsDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_steinerTreeLineGraphs

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    steinerTreeLineGraphsDec (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    steinerTreeLineGraphsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_steinerTreeLineGraphs
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← he, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    refine ⟨fun x => decide (x = 1), ?_⟩
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨1, true, by simp, rfl⟩
    · exact ⟨0, false, by simp, rfl⟩
  · rw [← he, Bool.eq_false_iff]
    intro h
    rw [Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF] at h
    obtain ⟨v, hv⟩ := h
    have ht := hv [(0, true)] (by simp)
    have hf := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
    obtain ⟨a, b, ⟨rfl, rfl⟩, ht⟩ := ht
    obtain ⟨a, b, ⟨rfl, rfl⟩, hf⟩ := hf
    exact Bool.noConfusion (ht.symm.trans hf)

end SteinerTreeLineGraphsSatDecPolyManyOneRedSteinerTreeLineGraphs
end CSLibExtTest.Complexity.NPComplete
