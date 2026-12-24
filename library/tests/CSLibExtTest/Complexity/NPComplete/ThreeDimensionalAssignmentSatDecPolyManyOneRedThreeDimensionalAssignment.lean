/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeDimensionalAssignmentSatDecPolyManyOneRedThreeDimensionalAssignment
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Acceptance and rejection for SAT to three-dimensional assignment -/

namespace CSLibExtTest.Complexity.NPComplete.ThreeDimensionalAssignmentSatDecPolyManyOneRedThreeDimensionalAssignment

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalAssignment

private def satisfiable : CNF := [[(0, true), (1, false)], [(0, false)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    threeDimensionalAssignmentDec (f (encodeCNF satisfiable)) = true ∧
    threeDimensionalAssignmentDec (f (encodeCNF contradictory)) = false ∧
    threeDimensionalAssignmentDec (f [true]) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_threeDimensionalAssignment
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    refine ⟨fun _ => false, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨1, false, by simp, rfl⟩
    · have : c = [(0, false)] := List.mem_singleton.mp hc
      subst c
      exact ⟨0, false, by simp, rfl⟩
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    obtain ⟨i, b, hm, hb⟩ := ha [(0, true)] (by simp [contradictory])
    obtain ⟨j, d, hm', hd⟩ := ha [(0, false)] (by simp [contradictory])
    simp at hm hm'
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨rfl, rfl⟩ := hm'
    simp_all
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.ThreeDimensionalAssignmentSatDecPolyManyOneRedThreeDimensionalAssignment
