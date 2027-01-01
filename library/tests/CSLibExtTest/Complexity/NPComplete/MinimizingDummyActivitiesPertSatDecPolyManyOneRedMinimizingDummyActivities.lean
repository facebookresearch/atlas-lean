/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimizingDummyActivitiesPertSatDecPolyManyOneRedMinimizingDummyActivities
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT reduction tests for minimizing dummy activities

A single reduction preserves acceptance of a satisfiable formula and rejection of a
contradictory formula and of a truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete

namespace MinimizingDummyActivitiesPertSatDecPolyManyOneRedMinimizingDummyActivities

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MinimizingDummyActivitiesPert

private def satisfiable : CNF := [[(0, true), (1, true)], [(0, false), (1, true)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    minimizingDummyActivitiesDec (f (encodeCNF satisfiable)) = true ∧
    minimizingDummyActivitiesDec (f (encodeCNF contradictory)) = false ∧
    minimizingDummyActivitiesDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minimizingDummyActivities
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> exact ⟨1, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [contradictory, CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MinimizingDummyActivitiesPertSatDecPolyManyOneRedMinimizingDummyActivities

end CSLibExtTest.Complexity.NPComplete
