/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespanSatDecPolyManyOneRedMultiRobotPathPlanningMakespan
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Decision preservation for the multi-robot path planning reduction

One polynomial-time map preserves a satisfiable formula, an unsatisfiable formula,
and a malformed bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace MultiRobotPathPlanningMakespanSatDecPolyManyOneRedMultiRobotPathPlanningMakespan

open Cslib.CookLevin MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    multiRobotPathPlanningMakespanDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) =
      true ∧
    multiRobotPathPlanningMakespanDec
      (f (encodeCNF [[(0, true), (1, true)], [(0, false)], [(1, false)]])) = false ∧
    multiRobotPathPlanningMakespanDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multiRobotPathPlanningMakespan
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h]
    refine (satDec_encodeCNF _).2 ⟨fun _ => true, ?_⟩
    simp
  · rw [← h, Bool.eq_false_iff]
    intro hsat
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).1 hsat
    have h0 : v 0 = false := by simpa using hv [(0, false)] (by simp)
    have h1 : v 1 = false := by simpa using hv [(1, false)] (by simp)
    obtain ⟨r, b, hm, he⟩ := hv [(0, true), (1, true)] (by simp)
    have hm' : (r, b) = (0, true) ∨ (r, b) = (1, true) := by simpa using hm
    rcases hm' with hm' | hm'
    · have ⟨hr, hb⟩ := Prod.mk.inj hm'
      subst r
      subst b
      simp [h0] at he
    · have ⟨hr, hb⟩ := Prod.mk.inj hm'
      subst r
      subst b
      simp [h1] at he
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end MultiRobotPathPlanningMakespanSatDecPolyManyOneRedMultiRobotPathPlanningMakespan
end CSLibExtTest.Complexity.NPComplete
