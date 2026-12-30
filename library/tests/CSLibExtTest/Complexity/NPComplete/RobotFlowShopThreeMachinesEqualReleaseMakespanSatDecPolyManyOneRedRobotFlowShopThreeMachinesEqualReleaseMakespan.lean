/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespanSatDecPolyManyOneRedRobotFlowShopThreeMachinesEqualReleaseMakespan
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to three-machine robot flow-shop makespan with release dates
-/

open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespan
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The empty source is feasible, but the target requires at least one job.
example : extend (0, [], 0) = ([(0, 0, 0)], 1, 3) := rfl

-- A zero processing time and a zero first transport both acquire a tick.
example : extend (0, [0, 4], 4) = ([(1, 0, 0), (29, 0, 0)], 1, 35) := rfl

-- An empty formula, a formula with an empty clause, and a truncated input.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    robotFlowShopThreeMachinesEqualReleaseMakespanDec (f (encodeCNF [])) = true ∧
    robotFlowShopThreeMachinesEqualReleaseMakespanDec (f (encodeCNF [[]])) = false ∧
    robotFlowShopThreeMachinesEqualReleaseMakespanDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_robotFlowShopThreeMachinesEqualReleaseMakespan
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl
