/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobsSatDecPolyManyOneRedRobotFlowShopThreeMachinesWeightedLateJobs
import CSLibExt.Computability.Complexity.DenseToBinary

open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobs
open Cslib.Complexity Cslib.CookLevin

-- Test the same reduction on two unit clauses, varying the second polarity.
-- A truncated prefix must also produce a no-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ b : Bool, robotFlowShopThreeMachinesWeightedLateJobsDec
      (f (encodeCNF [[(7, true)], [(7, b)]])) = b) ∧
    robotFlowShopThreeMachinesWeightedLateJobsDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_robotFlowShopThreeMachinesWeightedLateJobs
  refine ⟨f, hf, ?_, ?_⟩
  · intro b
    rw [← h, Bool.eq_iff_iff, DenseSAT.ToBinary.satDec_encodeCNF]
    constructor
    · rintro ⟨v, hv⟩
      have ht : v 7 = true := by simpa [and_assoc] using hv [(7, true)] (by simp)
      have hb : v 7 = b := by simpa [and_assoc] using hv [(7, b)] (by simp)
      exact hb.symm.trans ht
    · rintro rfl
      exact ⟨fun _ => true, by simp⟩
  · have bad : [true] ∉ SATLang := by
      rintro ⟨φ, he, _⟩
      have hd := decodeCNF_encodeCNF φ
      rw [he] at hd
      change none = some φ at hd
      contradiction
    rw [← h, satDec, ite_eq_right bad]
