/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitTotalTardinessRobotFlowShopUnitTotalTardinessMemNP
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Bounded certificates for total tardiness
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitTotalTardiness

open BitstringEncoding

-- The second job waits for the robot and finishes one unit late.
private abbrev sample : RobotFlowShopUnitTotalTardinessInstance := ([(2, 4), (2, 5)], 1)

private theorem accepts : robotFlowShopUnitTotalTardinessDec (bitEncode sample) = true := by
  simp only [robotFlowShopUnitTotalTardinessDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨trivial, ![![0, 1], ![3, 5]], ![1, 3], ?_, by decide⟩
  unfold RobotFlowShopUnitWeightedTardiness.IsUnitRobotFlowShopSchedule
    UnitFlowShopTransportationDelays.IsUnitFlowShopSchedule
    SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule
  decide

-- One polynomial-time verifier accepts a short schedule certificate and rejects
-- every bounded witness for a truncated input.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode sample).length ∧
      R (bitEncode sample, w) = true) ∧
    ∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false := by
  obtain ⟨p, R, hR, h⟩ := robotFlowShopUnitTotalTardiness_mem_NP
  refine ⟨p, R, hR, (h _).mp accepts, fun w hw => ?_⟩
  have hn : robotFlowShopUnitTotalTardinessDec [true] = false := by
    unfold robotFlowShopUnitTotalTardinessDec
    rfl
  apply Bool.eq_false_iff.mpr
  intro he
  exact Bool.false_ne_true (hn.symm.trans ((h _).mpr ⟨w, hw, he⟩))

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitTotalTardiness
