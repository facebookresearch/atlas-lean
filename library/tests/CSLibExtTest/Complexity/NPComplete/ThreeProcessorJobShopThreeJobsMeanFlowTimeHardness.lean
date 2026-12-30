/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTimeHardness
import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTimeMemNP
import CSLibExt.Computability.Complexity.Karp.ThreeSatCorrect
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the SAT reduction to three-processor job-shop mean flow time with three jobs -/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTime

open BitstringEncoding Cslib.Complexity Cslib.CookLevin
open TwoProcessorJobShopMeanFlowTime (TwoProcessorJobShopMeanFlowTimeFeasible)

-- The two halves of NP-completeness use the same decision problem.
example : NPComplete threeProcessorJobShopThreeJobsMeanFlowTimeDec :=
  NPComplete.mk threeProcessorJobShopThreeJobsMeanFlowTime_mem_NP
    (NPHard.of_polyManyOneRed SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_threeProcessorJobShopThreeJobsMeanFlowTime)

-- One reduction map accepts the empty formula and rejects a formula with an empty clause and a
-- bit string that encodes no formula.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    threeProcessorJobShopThreeJobsMeanFlowTimeDec (f (encodeCNF [])) = true ∧
    threeProcessorJobShopThreeJobsMeanFlowTimeDec (f (encodeCNF [[]])) = false ∧
    threeProcessorJobShopThreeJobsMeanFlowTimeDec (f []) = false := by
  classical
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_threeProcessorJobShopThreeJobsMeanFlowTime
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact ite_eq_left ⟨[], rfl, fun _ => false, by simp⟩
  · refine ite_eq_right ?_
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    simpa using hv [] List.mem_cons_self
  · refine ite_eq_right ?_
    rintro ⟨φ, he, -⟩
    exact Karp.encodeCNF_ne_nil φ he

-- The weights `1, 1` split into two halves, so the three jobs meet the bound.
example : TwoProcessorJobShopMeanFlowTimeFeasible
    (3, [[(10, 1), (25, 3), (10, 1), (10, 3), (45, 2), (10, 1), (25, 3), (10, 1), (10, 3), (45, 2),
      (50, 1)],
      [(50, 2), (10, 1), (25, 3), (10, 1), (10, 3), (45, 2), (10, 1), (25, 3), (10, 1), (10, 3),
        (45, 2), (1, 1)],
      [(29, 1), (1, 3), (29, 1), (1, 3), (400, 1)]], 1164) :=
  feasible_of_partition (as := [1, 1]) (g := 5) rfl ⟨[1], List.sublist_cons_self _ _, rfl⟩

-- The weight `1` does not, so the three jobs, a well-formed instance, do not meet the bound.
example : threeProcessorJobShopThreeJobsMeanFlowTimeDec (bitEncode (((3,
    [[(6, 1), (15, 3), (6, 1), (6, 3), (27, 2), (30, 1)],
      [(30, 2), (6, 1), (15, 3), (6, 1), (6, 3), (27, 2), (1, 1)],
      [(19, 1), (1, 3), (180, 1)]], 458) : JobShopScheduling.JobShopSchedulingInstance))) =
      false := by
  have hw := shop_wellFormed [1] 3
  have hn : ¬ TwoProcessorJobShopMeanFlowTimeFeasible (shop [1] 3) := by
    intro h
    obtain ⟨s, -, hs⟩ := partition_of_feasible rfl h
    change s.sum * 2 = 1 at hs
    omega
  change threeProcessorJobShopThreeJobsMeanFlowTimeDec (bitEncode (shop [1] 3)) = false
  simp [threeProcessorJobShopThreeJobsMeanFlowTimeDec, hw, hn]

-- Weights may be zero, and there may be none.
example : TwoProcessorJobShopMeanFlowTimeFeasible (shop [0] 1) :=
  feasible_of_partition rfl ⟨[], List.nil_sublist _, rfl⟩

example : TwoProcessorJobShopMeanFlowTimeFeasible
    (3, [[(10, 1)], [(10, 2), (1, 1)], [(40, 1)]], 72) :=
  feasible_of_partition (as := []) (g := 1) rfl ⟨[], .slnil, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTime
