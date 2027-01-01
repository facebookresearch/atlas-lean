/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobsSatDecPolyManyOneRedMptFlowShopTwoMachinesUnitChainsLateJobs
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the SAT reduction to multiprocessor-task flow-shop scheduling -/

namespace CSLibExtTest.Complexity.NPComplete
namespace MPTFlowShopTwoMachinesUnitChainsLateJobsSatDecPolyManyOneRedMptFlowShopTwoMachinesUnitChainsLateJobs

open MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobs
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

private def satisfiable : CNF := [[(0, true), (1, false)], [(1, true)]]

private def unsatisfiable : CNF := [[(0, true)], [(0, false)], [(0, true), (1, true)]]

example :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧
      mptFlowShopTwoMachinesUnitChainsLateJobsDec (f (encodeCNF satisfiable)) = true ∧
      mptFlowShopTwoMachinesUnitChainsLateJobsDec (f (encodeCNF unsatisfiable)) = false ∧
      mptFlowShopTwoMachinesUnitChainsLateJobsDec (f [true, true, false]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_mptFlowShopTwoMachinesUnitChainsLateJobs
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, fun C hC => ?_⟩
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    have ht := ha [(0, true)] (by simp [unsatisfiable])
    have hf := ha [(0, false)] (by simp [unsatisfiable])
    simp at ht hf
    simp [ht] at hf
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MPTFlowShopTwoMachinesUnitChainsLateJobsSatDecPolyManyOneRedMptFlowShopTwoMachinesUnitChainsLateJobs
end CSLibExtTest.Complexity.NPComplete
