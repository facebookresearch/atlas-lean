/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobsHardness
import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobsMpmFlowShopTwoMachinesUnitChainsLateJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to the two-machine MPM flow shop with unit chains -/

namespace CSLibExtTest.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobsHardness

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobs

-- Membership in NP and the reduction concern the same decision problem.
example : NPComplete mpmFlowShopTwoMachinesUnitChainsLateJobsDec :=
  NPComplete.mk mpmFlowShopTwoMachinesUnitChainsLateJobs_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_mpmFlowShopTwoMachinesUnitChainsLateJobs)

-- One polynomial-time map sends the satisfiable formulas, and no other formula, to
-- yes-instances, and sends a string that encodes no formula to a no-instance.
private theorem exists_map : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ φ, mpmFlowShopTwoMachinesUnitChainsLateJobsDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
    mpmFlowShopTwoMachinesUnitChainsLateJobsDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_mpmFlowShopTwoMachinesUnitChainsLateJobs
  refine ⟨f, hf, fun φ => ?_, ?_⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
  · rw [← h, DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)]

-- The empty formula is satisfiable; the empty clause and `x ∧ ¬x` are not.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    mpmFlowShopTwoMachinesUnitChainsLateJobsDec (f (encodeCNF [])) = true ∧
    mpmFlowShopTwoMachinesUnitChainsLateJobsDec (f (encodeCNF [[]])) = false ∧
    mpmFlowShopTwoMachinesUnitChainsLateJobsDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨f, hf, h, -⟩ := exists_map
  refine ⟨f, hf, (h _).2 ⟨fun _ => false, by simp⟩, ?_, ?_⟩ <;>
    rw [Bool.eq_false_iff, ne_eq, h]
  · rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rintro ⟨v, hv⟩
    simp at hv

end CSLibExtTest.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobsHardness
