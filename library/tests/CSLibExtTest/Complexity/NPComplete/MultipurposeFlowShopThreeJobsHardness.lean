/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobsHardness
import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests of the reduction from SAT to MPM FLOW SHOP WITH THREE JOBS
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipurposeFlowShopThreeJobsHardness

open Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobs

/-- Membership in NP and the reduction concern the same decision problem, so it is
NP-complete. -/
example : NPComplete multipurposeFlowShopThreeJobsDec :=
  NPComplete.mk multipurposeFlowShopThreeJobs_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_multipurposeFlowShopThreeJobs)

/-- One reduction accepts the empty formula and a satisfiable formula with a forced assignment. It
rejects a contradiction that needs all three of its clauses, a formula with an empty clause and a
bit string that is not the code of a formula. -/
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    multipurposeFlowShopThreeJobsDec (f (encodeCNF [])) = true ∧
    multipurposeFlowShopThreeJobsDec
      (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    multipurposeFlowShopThreeJobsDec
      (f (encodeCNF [[(0, true), (1, true)], [(0, false)], [(1, false)]])) = false ∧
    multipurposeFlowShopThreeJobsDec (f (encodeCNF [[(0, true)], []])) = false ∧
    multipurposeFlowShopThreeJobsDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multipurposeFlowShopThreeJobs
  refine ⟨f, hf, ?_⟩
  have malformed : satDec [true] = false := satDec_of_decodeCNF_eq_none rfl
  simp only [← h, ← Bool.not_eq_true, satDec_encodeCNF, malformed]
  refine ⟨⟨fun _ => true, by simp⟩, ⟨(· == 1), by simp⟩, ?_, ?_, by simp⟩ <;> rintro ⟨v, hv⟩ <;>
    simp at hv
  obtain ⟨⟨x, ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩⟩, h₂, h₃⟩ := hv <;> simp_all

end CSLibExtTest.Complexity.NPComplete.MultipurposeFlowShopThreeJobsHardness
