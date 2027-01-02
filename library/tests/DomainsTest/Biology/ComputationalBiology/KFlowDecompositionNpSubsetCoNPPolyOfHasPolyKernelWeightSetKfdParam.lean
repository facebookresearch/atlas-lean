/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.KFlowDecompositionNpSubsetCoNPPolyOfHasPolyKernelWeightSetKfdParam
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Polynomial kernels for U-k-Flow Decomposition

The kernel hypothesis gives polynomial advice for the complement of SUBSET-SUM.
Two single-arc instances check the exact sum condition on allowed weights.
-/

namespace DomainsTest.Biology.ComputationalBiology
namespace KFlowDecompositionNpSubsetCoNPPolyOfHasPolyKernelWeightSetKfdParam

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MetaMathlibExt.BitstringEncoding
open WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted

example (hk : HasPolyKernel weightSetKfdParam) :
    Cslib.Complexity.Karp.subsetSumDecᶜ ∈ NPPoly :=
  np_subset_coNPPoly_of_hasPolyKernel_weightSetKfdParam hk
    Cslib.Complexity.Karp.subsetSumDec_mem_NP

example :
    weightSetKfdParam (bitEncode (((0, 1, [((0, 1), 7)]) : NetworkCode), [2, 5])) 2 = true := by
  apply (weightSetKfdParam_single_arc_iff 7 [2, 5] 2).mpr
  refine ⟨![2, 5], ?_, by decide⟩
  intro i
  fin_cases i <;> decide

example :
    weightSetKfdParam (bitEncode (((0, 1, [((0, 1), 8)]) : NetworkCode), [2, 5])) 2 = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨w, hw, hv⟩ := (weightSetKfdParam_single_arc_iff 8 [2, 5] 2).mp h
  simp only [Fin.sum_univ_two] at hv
  have h₀ := (hw 0).2
  have h₁ := (hw 1).2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h₀ h₁
  omega

end KFlowDecompositionNpSubsetCoNPPolyOfHasPolyKernelWeightSetKfdParam
end DomainsTest.Biology.ComputationalBiology
