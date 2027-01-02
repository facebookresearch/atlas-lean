/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.KFlowDecompositionNpSubsetCoNPPolyOfHasPolyKernelWeightSetKfrParam
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import Mathlib.Algebra.BigOperators.Fin

/-!
# Polynomial kernels for U-k-Flow Routing

The kernel hypothesis gives polynomial advice for the complements of MONOTONE 3-SAT and 3-SAT,
and, contrapositively, a language in NP outside coNP/poly rules out a polynomial kernel. A
single-arc instance routes the prescribed weights `2` and `5` through an arc of flow `7`.
-/

namespace DomainsTest.Biology.ComputationalBiology
namespace KFlowDecompositionNpSubsetCoNPPolyOfHasPolyKernelWeightSetKfrParam

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork
open MetaMathlibExt.BitstringEncoding
open WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted

example (hk : HasPolyKernel weightSetKfrParam) :
    MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat.monotoneThreeSatDecᶜ ∈ NPPoly :=
  np_subset_coNPPoly_of_hasPolyKernel_weightSetKfrParam hk
    MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat.monotoneThreeSat_npComplete.1

example (hk : HasPolyKernel weightSetKfrParam) : Cslib.Complexity.Karp.sat3Dec ∈ coNPPoly :=
  np_subset_coNPPoly_of_hasPolyKernel_weightSetKfrParam hk
    Cslib.Complexity.Karp.sat3Dec_npComplete.1

example {L : MetaMathlibExt.ComplexityTheory.DecisionProblem} (hL : L ∈ Cslib.Complexity.NP)
    (hc : L ∉ coNPPoly) : ¬ HasPolyKernel weightSetKfrParam := fun hk =>
  hc (np_subset_coNPPoly_of_hasPolyKernel_weightSetKfrParam hk hL)

example : weightSetKfrParam
    (bitEncode (((0, 1, [((0, 1), 7)]) : NetworkCode), [2, 5], [2, 5])) 2 = true := by
  simp only [weightSetKfrParam, bitDecode_bitEncode, decide_eq_true_eq]
  have ht (e : Fin [((0, 1), 7)].length) : arcTail [((0, 1), 7)] e = 0 := by
    rcases e with ⟨_ | n, h⟩
    · rfl
    · simp at h
  have hh (e : Fin [((0, 1), 7)].length) : arcHead [((0, 1), 7)] e = 1 := by
    rcases e with ⟨_ | n, h⟩
    · rfl
    · simp at h
  refine ⟨⟨⟨id, fun e => by simp [ht, hh]⟩, fun e => by simp [hh], fun e => by simp [ht],
    fun e h => (h (ht e)).elim, fun e h => (h (hh e)).elim⟩, rfl, fun u hu => hu,
    fun _ => [⟨0, by simp⟩], ?_⟩
  refine isFlowDecomposition_iff.mpr ⟨fun _ => walk_singleton (ht _) (hh _), fun j => ?_,
    fun e => ?_⟩
  · rcases j with ⟨_ | _ | n, h⟩
    · simp
    · simp
    · simp at h
  · rcases e with ⟨_ | n, h⟩
    · simp [arcFlow, Fin.sum_univ_two]
    · simp at h

end KFlowDecompositionNpSubsetCoNPPolyOfHasPolyKernelWeightSetKfrParam
end DomainsTest.Biology.ComputationalBiology
