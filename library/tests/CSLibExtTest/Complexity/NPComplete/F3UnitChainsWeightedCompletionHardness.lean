/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.F3UnitChainsWeightedCompletionHardness

/-!
# Tests for the reduction to three-machine weighted completion
-/

namespace CSLibExtTest.Complexity.NPComplete.F3UnitChainsWeightedCompletionHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open F3UnitChainsWeightedCompletion UnitFlowShopChainsWeightedCompletion
open Cslib.Complexity

example : PolyManyOneRed Cslib.CookLevin.satDec f3UnitChainsWeightedCompletionDec :=
  satDec_polyManyOneRed_f3UnitChainsWeightedCompletion

-- The two-to-three machine reduction rejects undecodable input and an arc outside
-- an empty job list, while accepting the empty instance with zero budget.
example : ∃ r : List Bool → List Bool, IsPolyTime r ∧
    f3UnitChainsWeightedCompletionDec (r []) = false ∧
    f3UnitChainsWeightedCompletionDec
      (r (bitEncode (([], [], 0) : F3UnitChainsWeightedCompletionInstance))) = true ∧
    f3UnitChainsWeightedCompletionDec
      (r (bitEncode (([], [(0, 0)], 0) : F3UnitChainsWeightedCompletionInstance))) = false := by
  classical
  obtain ⟨r, h, hr⟩ := unitFlowShopChainsWeightedCompletionDec_polyManyOneRed_f3
  refine ⟨r, h, ?_, ?_, ?_⟩
  · rw [← hr, unitFlowShopChainsWeightedCompletionDec]
    rfl
  · rw [← hr, unitFlowShopChainsWeightedCompletionDec, bitDecode_bitEncode]
    apply decide_eq_true
    constructor
    · simp [TwoProcessorUnitFlowShopChainsTardiness.WellFormed,
        TwoProcessorUnitFlowShopChainsTardiness.Job]
    · exact ⟨fun _ _ => 0, ⟨fun _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
        fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i,
        by simp [TwoProcessorUnitFlowShopChainsTardiness.Job]⟩
  · rw [← hr, unitFlowShopChainsWeightedCompletionDec, bitDecode_bitEncode]
    apply decide_eq_false
    intro h
    exact lt_irrefl 0 (h.1.1 (0,0) (by simp)).1

end CSLibExtTest.Complexity.NPComplete.F3UnitChainsWeightedCompletionHardness
