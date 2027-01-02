/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowHardness
import CSLibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # The public reduction to undirected two-commodity integral flow -/

namespace CSLibExtTest.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlow

open Cslib.CookLevin Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlow

-- One map must handle the malformed input, both zero-vertex cases, and a conflict.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    undirectedTwoCommodityIntegralFlowDec (f []) = false ∧
    undirectedTwoCommodityIntegralFlowDec (f (encodeCNF [])) = true ∧
    undirectedTwoCommodityIntegralFlowDec (f (encodeCNF [[]])) = false ∧
    undirectedTwoCommodityIntegralFlowDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_undirectedTwoCommodityIntegralFlow
  refine ⟨f, hp, ?_, ?_, ?_, ?_⟩ <;> rw [← hf]
  · exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl
  · exact (DenseSAT.ToBinary.satDec_encodeCNF []).mpr ⟨fun _ => false, by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    simp [CNFSat]
  · rw [Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    simp [CNFSat]

-- The hardness direction composes with Cook–Levin and the existing membership result.
example : NPComplete undirectedTwoCommodityIntegralFlowDec :=
  NPComplete.mk undirectedTwoCommodityIntegralFlow_mem_NP
    (NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_undirectedTwoCommodityIntegralFlow)

end CSLibExtTest.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlow
