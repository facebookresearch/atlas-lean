/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsHardness
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction to DIRECTED DISJOINT CONNECTING PATHS with `k = 2` -/

namespace CSLibExtTest.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsHardness

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPaths

-- With membership in NP, the reduction gives NP-completeness.
example : NPComplete directedTwoDisjointConnectingPathsDec :=
  NPComplete.mk directedTwoDisjointConnectingPaths_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_directedTwoDisjointConnectingPaths)

-- One reduction must answer an input that is no formula, the empty formula, an empty clause, and
-- opposite literals in one clause or in two.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    directedTwoDisjointConnectingPathsDec (f []) = false ∧
    directedTwoDisjointConnectingPathsDec (f (encodeCNF [])) = true ∧
    directedTwoDisjointConnectingPathsDec (f (encodeCNF [[]])) = false ∧
    directedTwoDisjointConnectingPathsDec (f (encodeCNF [[(0, true), (0, false)]])) = true ∧
    directedTwoDisjointConnectingPathsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_directedTwoDisjointConnectingPaths
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl
  · exact (DenseSAT.ToBinary.satDec_encodeCNF _).mpr ⟨fun _ => false, by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    simp [CNFSat]
  · exact (DenseSAT.ToBinary.satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    simp [CNFSat]

end CSLibExtTest.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsHardness
