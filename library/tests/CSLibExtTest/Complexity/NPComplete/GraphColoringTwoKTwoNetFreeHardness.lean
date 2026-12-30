/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFreeHardness
import CSLibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to coloring (2K₂, net)-free graphs -/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFree

open Cslib.Complexity Cslib.CookLevin DenseSAT.ToBinary

-- Together with membership in NP, the reduction makes the restricted problem NP-complete.
example : NPComplete graphColoringTwoKTwoNetFreeDec :=
  ⟨graphColoringTwoKTwoNetFree_mem_NP, NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_graphColoringTwoKTwoNetFree⟩

-- One polynomial-time map answers correctly on `p ∧ (p ∨ ¬q)`, on `p ∧ ¬p` and on a string that
-- encodes no formula.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    graphColoringTwoKTwoNetFreeDec (f (encodeCNF [[(0, true)], [(0, true), (1, false)]])) = true ∧
    graphColoringTwoKTwoNetFreeDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    graphColoringTwoKTwoNetFreeDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_graphColoringTwoKTwoNetFree
  refine ⟨f, hf, ?_, ?_, (h _).symm.trans (satDec_of_decodeCNF_eq_none rfl)⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]

end MetaMathlibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFree
