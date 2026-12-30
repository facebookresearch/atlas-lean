/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SteinerTreeK33FreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to unit-weight Steiner tree on K₃,₃-free graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.SteinerTreeK33FreeHardness

open MetaMathlibExt.Complexity.NPComplete.SteinerTreeK33Free
open Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary Cslib.CookLevin

-- With two incident edges, the common endpoint can connect both terminals at cost two.
example : output (3, [(0, 1), (1, 2)], 1) =
    (5, [(0, 3, 1), (1, 3, 1), (1, 4, 1), (2, 4, 1)], [3, 4], 2) := by
  decide

-- The empty conjunction is true. A single empty clause is false. The empty string is malformed.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    steinerTreeK33FreeDec (f (encodeCNF [])) = true ∧
    steinerTreeK33FreeDec (f (encodeCNF [[]])) = false ∧ steinerTreeK33FreeDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_steinerTreeK33Free
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => false, by simp⟩
  · rw [Bool.eq_false_iff, Ne, satDec_encodeCNF]
    simp [CNFSat]
  · exact satDec_of_decodeCNF_eq_none rfl

example : NPHard steinerTreeK33FreeDec :=
  .of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_steinerTreeK33Free

end CSLibExtTest.Complexity.NPComplete.SteinerTreeK33FreeHardness
