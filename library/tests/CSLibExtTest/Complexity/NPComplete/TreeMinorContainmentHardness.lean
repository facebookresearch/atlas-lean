/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TreeMinorContainmentHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Testing the reduction to TREE MINOR CONTAINMENT -/

namespace CSLibExtTest.Complexity.NPComplete.TreeMinorContainment

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.TreeMinorContainment

/-- One polynomial-time map handles the empty conjunction, an empty clause, and a
truncated encoding. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    treeMinorContainmentDec (f (encodeCNF [])) = true ∧
    treeMinorContainmentDec (f (encodeCNF [[]])) = false ∧
    treeMinorContainmentDec (f [true, false, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_treeMinorContainment
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.TreeMinorContainment
