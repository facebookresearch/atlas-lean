/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TreewidthHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction of SAT to TREEWIDTH
-/

namespace CSLibExtTest.Complexity.NPComplete.TreewidthHardness

open MetaMathlibExt.Complexity.NPComplete.Treewidth
open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary

-- The two halves of NP-completeness are about the same language.
example : NPComplete treewidthDec :=
  ⟨treewidth_mem_NP,
    NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_treewidth⟩

-- The reduction sends undecodable inputs and inputs failing the complement check to `[]`, which
-- TREEWIDTH rejects.
example : treewidthDec [] = false := rfl

-- One map accepts the empty conjunction and rejects an empty clause and a truncated input.
example : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    treewidthDec (F (encodeCNF [])) = true ∧
    treewidthDec (F (encodeCNF [[]])) = false ∧
    treewidthDec (F [true]) = false := by
  obtain ⟨F, hF, h⟩ := satDec_polyManyOneRed_treewidth
  refine ⟨F, hF, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => false, by simp⟩
  · rw [← Bool.not_eq_true, satDec_encodeCNF]
    exact fun ⟨_, hv⟩ => by simpa using hv [] (by simp)
  · exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.TreewidthHardness
