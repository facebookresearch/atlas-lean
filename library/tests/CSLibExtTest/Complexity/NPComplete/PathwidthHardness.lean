/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PathwidthHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to PATHWIDTH
-/

namespace CSLibExtTest.Complexity.NPComplete.PathwidthHardness

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.Pathwidth

-- Contrast a formula with no clauses, a formula with an empty clause and a truncated input.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    pathwidthDec (f (encodeCNF [])) = true ∧
    pathwidthDec (f (encodeCNF [[]])) = false ∧
    pathwidthDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_pathwidth
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.PathwidthHardness
