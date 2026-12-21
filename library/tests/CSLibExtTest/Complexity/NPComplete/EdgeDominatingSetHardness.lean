/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EdgeDominatingSetHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to EDGE DOMINATING SET -/

namespace MetaMathlibExt.Complexity.NPComplete.EdgeDominatingSet

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : Cslib.Complexity.PolyManyOneRed satDec edgeDominatingSetDec :=
  satDec_polyManyOneRed_edgeDominatingSet

-- The same polynomial-time map accepts the empty conjunction, rejects a single
-- empty clause and rejects a truncated length prefix.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    edgeDominatingSetDec (f (encodeCNF [])) = true ∧
    edgeDominatingSetDec (f (encodeCNF [[]])) = false ∧
    edgeDominatingSetDec (f [true]) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_edgeDominatingSet
  refine ⟨f, hp, ?_⟩
  rw [← hf, ← hf, ← hf, satDec_encodeCNF, Bool.eq_false_iff]
  refine ⟨⟨fun _ => false, by simp⟩, fun h => ?_, satDec_of_decodeCNF_eq_none rfl⟩
  have := (satDec_encodeCNF [[]]).mp h
  simp [CNFSat] at this

end MetaMathlibExt.Complexity.NPComplete.EdgeDominatingSet
