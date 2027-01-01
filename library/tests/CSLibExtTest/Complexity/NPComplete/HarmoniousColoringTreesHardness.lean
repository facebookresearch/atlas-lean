/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HarmoniousColoringTreesHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Boundary inputs to the reduction to harmonious colouring of trees -/

namespace CSLibExtTest.HarmoniousColoringTrees

open MetaMathlibExt.Complexity.NPComplete.HarmoniousColoringTrees
open Cslib.Complexity Cslib.CookLevin

-- The empty conjunction, a conjunction with an empty clause and undecodable input
-- must all be handled by the same polynomial-time function.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    harmoniousColoringTreesDec (f (encodeCNF [])) = true ∧
    harmoniousColoringTreesDec (f (encodeCNF [[]])) = false ∧
    harmoniousColoringTreesDec (f []) = false := by
  obtain ⟨f, hf, spec⟩ := satDec_polyManyOneRed_harmoniousColoringTrees
  refine ⟨f, hf, ?_⟩
  rw [← spec, ← spec, ← spec, DenseSAT.ToBinary.satDec_encodeCNF,
    Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)⟩
  rintro ⟨_, h⟩
  obtain ⟨_, _, hmem, _⟩ := h [] (by simp)
  cases hmem

end CSLibExtTest.HarmoniousColoringTrees
