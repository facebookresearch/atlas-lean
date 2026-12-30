/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ShuffleSquareHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to UNSHUFFLING A SQUARE -/

open Cslib.Complexity Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.ShuffleSquare

-- The same map gives a square for a satisfiable formula, and none for an unsatisfiable formula or
-- a bit string that encodes no formula.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    shuffleSquareDec (f (encodeCNF [[(0, true), (1, false)], [(0, false)]])) = true ∧
    shuffleSquareDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    shuffleSquareDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_shuffleSquare
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

-- With membership in NP, the reduction gives NP-completeness.
example : NPComplete shuffleSquareDec :=
  .mk shuffleSquare_mem_NP (.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_shuffleSquare)
