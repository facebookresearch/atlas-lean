/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PathPuzzleHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # The same reduction handles the empty conjunction, an empty clause, and a broken frame. -/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.PathPuzzle

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    pathPuzzleDec (f (encodeCNF [])) = true ∧
    pathPuzzleDec (f (encodeCNF [[]])) = false ∧ pathPuzzleDec (f [true]) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_pathPuzzle
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none (by decide)

#print axioms satDec_polyManyOneRed_pathPuzzle
