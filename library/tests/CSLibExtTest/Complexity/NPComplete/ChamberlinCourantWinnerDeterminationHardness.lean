/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChamberlinCourantWinnerDeterminationHardness
import CSLibExt.Complexity.NPComplete.ChamberlinCourantWinnerDeterminationMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.Karp.CliqueComplete

/-! # Tests for the Borda Chamberlin–Courant reduction -/

open MetaMathlibExt.Complexity.NPComplete.ChamberlinCourantWinnerDetermination
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- A single map distinguishes an empty conjunction from a conjunction containing
-- an empty clause and rejects a string that is not a formula encoding.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    chamberlinCourantWinnerDeterminationDec (f (encodeCNF [])) = true ∧
    chamberlinCourantWinnerDeterminationDec (f (encodeCNF [[]])) = false ∧
    chamberlinCourantWinnerDeterminationDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_chamberlinCourantWinnerDetermination
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨ρ, hρ⟩
    simp at hρ
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

example : Cslib.Complexity.NPComplete chamberlinCourantWinnerDeterminationDec :=
  Cslib.Complexity.NPComplete.mk chamberlinCourantWinnerDetermination_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_chamberlinCourantWinnerDetermination)
