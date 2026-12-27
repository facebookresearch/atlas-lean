/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SClubSatDecPolyManyOneRedSClub
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Acceptance preservation for odd and even diameter bounds -/

namespace CSLibExtTest.Complexity.NPComplete.SClubSatDecPolyManyOneRedSClub

open MetaMathlibExt.Complexity.NPComplete.SClub
open MetaMathlibExt.ComplexityTheory
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

private def satisfiable : CNF := [[(0, true)], [(1, true)]]

private def conflicting : CNF := [[(0, true)], [(0, false)]]

private theorem concrete_inputs {s : ℕ} (hs : 2 ≤ s) :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧
      sClubDec s (f (encodeCNF satisfiable)) = true ∧
      sClubDec s (f (encodeCNF conflicting)) = false ∧ sClubDec s (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_sClub s hs
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp [satisfiable]⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [conflicting, CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    sClubDec 2 (f (encodeCNF satisfiable)) = true ∧
    sClubDec 2 (f (encodeCNF conflicting)) = false ∧ sClubDec 2 (f [true]) = false :=
  concrete_inputs (by decide)

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    sClubDec 3 (f (encodeCNF satisfiable)) = true ∧
    sClubDec 3 (f (encodeCNF conflicting)) = false ∧ sClubDec 3 (f [true]) = false :=
  concrete_inputs (by decide)

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    sClubDec 4 (f (encodeCNF satisfiable)) = true ∧
    sClubDec 4 (f (encodeCNF conflicting)) = false ∧ sClubDec 4 (f [true]) = false :=
  concrete_inputs (by decide)

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    sClubDec 5 (f (encodeCNF [])) = true := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_sClub 5 (by decide)
  refine ⟨f, hf, ?_⟩
  rw [← h, satDec_encodeCNF]
  exact ⟨fun _ => false, by simp⟩

end CSLibExtTest.Complexity.NPComplete.SClubSatDecPolyManyOneRedSClub
