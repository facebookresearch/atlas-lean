/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnconstrainedTravelingTournamentHardness
import CSLibExt.Complexity.NPComplete.UnconstrainedTravelingTournamentMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction to unconstrained traveling tournament -/

open MetaMathlibExt.Complexity.NPComplete.UnconstrainedTravelingTournament
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

/-- The same reduction accepts the empty conjunction, rejects a formula with an empty
clause, and rejects the undecodable empty input. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    unconstrainedTravelingTournamentDec (f (encodeCNF [])) = true ∧
    unconstrainedTravelingTournamentDec (f (encodeCNF [[]])) = false ∧
    unconstrainedTravelingTournamentDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_unconstrainedTravelingTournament
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none rfl

/-- The reduction and the existing verifier apply to the same decision problem. -/
example : Cslib.Complexity.NPComplete unconstrainedTravelingTournamentDec :=
  Cslib.Complexity.NPComplete.mk unconstrainedTravelingTournament_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_unconstrainedTravelingTournament)
