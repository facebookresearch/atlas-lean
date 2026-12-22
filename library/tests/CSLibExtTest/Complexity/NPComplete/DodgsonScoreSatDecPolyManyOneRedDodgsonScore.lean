/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DodgsonScoreSatDecPolyManyOneRedDodgsonScore
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT reduces to DODGSON SCORE

One reduction accepts a satisfiable two-clause formula and rejects both contradictory unit
clauses and an undecodable bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete.DodgsonScoreSatDecPolyManyOneRedDodgsonScore

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.DodgsonScore

private def satisfiable : CNF := [[(0, false), (1, true)], [(0, true)]]

private def contradictory : CNF := [[(0, false)], [(0, true)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    dodgsonScoreDec (f (encodeCNF satisfiable)) = true ∧
    dodgsonScoreDec (f (encodeCNF contradictory)) = false ∧
    dodgsonScoreDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_dodgsonScore
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  refine ⟨⟨fun _ => true, ?_⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  · intro clause hc
    simp [satisfiable] at hc
    rcases hc with rfl | rfl
    · exact ⟨1, true, by simp, rfl⟩
    · exact ⟨0, true, by simp, rfl⟩
  · intro ⟨assignment, ha⟩
    obtain ⟨x, b, hxb, hfalse⟩ := ha [(0, false)] (by simp [contradictory])
    obtain ⟨y, c, hyc, htrue⟩ := ha [(0, true)] (by simp [contradictory])
    simp only [List.mem_singleton, Prod.mk.injEq] at hxb hyc
    obtain ⟨rfl, rfl⟩ := hxb
    obtain ⟨rfl, rfl⟩ := hyc
    simp [hfalse] at htrue

end CSLibExtTest.Complexity.NPComplete.DodgsonScoreSatDecPolyManyOneRedDodgsonScore
