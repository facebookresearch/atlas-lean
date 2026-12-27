/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutPerfectSatDecPolyManyOneRedSimpleMaxCutPerfect
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Decision preservation for SAT to SIMPLE MAX CUT on perfect graphs

A single reduction accepts the image of a satisfiable formula and rejects the images of a
contradictory formula and a malformed encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace SimpleMaxCutPerfectSatDecPolyManyOneRedSimpleMaxCutPerfect

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutPerfect

private def satisfiable : CNF := [[(0, true), (1, true)], [(0, false)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    simpleMaxCutPerfectDec (f (encodeCNF satisfiable)) = true ∧
    simpleMaxCutPerfectDec (f (encodeCNF contradictory)) = false ∧
    simpleMaxCutPerfectDec (f [true, false]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_simpleMaxCutPerfect
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  refine ⟨⟨fun x => x == 1, ?_⟩, ?_, ?_⟩
  · intro c hc
    simp [satisfiable] at hc
    rcases hc with rfl | rfl
    · exact ⟨1, true, by decide, by decide⟩
    · exact ⟨0, false, by decide, by decide⟩
  · rintro ⟨v, hv⟩
    obtain ⟨x, b, hmem, htrue⟩ := hv [(0, true)] (by simp [contradictory])
    obtain ⟨y, d, hmem', hfalse⟩ := hv [(0, false)] (by simp [contradictory])
    simp at hmem hmem'
    obtain ⟨rfl, rfl⟩ := hmem
    obtain ⟨rfl, rfl⟩ := hmem'
    simp_all
  · simp [satDec_of_decodeCNF_eq_none (x := [true, false]) (by decide)]

end SimpleMaxCutPerfectSatDecPolyManyOneRedSimpleMaxCutPerfect
end CSLibExtTest.Complexity.NPComplete
