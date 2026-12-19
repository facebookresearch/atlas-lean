/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CubicalGraphRecognitionSatDecPolyManyOneRedCubicalGraphRecognition

namespace CSLibExtTest.Complexity.NPComplete
namespace CubicalGraphRecognitionSatDecPolyManyOneRedCubicalGraphRecognition

open Cslib.CookLevin Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.CubicalGraphRecognition

private def satisfiable : CNF := [[(0, true)], [(0, false), (1, true)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

private theorem sat_satisfiable : satDec (encodeCNF satisfiable) = true := by
  have hs : CNFSat satisfiable := by
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  have h : IsSATEncoded (encodeCNF satisfiable) := ⟨_, rfl, hs⟩
  simp [satDec, SATLang, h]

private theorem sat_contradictory : satDec (encodeCNF contradictory) = false := by
  have hn : ¬ CNFSat contradictory := by
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hx, hb⟩ := hv [(0, true)] (by simp [contradictory])
    obtain ⟨y, c, hy, hc⟩ := hv [(0, false)] (by simp [contradictory])
    simp only [List.mem_singleton, Prod.mk.injEq] at hx hy
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ := hy
    exact Bool.noConfusion (hb.symm.trans hc)
  simp [satDec, SATLang, IsSATEncoded, encodeCNF_injective.eq_iff, hn]

private theorem sat_malformed : satDec [true] = false := by
  have hd : decodeCNF [true] = none := by decide
  have hn : ¬ IsSATEncoded [true] := by
    rintro ⟨φ, hφ, _⟩
    have h := congrArg decodeCNF hφ
    rw [decodeCNF_encodeCNF, hd] at h
    cases h
  simp [satDec, SATLang, hn]

example :
    ∃ r : List Bool → List Bool, Cslib.Complexity.IsPolyTime r ∧
      cubicalGraphRecognitionDec (r (encodeCNF satisfiable)) = true ∧
      cubicalGraphRecognitionDec (r (encodeCNF contradictory)) = false ∧
      cubicalGraphRecognitionDec (r [true]) = false := by
  obtain ⟨r, hr, he⟩ := satDec_polyManyOneRed_cubicalGraphRecognition
  exact ⟨r, hr, (he _).symm.trans sat_satisfiable, (he _).symm.trans sat_contradictory,
    (he _).symm.trans sat_malformed⟩

end CubicalGraphRecognitionSatDecPolyManyOneRedCubicalGraphRecognition
end CSLibExtTest.Complexity.NPComplete
