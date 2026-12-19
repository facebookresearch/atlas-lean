/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiwayCutSatDecPolyManyOneRedMultiwayCut

/-!
# Tests for the SAT reduction to MULTIWAY CUT

A satisfiable CNF, a contradictory CNF, and an incomplete encoding exercise
the decision-preservation property of the polynomial-time witness.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCut

open Cslib.CookLevin Cslib.Logic.LegacyPL

private def satisfiable : CNF := [[(0, true), (1, true)], [(0, false)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

private theorem sat_encode (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  classical
  have h : IsSATEncoded (encodeCNF φ) ↔ CNFSat φ := by
    constructor
    · rintro ⟨ψ, h, hψ⟩
      rwa [encodeCNF_injective h] at hψ
    · exact fun h => ⟨φ, rfl, h⟩
  by_cases hs : IsSATEncoded (encodeCNF φ)
  · simp [satDec, SATLang, hs, h.mp hs]
  · simp [satDec, SATLang, hs, mt h.mpr hs]

private theorem sat_yes : satDec (encodeCNF satisfiable) = true := by
  apply (sat_encode _).2
  refine ⟨fun i => i == 1, ?_⟩
  intro C hC
  simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact ⟨1, true, by decide, rfl⟩
  · exact ⟨0, false, by decide, rfl⟩

private theorem sat_no : satDec (encodeCNF contradictory) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨v, hv⟩ := (sat_encode _).1 h
  obtain ⟨x, b, hb, hx⟩ := hv [(0, true)] (by simp [contradictory])
  obtain ⟨y, c, hc, hy⟩ := hv [(0, false)] (by simp [contradictory])
  simp only [List.mem_singleton, Prod.mk.injEq] at hb hc
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨rfl, rfl⟩ := hc
  rw [hx] at hy
  contradiction

private theorem sat_incomplete : satDec [true] = false := by
  classical
  have h : ¬ IsSATEncoded [true] := by
    rintro ⟨φ, hφ, _⟩
    have hd := (decodeCNF_eq_some_iff [true] φ).2 hφ.symm
    change (none : Option CNF) = some φ at hd
    contradiction
  simp [satDec, SATLang, h]

example : ∃ reduce : List Bool → List Bool, Cslib.Complexity.IsPolyTime reduce ∧
    multiwayCutDec (reduce (encodeCNF satisfiable)) = true ∧
    multiwayCutDec (reduce (encodeCNF contradictory)) = false ∧
    multiwayCutDec (reduce [true]) = false := by
  obtain ⟨reduce, hpoly, hcorrect⟩ := satDec_polyManyOneRed_multiwayCut
  exact ⟨reduce, hpoly, (hcorrect _).symm.trans sat_yes, (hcorrect _).symm.trans sat_no,
    (hcorrect _).symm.trans sat_incomplete⟩

end MetaMathlibExt.Complexity.NPComplete.MultiwayCut
