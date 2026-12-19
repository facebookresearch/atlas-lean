/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaxTwoSatSatDecPolyManyOneRedMaxTwoSat

/-!
# Tests for SAT reduction to MAXIMUM 2-SATISFIABILITY

The same polynomial-time map must preserve a satisfiable formula, reject contradictory
unit clauses and reject an incomplete input.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaxTwoSat

open MetaMathlibExt.Complexity.NPComplete.MaxTwoSat
open Cslib.CookLevin Cslib.Logic.LegacyPL

private def positive : CNF := [[(0, true), (1, false)], [(0, false)], [(1, false)]]

private def negative : CNF := [[(2, true)], [(2, false)]]

private theorem sat_encode (f : CNF) : satDec (encodeCNF f) = true ↔ CNFSat f := by
  unfold satDec
  split
  · rename_i h
    obtain ⟨g, hg, hs⟩ := h
    exact iff_of_true rfl (encodeCNF_injective hg ▸ hs)
  · rename_i h
    exact iff_of_false (by decide) (fun hs => h ⟨f, rfl, hs⟩)

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    maxTwoSatDec (f (encodeCNF positive)) = true ∧
    maxTwoSatDec (f (encodeCNF negative)) = false ∧
    maxTwoSatDec (f [true]) = false := by
  obtain ⟨f, hp, he⟩ := satDec_polyManyOneRed_maxTwoSat
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← he, sat_encode]
    exact ⟨fun _ => false, by simp [positive]⟩
  · rw [← he, ← Bool.not_eq_true, sat_encode]
    rintro ⟨v, hv⟩
    have ht := hv [(2, true)] (by simp [negative])
    have hf := hv [(2, false)] (by simp [negative])
    simp at ht hf
    simp [ht] at hf
  · rw [← he]
    have h : [true] ∉ SATLang := by
      rintro ⟨φ, hφ, _⟩
      have hd : decodeCNF [true] = none := by decide
      rw [← hφ, decodeCNF_encodeCNF] at hd
      contradiction
    simp [satDec, h]

end CSLibExtTest.Complexity.NPComplete.MaxTwoSat
