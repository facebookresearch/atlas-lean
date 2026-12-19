/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IntersectionPatternSatDecPolyManyOneRedIntersectionPattern

/-!
# Tests for the SAT reduction to INTERSECTION PATTERN
-/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.IntersectionPattern

-- The same polynomial-time map distinguishes opposite unit clauses from compatible
-- clauses, and rejects an incomplete encoding.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    intersectionPatternDec (f (encodeCNF [[(2, true)], [(2, false), (5, true)]])) = true ∧
    intersectionPatternDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    intersectionPatternDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_intersectionPattern
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h]
    have hs : CNFSat [[(2, true)], [(2, false), (5, true)]] := by
      refine ⟨fun _ => true, ?_⟩
      simp
    simp [satDec, SATLang, IsSATEncoded, encodeCNF_injective.eq_iff, hs]
  · rw [← h]
    have hn : ¬ CNFSat [[(2, true)], [(2, false)]] := by
      rintro ⟨v, hv⟩
      have ha := hv [(2, true)] (by simp)
      have hb := hv [(2, false)] (by simp)
      simp at ha hb
      simp [ha] at hb
    simp [satDec, SATLang, IsSATEncoded, encodeCNF_injective.eq_iff, hn]
  · rw [← h]
    have hn : ¬ IsSATEncoded [true] := by
      rintro ⟨φ, he, _⟩
      have hd := decodeCNF_encodeCNF φ
      rw [he] at hd
      change none = some φ at hd
      contradiction
    simp [satDec, SATLang, hn]
