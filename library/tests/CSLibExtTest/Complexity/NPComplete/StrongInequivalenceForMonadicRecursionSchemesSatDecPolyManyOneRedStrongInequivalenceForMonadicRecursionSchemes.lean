/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemesSatDecPolyManyOneRedStrongInequivalenceForMonadicRecursionSchemes

/-!
# Tests for the SAT reduction to strong inequivalence

One polynomial-time map must separate a mixed-polarity formula from a contradiction
and reject malformed input.
-/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemes

private theorem sat_code (cs : CNF) : satDec (encodeCNF cs) = true ↔ CNFSat cs := by
  have key : encodeCNF cs ∈ SATLang ↔ CNFSat cs :=
    ⟨fun ⟨φ, hφ, hs⟩ => by rwa [← encodeCNF_injective hφ], fun h => ⟨cs, rfl, h⟩⟩
  by_cases h : CNFSat cs <;> simp [satDec, key, h]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    strongInequivalenceForMonadicRecursionSchemesDec
      (f (encodeCNF [[(2, true), (7, false)], [(2, false)]])) = true ∧
    strongInequivalenceForMonadicRecursionSchemesDec
      (f (encodeCNF [[(7, false)], [(7, true)]])) = false ∧
    strongInequivalenceForMonadicRecursionSchemesDec (f [true]) = false := by
  obtain ⟨f, hf, he⟩ :=
    satDec_polyManyOneRed_strongInequivalenceForMonadicRecursionSchemes
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he, sat_code]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, ← Bool.not_eq_true, sat_code]
    simp [CNFSat]
  · rw [← he]
    have h : [true] ∉ SATLang := by
      rintro ⟨cs, heq, _⟩
      have := congrArg decodeCNF heq
      rw [decodeCNF_encodeCNF] at this
      change some cs = none at this
      contradiction
    simp [satDec, h]
