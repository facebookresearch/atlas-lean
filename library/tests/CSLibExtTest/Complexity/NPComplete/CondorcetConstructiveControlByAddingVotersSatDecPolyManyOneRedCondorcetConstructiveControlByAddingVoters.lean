/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVotersSatDecPolyManyOneRedCondorcetConstructiveControlByAddingVoters

open Cslib.CookLevin MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVoters

-- A single polynomial map works on both polarities of every formula and on invalid inputs.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ φ, condorcetConstructiveControlByAddingVotersDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
    ∀ x, decodeCNF x = none → condorcetConstructiveControlByAddingVotersDec (f x) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_condorcetConstructiveControlByAddingVoters
  refine ⟨f, hp, fun φ => ?_, fun x hx => ?_⟩
  · rw [← hf]
    have h : IsSATEncoded (encodeCNF φ) ↔ CNFSat φ := by
      constructor
      · rintro ⟨ψ, he, hs⟩
        exact encodeCNF_injective he ▸ hs
      · exact fun hs => ⟨φ, rfl, hs⟩
    by_cases hs : CNFSat φ
    · simp [satDec, SATLang, h.mpr hs, hs]
    · simp [satDec, SATLang, mt h.mp hs, hs]
  · rw [← hf]
    have hn : ¬ IsSATEncoded x := by
      rintro ⟨φ, rfl, _⟩
      simp at hx
    simp [satDec, SATLang, hn]
