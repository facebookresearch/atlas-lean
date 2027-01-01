/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LinearOrderingTournamentHardness

namespace MetaMathlibExt.Complexity.NPComplete.LinearOrderingTournament

open Cslib.CookLevin

/-- A single polynomial-time map separates the empty formula from an empty clause and the
malformed empty string. -/
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    linearOrderingTournamentDec (f (encodeCNF [])) = true ∧
    linearOrderingTournamentDec (f (encodeCNF [[]])) = false ∧
    linearOrderingTournamentDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_linearOrderingTournament
  have yes : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
  have no : encodeCNF [[]] ∉ SATLang := by
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    obtain ⟨_, _, hm, _⟩ := hv [] (by simp)
    simp at hm
  have bad : [] ∉ SATLang := by
    rintro ⟨φ, he, -⟩
    simp [encodeCNF] at he
  exact ⟨f, hf, by rw [← h]; simp [satDec, yes], by rw [← h]; simp [satDec, no],
    by rw [← h]; simp [satDec, bad]⟩

end MetaMathlibExt.Complexity.NPComplete.LinearOrderingTournament
