/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StableModelExistenceSatDecPolyManyOneRedStableModelExistence
import CSLibExt.Computability.Complexity.MapFirst

/-! # Tests for the SAT reduction to stable model existence -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StableModelExistence

open Cslib.CookLevin

private theorem accepts_two_variable_formula :
    satDec (encodeCNF [[(0, true), (1, true)], [(0, false)]]) = true := by
  classical
  apply ite_eq_left
  refine ⟨[[(0, true), (1, true)], [(0, false)]], rfl, ?_⟩
  refine ⟨fun x => decide (x = 1), ?_⟩
  intro C hC
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact ⟨1, true, by simp, by decide⟩
  · exact ⟨0, false, by simp, by decide⟩

private theorem rejects_contradictory_units :
    satDec (encodeCNF [[(0, true)], [(0, false)]]) = false := by
  classical
  apply ite_eq_right
  rintro ⟨φ, he, v, hv⟩
  obtain rfl := encodeCNF_injective he
  have ht : v 0 = true := by simpa using hv [(0, true)] (by simp)
  have hf : v 0 = false := by simpa using hv [(0, false)] (by simp)
  simp_all

private theorem rejects_incomplete_code : satDec [true] = false := by
  classical
  apply ite_eq_right
  rintro ⟨φ, he, _⟩
  have hd := congrArg decodeCNF he
  rw [decodeCNF_encodeCNF] at hd
  have hn : decodeCNF [true] = none := rfl
  rw [hn] at hd
  contradiction

-- One polynomial-time map must preserve both answers and reject malformed input.
example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
      (∃ p : Polynomial ℕ, ∀ x, (f x).length ≤ p.eval x.length) ∧
      stableModelExistenceDec (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
      stableModelExistenceDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      stableModelExistenceDec (f [true]) = false := by
  obtain ⟨f, hf, hpreserve⟩ := satDec_polyManyOneRed_stableModelExistence
  refine ⟨f, hf, hf.length_bound, ?_, ?_, ?_⟩
  · rw [← hpreserve]
    exact accepts_two_variable_formula
  · rw [← hpreserve]
    exact rejects_contradictory_units
  · rw [← hpreserve]
    exact rejects_incomplete_code

example : reduct [(1, [], [2]), (2, [], [1])] {1} = [[(1, true)]] := by
  decide

end MetaMathlibExt.Complexity.NPComplete.StableModelExistence
