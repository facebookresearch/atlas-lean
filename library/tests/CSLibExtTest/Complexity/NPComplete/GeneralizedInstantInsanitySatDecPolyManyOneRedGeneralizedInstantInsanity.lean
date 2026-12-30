/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GeneralizedInstantInsanitySatDecPolyManyOneRedGeneralizedInstantInsanity

/-! # Tests for the SAT reduction to generalized instant insanity -/

namespace CSLibExtTest.Complexity.NPComplete
namespace GeneralizedInstantInsanitySatDecPolyManyOneRedGeneralizedInstantInsanity

open Cslib.CookLevin Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.GeneralizedInstantInsanity

example :
    ∃ f : List Bool → List Bool,
      generalizedInstantInsanityDec (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) =
        true ∧
      generalizedInstantInsanityDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      generalizedInstantInsanityDec (f []) = false := by
  obtain ⟨f, _, h⟩ := satDec_polyManyOneRed_generalizedInstantInsanity
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [← h, satDec, ite_eq_left]
    refine ⟨_, rfl, fun n => decide (n = 1), ?_⟩
    intro clause hclause
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hclause
    rcases hclause with rfl | rfl
    · exact ⟨1, true, by simp, rfl⟩
    · exact ⟨0, false, by simp, rfl⟩
  · rw [← h, satDec, ite_eq_right]
    rintro ⟨φ, he, a, ha⟩
    have hd := congrArg decodeCNF he
    simp only [decodeCNF_encodeCNF, Option.some.injEq] at hd
    subst φ
    have hp := ha [(0, true)] (by simp)
    have hn := ha [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hp hn
    obtain ⟨_, _, ⟨rfl, rfl⟩, hp⟩ := hp
    obtain ⟨_, _, ⟨rfl, rfl⟩, hn⟩ := hn
    rw [hn] at hp
    contradiction
  · rw [← h, satDec, ite_eq_right]
    rintro ⟨φ, hφ, _⟩
    simp [encodeCNF] at hφ

end GeneralizedInstantInsanitySatDecPolyManyOneRedGeneralizedInstantInsanity
end CSLibExtTest.Complexity.NPComplete
