/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  CSLibExt.Complexity.NPComplete.MaximumInducedMatchingSatDecPolyManyOneRedMaximumInducedMatching
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to MAXIMUM INDUCED MATCHING

A single polynomial-time map accepts a satisfiable CNF and rejects both a contradictory CNF
and a satisfiable CNF encoding with a trailing bit.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace MaximumInducedMatchingSatDecPolyManyOneRedMaximumInducedMatching

open Cslib.Complexity Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatching

private def satisfiable : CNF := [[(0, true), (1, true)], [(1, false)]]

private def contradictory : CNF := [[(0, true)], [(1, true)], [(0, false), (1, false)]]

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    maximumInducedMatchingDec (f (encodeCNF satisfiable)) = true ∧
    maximumInducedMatchingDec (f (encodeCNF contradictory)) = false ∧
    maximumInducedMatchingDec (f (encodeCNF satisfiable ++ [false])) = false := by
  obtain ⟨f, hf, correct⟩ := satDec_polyManyOneRed_maximumInducedMatching
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← correct]
    apply (satDec_encodeCNF _).mpr
    refine ⟨fun i => i == 0, ?_⟩
    intro C hC
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by decide, rfl⟩
    · exact ⟨1, false, by decide, rfl⟩
  · rw [← correct, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have unit (i : ℕ) (hi : [(i, true)] ∈ contradictory) : v i = true := by
      obtain ⟨x, b, hm, hx⟩ := hv _ hi
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
      exact hx
    obtain ⟨x, b, hm, hx⟩ := hv [(0, false), (1, false)] (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [unit 0 (by decide)] at hx
    · simp [unit 1 (by decide)] at hx
  · rw [← correct]
    exact satDec_of_decodeCNF_eq_none (by decide)

end MaximumInducedMatchingSatDecPolyManyOneRedMaximumInducedMatching
end CSLibExtTest.Complexity.NPComplete
