/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzle
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Decision preservation for the Tantrix rotation puzzle

The same reduction accepts a satisfiable formula, rejects that formula with an extra
contradictory constraint, and rejects an undecodable bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete.TantrixRotationPuzzle

open MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

private def formula : CNF := [[(3, true), (5, true)], [(3, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    tantrixRotationPuzzleDec (f (encodeCNF formula)) = true ∧
    tantrixRotationPuzzleDec (f (encodeCNF (formula ++ [[(5, false)]]))) = false ∧
    tantrixRotationPuzzleDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_tantrixRotationPuzzle
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun x => x == 5, ?_⟩
    intro c hc
    simp only [formula, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨5, true, by simp, rfl⟩
    · exact ⟨3, false, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have neg (x : ℕ) (hx : x = 3 ∨ x = 5) : v x = false := by
      obtain ⟨j, b, hj, he⟩ := hv [(x, false)] (by rcases hx with rfl | rfl <;> simp [formula])
      simp only [List.mem_singleton, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      exact he
    obtain ⟨j, b, hj, he⟩ := hv [(3, true), (5, true)] (by simp [formula])
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hj
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [neg 3 (Or.inl rfl)] at he
    · simp [neg 5 (Or.inr rfl)] at he
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.TantrixRotationPuzzle
