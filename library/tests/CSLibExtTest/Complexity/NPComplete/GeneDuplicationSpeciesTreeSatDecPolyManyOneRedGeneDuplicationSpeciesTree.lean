/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GeneDuplicationSpeciesTreeSatDecPolyManyOneRedGeneDuplicationSpeciesTree
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to gene duplication

One polynomial-time map preserves satisfiability on a two-clause formula, rejects opposite
unit clauses on the same variable, and rejects input that fails to decode.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace GeneDuplicationSpeciesTreeSatDecPolyManyOneRedGeneDuplicationSpeciesTree

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.GeneDuplicationSpeciesTree

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    geneDuplicationSpeciesTreeDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    geneDuplicationSpeciesTreeDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    ∀ x, decodeCNF x = none → geneDuplicationSpeciesTreeDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_geneDuplicationSpeciesTree
  refine ⟨f, hf, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro c hc
    rcases (by simpa using hc : c = [(0, true), (1, false)] ∨ c = [(1, true)]) with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨a, aSign, ha, hv₁⟩ := hv [(0, true)] (by simp)
    obtain ⟨b, bSign, hb, hv₂⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at ha hb
    obtain ⟨rfl, rfl⟩ := ha
    obtain ⟨rfl, rfl⟩ := hb
    rw [hv₁] at hv₂
    contradiction

end GeneDuplicationSpeciesTreeSatDecPolyManyOneRedGeneDuplicationSpeciesTree
end CSLibExtTest.Complexity.NPComplete
