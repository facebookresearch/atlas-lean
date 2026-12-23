/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  CSLibExt.Complexity.NPComplete.IndependentSetBZeroCPGSatDecPolyManyOneRedIndependentSetBZeroCPG
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT instances under the reduction to independent set on B₀-CPG graphs
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace IndependentSetBZeroCPGSatDecPolyManyOneRedIndependentSetBZeroCPG

open Cslib.Logic.LegacyPL (CNF CNFSat)
open Cslib.CookLevin (encodeCNF)
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.IndependentSetBZeroCPG

private def contradictory : CNF :=
  [[(4, true), (6, true), (8, true)], [(4, false)], [(6, false)], [(8, false)]]

private theorem contradictory_unsat : ¬ CNFSat contradictory := by
  rintro ⟨value, hs⟩
  have h₄ : value 4 = false := by simpa using hs [(4, false)] (by decide)
  have h₆ : value 6 = false := by simpa using hs [(6, false)] (by decide)
  have h₈ : value 8 = false := by simpa using hs [(8, false)] (by decide)
  obtain ⟨x, b, hm, hv⟩ := hs [(4, true), (6, true), (8, true)] (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Bool.noConfusion (hv.symm.trans h₄)
  · exact Bool.noConfusion (hv.symm.trans h₆)
  · exact Bool.noConfusion (hv.symm.trans h₈)

private def satisfiable : CNF :=
  [[(4, true), (6, true), (8, true), (10, true)], [(4, false)], [(6, false)], [(8, false)]]

private theorem satisfiable_sat : CNFSat satisfiable := by
  refine ⟨fun x => x == 10, ?_⟩
  intro c hc
  simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨10, true, by decide, by decide⟩
  · exact ⟨4, false, by decide, by decide⟩
  · exact ⟨6, false, by decide, by decide⟩
  · exact ⟨8, false, by decide, by decide⟩

/-- A single polynomial-time reduction distinguishes the two formulas and rejects a truncated
clause-count prefix. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    independentSetBZeroCPGDec (f (encodeCNF satisfiable)) = true ∧
    independentSetBZeroCPGDec (f (encodeCNF contradictory)) = false ∧
    independentSetBZeroCPGDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_independentSetBZeroCPG
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact satisfiable_sat
  · rw [← h, Bool.eq_false_iff]
    exact fun ht => contradictory_unsat ((satDec_encodeCNF contradictory).mp ht)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end IndependentSetBZeroCPGSatDecPolyManyOneRedIndependentSetBZeroCPG
end CSLibExtTest.Complexity.NPComplete
