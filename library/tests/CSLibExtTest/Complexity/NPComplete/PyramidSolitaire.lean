/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PyramidSolitaire
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Decision preservation for the Pyramid Solitaire reduction

A single polynomial-time reduction handles a satisfiable formula, contradictory
unit clauses, and an input with no CNF encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.PyramidSolitaire

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.PyramidSolitaire

private abbrev yesFormula : CNF := [[(0, true), (1, true)], [(1, false)]]
private abbrev noFormula : CNF := [[(0, true)], [(0, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    pyramidSolitaireDec (f (encodeCNF yesFormula)) = true ∧
    pyramidSolitaireDec (f (encodeCNF noFormula)) = false ∧
    pyramidSolitaireDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_pyramidSolitaire
  refine ⟨f, hf, (h _).symm.trans ?_, (h _).symm.trans ?_, (h _).symm.trans ?_⟩
  · have hs : CNFSat yesFormula := by
      refine ⟨fun n => decide (n = 0), ?_⟩
      intro c hc
      simp only [yesFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨0, true, by simp, rfl⟩
      · exact ⟨1, false, by simp, rfl⟩
    exact (satDec_encodeCNF _).2 hs
  · have hu : ¬ CNFSat noFormula := by
      rintro ⟨a, ha⟩
      obtain ⟨x, b, hx, ht⟩ := ha [(0, true)] (by simp [noFormula])
      obtain ⟨y, c, hy, hf⟩ := ha [(0, false)] (by simp [noFormula])
      simp only [List.mem_singleton, Prod.mk.injEq] at hx hy
      obtain ⟨rfl, rfl⟩ := hx
      obtain ⟨rfl, rfl⟩ := hy
      simp [ht] at hf
    exact Bool.eq_false_iff.mpr fun hsat => hu ((satDec_encodeCNF _).1 hsat)
  · exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.PyramidSolitaire
