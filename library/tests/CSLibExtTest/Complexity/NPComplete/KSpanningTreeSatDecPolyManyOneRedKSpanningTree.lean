/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KSpanningTreeSatDecPolyManyOneRedKSpanningTree
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete.KSpanningTreeSatDecPolyManyOneRedKSpanningTree

open MetaMathlibExt.Complexity.NPComplete.KSpanningTree
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)

private def satisfiableFormula : CNF :=
  [[(0, true), (1, true)], [(0, false), (1, true)], [(0, true), (1, false)]]

private def contradictoryFormula : CNF :=
  [[(0, true)], [(0, false), (1, true)], [(1, false)]]

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    kSpanningTreeDec (f (encodeCNF satisfiableFormula)) = true ∧
    kSpanningTreeDec (f (encodeCNF contradictoryFormula)) = false ∧
    kSpanningTreeDec (f []) = false := by
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_kSpanningTree
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro c hc
    simp only [satisfiableFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
    · exact ⟨0, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff]
    intro hs
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hs
    have h0 : v 0 = true := by
      obtain ⟨x, p, hx, hval⟩ := hv [(0, true)] (by simp [contradictoryFormula])
      have hp : (x, p) = (0, true) := by simpa using hx
      cases hp
      exact hval
    have h1 : v 1 = false := by
      obtain ⟨x, p, hx, hval⟩ := hv [(1, false)] (by simp [contradictoryFormula])
      have hp : (x, p) = (1, false) := by simpa using hx
      cases hp
      exact hval
    obtain ⟨x, p, hxp, hval⟩ := hv [(0, false), (1, true)] (by simp [contradictoryFormula])
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxp
    rcases hxp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  · rw [← h]
    have bad : [] ∉ SATLang := by
      rintro ⟨φ, he, -⟩
      have hl := encodeCNF_length φ
      rw [he, List.length_nil] at hl
      omega
    simp [satDec, bad]

end CSLibExtTest.Complexity.NPComplete.KSpanningTreeSatDecPolyManyOneRedKSpanningTree
