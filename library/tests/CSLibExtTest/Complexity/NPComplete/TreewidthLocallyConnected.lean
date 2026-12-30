/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TreewidthLocallyConnected
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # SAT instances for the reduction to TREEWIDTH on locally connected graphs -/

namespace CSLibExtTest.Complexity.NPComplete.TreewidthLocallyConnected

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.TreewidthLocallyConnected

private def satisfiable : CNF := [[(0, true), (1, true)], [(0, false), (1, true)]]

private def unsatisfiable : CNF := [[(0, true)], [(1, true)], [(0, false), (1, false)]]

private theorem satisfies : CNFSat satisfiable := by
  refine ⟨fun _ => true, ?_⟩
  intro c hc
  simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨1, true, by simp, rfl⟩

private theorem contradicts : ¬ CNFSat unsatisfiable := by
  rintro ⟨v, hv⟩
  obtain ⟨i, p, hi, hip⟩ := hv [(0, true)] (by simp [unsatisfiable])
  obtain ⟨j, q, hj, hjq⟩ := hv [(1, true)] (by simp [unsatisfiable])
  obtain ⟨l, r, hl, hlr⟩ := hv [(0, false), (1, false)] (by simp [unsatisfiable])
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hi hj hl
  rcases hi with ⟨rfl, rfl⟩
  rcases hj with ⟨rfl, rfl⟩
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

-- The input announces one clause with one literal, then ends before the literal.
private def truncated : List Bool := [true, false, true, false]

example :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧
      treewidthLocallyConnectedDec (f (encodeCNF satisfiable)) = true ∧
      treewidthLocallyConnectedDec (f (encodeCNF unsatisfiable)) = false ∧
      treewidthLocallyConnectedDec (f truncated) = false := by
  obtain ⟨f, hp, hc⟩ := satDec_polyManyOneRed_treewidthLocallyConnected
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← hc, satDec_encodeCNF]
    exact satisfies
  · rw [← hc, Bool.eq_false_iff]
    exact fun h => contradicts ((satDec_encodeCNF _).mp h)
  · rw [← hc]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.TreewidthLocallyConnected
