/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DiameterSpanningSubgraphSatDecPolyManyOneRedDiameterSpanningSubgraph

namespace MetaMathlibExt.Complexity.NPComplete.DiameterSpanningSubgraph

open Cslib.CookLevin Cslib.Logic.LegacyPL

private theorem sat_code (l : CNF) : satDec (encodeCNF l) = true ↔ CNFSat l := by
  unfold satDec
  split
  · rename_i h
    obtain ⟨p, hp, hs⟩ := h
    exact iff_of_true rfl (encodeCNF_injective hp ▸ hs)
  · rename_i h
    exact iff_of_false (by decide) (fun hs => h ⟨l, rfl, hs⟩)

/-- The reduction itself. -/
example : Cslib.Complexity.PolyManyOneRed satDec diameterSpanningSubgraphDec :=
  satDec_polyManyOneRed_diameterSpanningSubgraph

/-- The satisfiable formula `(x₀ ∨ ¬x₁) ∧ x₁`. -/
private def phiSat : CNF := [[(0, true), (1, false)], [(1, true)]]

/-- The unsatisfiable formula `x₀ ∧ ¬x₀`. -/
private def phiUnsat : CNF := [[(0, true)], [(0, false)]]

private theorem phiSat_sat : CNFSat phiSat := by
  refine ⟨fun _ => true, fun C hC => ?_⟩
  simp only [phiSat, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact ⟨0, true, by simp, rfl⟩
  · exact ⟨1, true, by simp, rfl⟩

private theorem phiUnsat_unsat : ¬CNFSat phiUnsat := by
  rintro ⟨v, hv⟩
  obtain ⟨x, b, hx, hb⟩ := hv [(0, true)] (by simp [phiUnsat])
  obtain ⟨y, c, hy, hc⟩ := hv [(0, false)] (by simp [phiUnsat])
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx hy
  obtain ⟨rfl, rfl⟩ := hx
  obtain ⟨rfl, rfl⟩ := hy
  rw [hb] at hc
  exact Bool.noConfusion hc

/-- The reduction sends a satisfiable formula to a yes-instance and an unsatisfiable formula to a
no-instance. -/
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    diameterSpanningSubgraphDec (f (encodeCNF phiSat)) = true ∧
    diameterSpanningSubgraphDec (f (encodeCNF phiUnsat)) = false := by
  obtain ⟨f, hf, hc⟩ := satDec_polyManyOneRed_diameterSpanningSubgraph
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← hc]
    exact (sat_code _).mpr phiSat_sat
  · rw [← hc, Bool.eq_false_iff]
    exact fun h => phiUnsat_unsat ((sat_code _).mp h)

end MetaMathlibExt.Complexity.NPComplete.DiameterSpanningSubgraph
