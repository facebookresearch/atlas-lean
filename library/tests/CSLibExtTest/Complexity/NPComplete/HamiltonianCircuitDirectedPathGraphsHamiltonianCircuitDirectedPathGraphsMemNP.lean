/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitDirectedPathGraphsHamiltonianCircuitDirectedPathGraphsMemNP

/-! # Tests for the directed-path graph Hamiltonian circuit certificate -/

namespace CSLibExtTest.Complexity.NPComplete
namespace HamiltonianCircuitDirectedPathGraphsHamiltonianCircuitDirectedPathGraphsMemNP

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitDirectedPathGraphs
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)

private abbrev diamond : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)])

private abbrev repeated : HamiltonianCycleUndirectedInstance := (4, (0, 1) :: diamond.2)

private theorem diamond_accept : hamiltonianCircuitDirectedPathGraphsDec (bitEncode diamond) =
    true := by
  let T : SimpleGraph (Fin 2) := ⊤
  let D (u v : Fin 2) := u = 0 ∧ v = 1
  have ht : T.IsTree := by
    constructor
    · refine SimpleGraph.Connected.mk fun u v => ?_
      by_cases h : u = v
      · exact h ▸ SimpleGraph.Reachable.refl u
      · exact ((SimpleGraph.top_adj u v).mpr h).reachable
    · intro v c hc
      have bound := hc.support_nodup.length_le_card
      have large := hc.three_le_length
      simp at bound
      omega
  have h01 : T.Adj 0 1 := (SimpleGraph.top_adj _ _).mpr (by decide)
  let P (v : Fin 4) : Finset (Fin 2) := if v = 2 then {0} else if v = 3 then {1} else {0, 1}
  have hpath : IsDirectedPathGraph (Graph diamond) := by
    refine ⟨2, T, D, ht, ⟨?_, ?_⟩, P, ?_, ?_⟩
    · rintro a b ⟨rfl, rfl⟩
      exact h01
    · intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [T, D]
    · intro v
      fin_cases v
      · exact ⟨0, 1, .cons h01 .nil, by simp, by simp [D], by simp [P]⟩
      · exact ⟨0, 1, .cons h01 .nil, by simp, by simp [D], by simp [P]⟩
      · exact ⟨0, 0, .nil, by simp, by simp, by simp [P]⟩
      · exact ⟨1, 1, .nil, by simp, by simp, by simp [P]⟩
    · intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all [P, diamond, Graph, Cslib.Complexity.Karp.edgeGraph]
  have hw : WellFormed diamond := by
    refine ⟨?_, hpath⟩
    unfold HamiltonianCycleUndirected.WellFormed
    decide
  have hcycle : (Graph diamond).IsHamiltonian := by
    intro _
    have h02 : (Graph diamond).Adj 0 2 := by simp [diamond, Graph, Cslib.Complexity.Karp.edgeGraph]
    have h21 : (Graph diamond).Adj 2 1 := by simp [diamond, Graph, Cslib.Complexity.Karp.edgeGraph]
    have h13 : (Graph diamond).Adj 1 3 := by simp [diamond, Graph, Cslib.Complexity.Karp.edgeGraph]
    have h30 : (Graph diamond).Adj 3 0 := by simp [diamond, Graph, Cslib.Complexity.Karp.edgeGraph]
    refine ⟨0, .cons h02 (.cons h21 (.cons h13 (.cons h30 .nil))), ?_⟩
    apply SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    exact ⟨by simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff],
      by simp⟩
  have hf : HamiltonianCycleUndirectedFeasible diamond := ⟨by decide, hcycle⟩
  simp [hamiltonianCircuitDirectedPathGraphsDec, hw, hf]

private theorem repeated_reject :
    hamiltonianCircuitDirectedPathGraphsDec (bitEncode repeated) = false := by
  have hw : ¬ WellFormed repeated := by
    intro h
    exact (by decide : ¬ repeated.2.Nodup) h.1.2.1
  simp [hamiltonianCircuitDirectedPathGraphsDec, hw]

example : ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    (∃ w, w.length ≤ p.eval (bitEncode diamond).length ∧ R (bitEncode diamond, w)) ∧
    ∀ w, w.length ≤ p.eval (bitEncode repeated).length → R (bitEncode repeated, w) = false := by
  obtain ⟨p, R, _, h⟩ := hamiltonianCircuitDirectedPathGraphs_mem_NP
  refine ⟨p, R, (h _).mp diamond_accept, fun w hw => ?_⟩
  cases hr : R (bitEncode repeated, w)
  · rfl
  · have ht := (h _).mpr ⟨w, hw, hr⟩
    simp [repeated_reject] at ht

end HamiltonianCircuitDirectedPathGraphsHamiltonianCircuitDirectedPathGraphsMemNP
end CSLibExtTest.Complexity.NPComplete
