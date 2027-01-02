/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuitChordalBipartiteHamiltonianCircuitMemNP
import Mathlib.Tactic.FinCases

/-! # Certificate tests for chordal bipartite Hamiltonian circuit -/

namespace CSLibExtTest.Complexity.NPComplete
namespace ChordalBipartiteHamiltonianCircuitChordalBipartiteHamiltonianCircuitMemNP

open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuit
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open SimpleGraph

private def square : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (0, 3)])

private def hexagon : HamiltonianCycleUndirectedInstance :=
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)])

private theorem square_graph : Graph square = cycleGraph 4 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [square, Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, cycleGraph_adj] <;>
    decide

private theorem hexagon_graph : Graph hexagon = cycleGraph 6 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [hexagon, Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, cycleGraph_adj] <;>
    decide

private theorem accepts_square :
    chordalBipartiteHamiltonianCircuitDec (bitEncode square) = true := by
  have hcolor : (Graph square).IsBipartite := by
    rw [square_graph]
    have h : ∀ a b : Fin 4, (cycleGraph 4).Adj a b → a.val % 2 ≠ b.val % 2 := by
      decide
    exact ⟨Coloring.mk (fun v => ⟨v.val % 2, by omega⟩) fun {a b} hab he =>
      h a b hab (congrArg Fin.val he)⟩
  have hcycles : ∀ k, 6 ≤ k → ¬ (cycleGraph k).IsIndContained (Graph square) := by
    rintro k hk ⟨f⟩
    have h := Fintype.card_le_of_injective f f.injective
    change Fintype.card (Fin k) ≤ Fintype.card (Fin 4) at h
    simp only [Fintype.card_fin] at h
    omega
  have h : ChordalBipartiteHamiltonianCircuit.WellFormed square ∧
      HamiltonianCycleUndirectedFeasible square :=
    ⟨⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, hcolor, hcycles⟩,
      by decide, by rw [square_graph]; exact isHamiltonian_cycleGraph_iff.mpr (.inr (by decide))⟩
  simpa [chordalBipartiteHamiltonianCircuitDec] using h

private theorem rejects_hexagon :
    chordalBipartiteHamiltonianCircuitDec (bitEncode hexagon) = false := by
  have hcopy : (cycleGraph 6).IsIndContained (Graph hexagon) := by
    rw [hexagon_graph]
    exact IsIndContained.rfl
  have hn : ¬ ChordalBipartiteHamiltonianCircuit.WellFormed hexagon := fun h =>
    h.2.2 6 le_rfl hcopy
  simp [chordalBipartiteHamiltonianCircuitDec, hn]

example : ∃ p : Polynomial ℕ, ∃ R : (List Bool × List Bool) → Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      (∃ w, w.length ≤ p.eval (bitEncode square).length ∧ R (bitEncode square, w) = true) ∧
      (∀ w, w.length ≤ p.eval (bitEncode hexagon).length → R (bitEncode hexagon, w) = false) := by
  obtain ⟨p, R, hp, hR⟩ := chordalBipartiteHamiltonianCircuit_mem_NP
  refine ⟨p, R, hp, (hR _).mp accepts_square, ?_⟩
  intro w hw
  apply Bool.eq_false_iff.mpr
  intro h
  simpa [rejects_hexagon] using (hR _).mpr ⟨w, hw, h⟩

end ChordalBipartiteHamiltonianCircuitChordalBipartiteHamiltonianCircuitMemNP
end CSLibExtTest.Complexity.NPComplete
