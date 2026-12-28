/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitMaximalPlanarHamiltonianCircuitMaximalPlanarMemNP
import CSLibExtTest.Complexity.NPComplete.CompleteGraphFourPlanar

/-!
# Certificate tests for HAMILTONIAN CIRCUIT on maximal planar graphs

The verifier given by
`HamiltonianCircuitMaximalPlanar.hamiltonianCircuitMaximalPlanar_mem_NP`
accepts some bounded witness on every encoding of a yes-instance, and rejects every bounded
witness for the single edge on two vertices and for the square, which has a Hamiltonian cycle and
is planar but is not maximal planar: a diagonal can be added.
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitMaximalPlanarHamiltonianCircuitMaximalPlanarMemNP

open MetaMathlibExt BitstringEncoding Complexity.NPComplete
open HamiltonianCircuitMaximalPlanar
open HamiltonianCycleUndirected (Graph HamiltonianCycleUndirectedInstance
  HamiltonianCycleUndirectedFeasible)

private abbrev singleEdge : HamiltonianCycleUndirectedInstance := (2, [(1, 0)])
private abbrev square : HamiltonianCycleUndirectedInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

private theorem isPlanar_of_le {V : Type*} {G H : SimpleGraph V} (h : G ≤ H) (hH : H.IsPlanar) :
    G.IsPlanar := by
  rcases hH with hH | ⟨f, hf, hne, hcross⟩
  · exact .inl hH
  · exact .inr ⟨f, hf, fun _ _ hvw => hne (h hvw), fun _ _ _ _ h₁ h₂ => hcross (h h₁) (h h₂)⟩

/-- The square with the diagonal `0 2` is a subgraph of the complete graph on four vertices. -/
private theorem square_diagonal_planar : (Graph square ⊔ SimpleGraph.edge 0 2).IsPlanar := by
  refine isPlanar_of_le ?_ MetaMathlibExt.Complexity.NPComplete.CompleteGraphFour.k4Graph_isPlanar
  intro a b h
  fin_cases a <;> fin_cases b <;>
    simp_all [Graph, square, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.edge_adj]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
    (∀ (x : List Bool) (i : HamiltonianCycleUndirectedInstance), bitDecode x = some i →
      WellFormed i → HamiltonianCycleUndirectedFeasible i →
      ∃ w, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
    (∀ i ∈ [singleEdge, square], ∀ w : List Bool, w.length ≤ p.eval (bitEncode i).length →
      R (bitEncode i, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := hamiltonianCircuitMaximalPlanar_mem_NP
  refine ⟨p, R, hR, fun x i hx hw hf => (h x).1 ?_, fun i hi w hlen => ?_⟩
  · simp [hamiltonianCircuitMaximalPlanarDec, hx, hw, hf]
  · rw [← Bool.not_eq_true]
    intro hp
    have ha := (h _).2 ⟨w, hlen, hp⟩
    simp only [hamiltonianCircuitMaximalPlanarDec, bitDecode_bitEncode, decide_eq_true_eq] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact absurd ha.2.1 (by decide)
    · exact ha.1.2.2 0 2 (by decide) (by simp [Graph, square, Cslib.Complexity.Karp.edgeGraph])
        square_diagonal_planar

end CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitMaximalPlanarHamiltonianCircuitMaximalPlanarMemNP
