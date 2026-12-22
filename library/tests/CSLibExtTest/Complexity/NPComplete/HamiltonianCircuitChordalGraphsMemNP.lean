/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphsMemNP

/-!
# Certificate tests for HAMILTONIAN CIRCUIT on chordal graphs

The verifier accepts some bounded witness on every encoding of a yes-instance, and rejects every
bounded witness for the single edge on two vertices and for the square, which has a Hamiltonian
cycle but is not chordal.
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitChordalGraphsMemNP

open SimpleGraph
open MetaMathlibExt BitstringEncoding Complexity.NPComplete
open HamiltonianCircuitChordalGraphs
open HamiltonianCycleUndirected (Graph HamiltonianCycleUndirectedInstance
  HamiltonianCycleUndirectedFeasible)

private def singleEdge : HamiltonianCycleUndirectedInstance := (2, [(1, 0)])
private def square : HamiltonianCycleUndirectedInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

/-- The square contains the cycle of length four as an induced subgraph. -/
private theorem square_not_chordal : (cycleGraph 4).IsIndContained (Graph square) :=
  ⟨{ toFun := id
     inj' := fun _ _ h => h
     map_rel_iff' := by
       intro a b
       fin_cases a <;> fin_cases b <;>
         simp [cycleGraph_adj, square, Graph, Cslib.Complexity.Karp.edgeGraph] <;> decide }⟩

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
    (∀ (x : List Bool) (i : HamiltonianCycleUndirectedInstance), bitDecode x = some i →
      WellFormed i → HamiltonianCycleUndirectedFeasible i →
      ∃ w, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
    (∀ i ∈ [singleEdge, square], ∀ w : List Bool, w.length ≤ p.eval (bitEncode i).length →
      R (bitEncode i, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := hamiltonianCircuitChordalGraphs_mem_NP
  refine ⟨p, R, hR, fun x i hx hw hf => (h x).1 ?_, fun i hi w hlen => ?_⟩
  · simp [hamiltonianCircuitChordalGraphsDec, hx, hw, hf]
  · rw [← Bool.not_eq_true]
    intro hp
    have ha := (h _).2 ⟨w, hlen, hp⟩
    simp only [hamiltonianCircuitChordalGraphsDec, bitDecode_bitEncode, decide_eq_true_eq] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact absurd ha.2.1 (by decide)
    · exact ha.1.2 4 le_rfl square_not_chordal

end CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitChordalGraphsMemNP
