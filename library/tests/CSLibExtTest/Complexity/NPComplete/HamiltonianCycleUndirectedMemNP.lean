/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedMemNP
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# HAMILTONIAN CYCLE (UNDIRECTED) NP membership tests

The tests decide a triangle, a graph on three vertices with no edges, the two-vertex graph with
one edge, an edge listed together with its reversal, an edge with an endpoint out of range and an
undecodable bit string, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianCycleUndirectedMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected

-- The triangle on `0, 1, 2`.
private def triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

private theorem triangle_accepted :
    hamiltonianCycleUndirectedDec (bitEncode triangle) = true := by
  simp only [hamiltonianCycleUndirectedDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [triangle, WellFormed], le_rfl, ?_⟩
  change (Graph (3, [(0, 1), (1, 2), (2, 0)])).IsHamiltonian
  have hadj (a b : Fin 3) (hab : a ≠ b) (h : ((a : ℕ), (b : ℕ)) ∈ [(0, 1), (1, 2), (2, 0)]) :
      (Graph (3, [(0, 1), (1, 2), (2, 0)])).Adj a b :=
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hab, Or.inl h⟩
  refine SimpleGraph.IsHamiltonian.of_cyclic_list _ [0, 1, 2, 0] (by simp) rfl ?_ (by decide)
    (by decide) (by decide)
  exact List.isChain_cons_cons.mpr ⟨hadj 0 1 (by decide) (by decide),
    List.isChain_cons_cons.mpr ⟨hadj 1 2 (by decide) (by decide),
      List.isChain_cons_cons.mpr ⟨hadj 2 0 (by decide) (by decide), List.isChain_singleton _⟩⟩⟩

-- Three vertices and no edges: well formed, but no Hamiltonian cycle.
private def empty3 : HamiltonianCycleUndirectedInstance := (3, [])

private theorem empty3_rejected :
    hamiltonianCycleUndirectedDec (bitEncode empty3) = false := by
  classical
  simp only [hamiltonianCycleUndirectedDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, -, hham⟩
  obtain ⟨a, p, hp⟩ := hham (by rw [Fintype.card_fin]; decide)
  cases p with
  | nil => exact absurd hp.isCycle.not_nil (by simp)
  | cons h q =>
    have h' := (SimpleGraph.fromRel_adj _ _ _).mp h
    simp [empty3] at h'

-- The two-vertex graph with one edge has no cycle.
example : hamiltonianCycleUndirectedDec
    (bitEncode ((2, [(0, 1)]) : HamiltonianCycleUndirectedInstance)) = false := by
  classical
  simp [hamiltonianCycleUndirectedDec, HamiltonianCycleUndirectedFeasible]

-- An edge listed together with its reversal, or with an endpoint out of range, makes the instance
-- malformed.
example : hamiltonianCycleUndirectedDec
    (bitEncode ((3, [(0, 1), (1, 0), (1, 2), (2, 0)]) : HamiltonianCycleUndirectedInstance)) =
      false := by
  classical
  simp [hamiltonianCycleUndirectedDec, WellFormed]

example : hamiltonianCycleUndirectedDec
    (bitEncode ((3, [(0, 1), (1, 3), (2, 0)]) : HamiltonianCycleUndirectedInstance)) = false := by
  classical
  simp [hamiltonianCycleUndirectedDec, WellFormed]

example : hamiltonianCycleUndirectedDec [true] = false := by
  have hd : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCycleUndirectedDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length ∧
      R (bitEncode triangle, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode empty3).length →
      R (bitEncode empty3, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := hamiltonianCycleUndirected_mem_NP
  refine ⟨p, R, hR, (h _).mp triangle_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode empty3, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [empty3_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.HamiltonianCycleUndirectedMemNP
