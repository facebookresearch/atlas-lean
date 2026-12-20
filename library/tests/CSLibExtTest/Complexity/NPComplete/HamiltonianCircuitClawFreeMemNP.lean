/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitClawFreeMemNP

/-!
# Certificate tests for HAMILTONIAN CIRCUIT on claw-free graphs

The verifier works on every encoding of a yes-instance, and rejects bounded witnesses for the
single edge on two vertices and the triangle with a reversed duplicate edge.
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitClawFreeMemNP

open MetaMathlibExt BitstringEncoding Complexity.NPComplete
open HamiltonianCircuitClawFree
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance
  HamiltonianCycleUndirectedFeasible)

private def singleEdge : HamiltonianCycleUndirectedInstance := (2, [(1, 0)])
private def repeated : HamiltonianCycleUndirectedInstance :=
  (3, [(0, 1), (1, 2), (2, 0), (1, 0)])

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
    (∀ (x : List Bool) (i : HamiltonianCycleUndirectedInstance), bitDecode x = some i →
      WellFormed i → HamiltonianCycleUndirectedFeasible i →
      ∃ w, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
    (∀ i ∈ [singleEdge, repeated], ∀ w : List Bool, w.length ≤ p.eval (bitEncode i).length →
      R (bitEncode i, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := hamiltonianCircuitClawFree_mem_NP
  refine ⟨p, R, hR, fun x i hx hw hf => (h x).1 ?_, fun i hi w hlen => ?_⟩
  · simp [hamiltonianCircuitClawFreeDec, hx, hw, hf]
  · rw [← Bool.not_eq_true]
    intro hp
    have ha := (h _).2 ⟨w, hlen, hp⟩
    simp only [hamiltonianCircuitClawFreeDec, bitDecode_bitEncode, decide_eq_true_eq] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact absurd ha.2.1 (by decide)
    · exact ha.1.1.2.2 (0, 1) (by decide) |>.2.2.2 (by decide)

end CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitClawFreeMemNP
