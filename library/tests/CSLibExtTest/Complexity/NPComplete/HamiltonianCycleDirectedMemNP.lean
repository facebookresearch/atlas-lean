/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCycleDirectedMemNP

/-!
# HAMILTONIAN CYCLE (DIRECTED) NP membership tests

The tests decide the directed triangle, which has a directed Hamiltonian cycle, and one vertex
with no arc, which has none, and they extract the verifier that NP membership provides: it accepts
a certificate within the polynomial bound for the triangle and rejects every certificate within
the bound for the single vertex.

Adapted code: the directed triangle and the proof that it is accepted are adapted from the tests
of `HamiltonianCycleDirectedDefs`, and the extraction of the verifier follows the last example of
the tests of `ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianCycleDirectedMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleDirected

-- The directed triangle `0 → 1 → 2 → 0`.
private def dtri : HamiltonianCycleDirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

private theorem dtri_accepted : hamiltonianCycleDirectedDec (bitEncode dtri) = true := by
  have hw : WellFormed dtri := by unfold WellFormed; decide
  have hf : HamiltonianCycleDirectedFeasible dtri :=
    ⟨[0, 1, 2], by decide, rfl, by decide, by decide⟩
  simp [hamiltonianCycleDirectedDec, bitDecode_bitEncode, hw, hf]

-- One vertex and no arc: well formed, but a cycle through the vertex would need a loop.
private def single : HamiltonianCycleDirectedInstance := (1, [])

private theorem single_rejected : hamiltonianCycleDirectedDec (bitEncode single) = false := by
  have hf : ¬ HamiltonianCycleDirectedFeasible single := by
    rintro ⟨c, -, -, -, hadj⟩
    have h := hadj 0 Nat.one_pos
    simp [DAdj, single] at h
  simp [hamiltonianCycleDirectedDec, bitDecode_bitEncode, hf]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode dtri).length ∧
      R (bitEncode dtri, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode single).length →
      R (bitEncode single, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := hamiltonianCycleDirected_mem_NP
  refine ⟨p, R, hR, (h _).mp dtri_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode single, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [single_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.HamiltonianCycleDirectedMemNP
