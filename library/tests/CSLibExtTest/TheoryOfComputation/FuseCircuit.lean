/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.FuseCircuit
import Mathlib.Tactic.FinCases

/-!
# Tests for fuse circuits

A circuit on the three wires `0`, `1`, `2` with one or gate, from input wire `0` to output wire
`1`, and one and gate, from input wires `1` and `2` to output wire `0`. Its final state from the
initial condition `{0}` is `{0, 1}`, wire `2` is not on in that final state, and its final state
from the empty initial condition is empty.
-/

namespace CSLibExtTest.TheoryOfComputation.FuseCircuit

open Cslib.AbelianSandpileWanted

/-- The or gate from input wire `0` to output wire `1`. -/
private def orGate₀₁ : OrGate (Fin 3) := ⟨{0}, {1}⟩

/-- The and gate from input wires `1` and `2` to output wire `0`. -/
private def andGate₁₂ : AndGate (Fin 3) := ⟨{1, 2}, {0}⟩

/-- The circuit with these two gates. -/
private def circuit : FuseCircuit (Fin 3) := ⟨{andGate₁₂}, {orGate₀₁}⟩

/-- One step of the circuit sends `{0, 1}` to itself. -/
private theorem step_zero_one : circuit.step {0, 1} = {0, 1} := by
  ext w
  rw [FuseCircuit.mem_step]
  fin_cases w <;>
    simp [circuit, orGate₀₁, andGate₁₂, Set.insert_subset_iff, Set.Nonempty]

/-- From the initial condition `{0}`, the final state is `{0, 1}`. -/
example : circuit.finalState {0} = {0, 1} := by
  refine (circuit.isLeast_finalState {0}).unique ⟨⟨by simp, step_zero_one⟩, ?_⟩
  rintro S ⟨h₀, hS⟩
  have h0 : (0 : Fin 3) ∈ S := h₀ rfl
  have h1 : (1 : Fin 3) ∈ S := by
    rw [← hS, FuseCircuit.mem_step]
    exact Or.inr (Or.inr ⟨orGate₀₁, rfl, ⟨0, rfl, h0⟩, rfl⟩)
  exact Set.insert_subset h0 (Set.singleton_subset_iff.2 h1)

/-- Wire `2` is not on in the final state from the initial condition `{0}`. -/
example : ¬ circuit.IsOn {0} 2 := by
  rw [FuseCircuit.isOn_iff]
  intro h
  have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) :=
    (circuit.isLeast_finalState {0}).2 ⟨by simp, step_zero_one⟩ h
  simp at h2

/-- From the empty initial condition, the final state is empty. -/
example : circuit.finalState ∅ = ∅ := by
  refine (circuit.isLeast_finalState ∅).unique ⟨⟨subset_rfl, ?_⟩, fun S hS => Set.empty_subset S⟩
  ext w
  rw [FuseCircuit.mem_step]
  simp [circuit, orGate₀₁, andGate₁₂]

end CSLibExtTest.TheoryOfComputation.FuseCircuit
