/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.StateCircuitDepth

/-!
# Tests: circuit depth of a quantum state

Concrete checks for `StateCircuitDepth`: a layer may not reuse a qubit, the reduced state
keeps the low-order qubits and traces out the high-order ones, depth zero leaves `|00⟩`
unchanged while one two-qubit gate prepares `|11⟩` (so `|11⟩⟨11|` has circuit depth exactly
`1`), and the all-zero family is trivial.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QuantumGates.StateCircuitDepthTests

set_option autoImplicit false

open Cslib.Complexity.Classes

/-- The density matrix `|11⟩⟨11|` on two qubits (basis index `3`). -/
noncomputable def rho11 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  Matrix.of fun s t => if s.val = 3 ∧ t.val = 3 then 1 else 0

/-- The matrix of `X ⊗ X` on pairs of bits: it flips both bits. -/
noncomputable def flipBoth : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => if q = (p.1.rev, p.2.rev) then 1 else 0

theorem flipBoth_mem : flipBoth ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [flipBoth, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.star_apply]

/-- `X ⊗ X` on qubits `0` and `1` of two qubits. -/
noncomputable def flipGate : TwoQubitGate 2 :=
  ⟨0, 1, by decide, by decide, ⟨flipBoth, flipBoth_mem⟩⟩

/-- One gate is a layer. -/
example : IsLayer [flipGate] := by
  simp [IsLayer]

/-- Two gates sharing a qubit are not a layer. -/
example : ¬ IsLayer [flipGate, flipGate] := by
  simp [IsLayer, flipGate]

/-- The reduced state keeps the low-order qubit: the vector `|q₀ = 0, q₁ = 1⟩` (index `2`) on
one system qubit and one ancilla reduces to `|0⟩⟨0|`, not `|1⟩⟨1|`. -/
example : reducedState 1 1 (fun s => if s.val = 2 then 1 else 0) =
    Matrix.of fun s t => if s.val = 0 ∧ t.val = 0 then 1 else 0 := by
  ext s t
  simp only [reducedState, MathlibExt.LinearAlgebra.Matrix.PartialTrace.partialTraceRight_apply,
    Matrix.of_apply, qubitSplit_apply_val]
  fin_cases s <;> fin_cases t <;> simp

/-- `X ⊗ X` maps `|00⟩` to `|11⟩`. -/
theorem applyLayers_flipGate :
    applyLayers [[flipGate]] (zeroState 2) = fun s => if s.val = 3 then 1 else 0 := by
  funext s
  fin_cases s <;>
    simp [applyLayers, TwoQubitGate.apply, flipGate, flipBoth, Fintype.sum_prod_type,
      qBit, setBits, zeroState]

/-- One layer prepares `|11⟩⟨11|`, with no ancilla. -/
theorem rho11_prepared_one : IsPreparedInDepth 2 rho11 1 := by
  refine ⟨0, [[flipGate]], le_rfl, by simp [IsLayer], ?_⟩
  rw [applyLayers_flipGate]
  ext s t
  simp only [reducedState, MathlibExt.LinearAlgebra.Matrix.PartialTrace.partialTraceRight_apply,
    Matrix.of_apply, qubitSplit_apply_val, rho11]
  rw [Finset.sum_eq_single (⟨0, by norm_num⟩ : Fin (2 ^ 0))
    (fun r _ hr => (hr (Fin.ext (by have := r.isLt; simp at this; omega))).elim) (by simp)]
  fin_cases s <;> fin_cases t <;> simp

/-- Depth zero cannot prepare `|11⟩⟨11|`, whatever the number of ancillas: every reduced state
of the all-zero state has entry `0` at `(3, 3)`. -/
theorem rho11_not_prepared_zero : ¬ IsPreparedInDepth 2 rho11 0 := by
  rw [isPreparedInDepth_zero_iff]
  rintro ⟨a, h⟩
  have h33 := congrFun (congrFun h 3) 3
  rw [reducedState_zeroState_apply] at h33
  simp [rho11] at h33

/-- The circuit depth of `|11⟩⟨11|` is exactly `1`. -/
example : stateCircuitDepth 2 rho11 = 1 := by
  refine le_antisymm (Nat.sInf_le rho11_prepared_one) ?_
  by_contra h
  have h0 : stateCircuitDepth 2 rho11 = 0 := by omega
  have hp : IsPreparedInDepth 2 rho11 (stateCircuitDepth 2 rho11) :=
    Nat.sInf_mem (s := {d | IsPreparedInDepth 2 rho11 d}) ⟨1, rho11_prepared_one⟩
  rw [h0] at hp
  exact rho11_not_prepared_zero hp

/-- The family of all-zero states `|0⋯0⟩⟨0⋯0|` is trivial, with depth `0` for every `n`. -/
example : IsTrivialStateFamily fun n =>
    Matrix.of fun (s t : Fin (2 ^ n)) => if s.val = 0 ∧ t.val = 0 then (1 : ℂ) else 0 := by
  rw [isTrivialStateFamily_iff]
  refine ⟨0, fun n => (isPreparedInDepth_zero_iff _).mpr ⟨0, ?_⟩⟩
  ext s t
  rw [reducedState_zeroState_apply]
  rfl

end Cslib.Complexity.Classes.QuantumGates.StateCircuitDepthTests
