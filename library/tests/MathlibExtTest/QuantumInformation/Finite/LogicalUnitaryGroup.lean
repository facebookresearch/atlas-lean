/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Finite.LogicalUnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Logical unitary group checks

Check the zero code, the whole space, and the line spanned by the first coordinate in `ℂ²`.
On that line the phase `diag(i, 1)` acts as `i`, its square as `-1`, and its adjoint as `-i`;
the coordinate swap is not logical. The logical condition on this code is the vanishing of
one matrix entry.
-/

open Matrix MathlibExt.QuantumInformation.Finite
open scoped Matrix

namespace LogicalUnitaryGroupTest

private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ

private def P : M₂ := !![1, 0; 0, 0]
private def phase : M₂ := !![Complex.I, 0; 0, 1]
private def swap : M₂ := !![0, 1; 1, 0]

private theorem proj_h : Pᴴ = P := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P]

private theorem proj_sq : P * P = P := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]

private theorem phase_unitary : phase ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phase, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

private theorem swap_unitary : swap ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swap, Matrix.mul_apply, Fin.sum_univ_two]

-- Every unitary preserves the zero code and the whole space.
example (U : Matrix.unitaryGroup (Fin 2) ℂ) : (0 : M₂) * ↑U * 0 = ↑U * 0 := by simp
example (U : Matrix.unitaryGroup (Fin 2) ℂ) : (1 : M₂) * ↑U * 1 = ↑U * 1 := by simp

example : P * (1 : M₂) * P = P ∧ (1 : M₂) * P = P := by simpa using proj_sq

private theorem phase_action (z : ℂ) :
    let D : M₂ := !![z, 0; 0, 1]
    P * D * P = !![z, 0; 0, 0] ∧ D * P = !![z, 0; 0, 0] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [P, Matrix.mul_apply, Fin.sum_univ_two]

example : P * phase * P = !![Complex.I, 0; 0, 0] ∧ phase * P = !![Complex.I, 0; 0, 0] :=
  phase_action Complex.I

example : P * (phase * phase) * P = !![-1, 0; 0, 0] ∧
    (phase * phase) * P = !![-1, 0; 0, 0] := by
  have hs : phase * phase = !![-1, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [phase, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
  rw [hs]
  exact phase_action (-1)

example : P * phaseᴴ * P = !![-Complex.I, 0; 0, 0] ∧ phaseᴴ * P = !![-Complex.I, 0; 0, 0] := by
  have hs : phaseᴴ = !![-Complex.I, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [phase]
  rw [hs]
  exact phase_action (-Complex.I)

private theorem logical_iff_entry (A : M₂) : P * A * P = A * P ↔ A 1 0 = 0 := by
  constructor
  · intro h
    have h10 := congrArg (fun B : M₂ => B 1 0) h
    simpa [P, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, eq_comm] using h10
  · intro h
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h]

private theorem swap_not_logical : P * swap * P ≠ swap * P := by
  rw [ne_eq, logical_iff_entry]
  simp [swap]

example : IsClosed {A : M₂ | A ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ P * A * P = A * P} := by
  simp only [logical_iff_entry]
  exact (isClosed_unitary (R := M₂)).inter
    (isClosed_eq (continuous_id.matrix_elem 1 0) continuous_const)

-- Use the public theorem to recover closure and exclusion in the actual subgroup.
example : ∃ H : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ),
    (1 : Matrix.unitaryGroup (Fin 2) ℂ) ∈ H ∧
    (⟨phase, phase_unitary⟩ : Matrix.unitaryGroup (Fin 2) ℂ) ^ 2 ∈ H ∧
    (⟨phase, phase_unitary⟩ : Matrix.unitaryGroup (Fin 2) ℂ)⁻¹ ∈ H ∧
    (⟨swap, swap_unitary⟩ : Matrix.unitaryGroup (Fin 2) ℂ) ∉ H ∧
    IsClosed (H : Set (Matrix.unitaryGroup (Fin 2) ℂ)) := by
  obtain ⟨H, hmem, hclosed, _⟩ := exists_closed_logicalUnitarySubgroup P proj_h proj_sq
  have hphase := phase_action Complex.I
  have hp : (⟨phase, phase_unitary⟩ : Matrix.unitaryGroup (Fin 2) ℂ) ∈ H :=
    (hmem _).2 (hphase.1.trans hphase.2.symm)
  exact ⟨H, H.one_mem, H.pow_mem hp 2, H.inv_mem hp, fun h => swap_not_logical ((hmem _).1 h),
    hclosed⟩

end LogicalUnitaryGroupTest
