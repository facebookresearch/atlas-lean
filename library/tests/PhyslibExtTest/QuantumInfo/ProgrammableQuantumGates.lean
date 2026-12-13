/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.ProgrammableQuantumGates
import QuantumInfo.States.Pure.Qubit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

noncomputable section

open ProgrammableGates Complex Braket Matrix Finset
open scoped Matrix Kronecker

namespace ProgrammableGateExamples

/-- A deterministic processor: program zero applies $X$, program one applies $Z$. -/
private def controlledXZ : Matrix.unitaryGroup (Qubit × Qubit) ℂ :=
  let A : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ := .of fun i j ↦
    if i.2 = j.2 then (if i.2 = 0 then Qubit.X.val else Qubit.Z.val) i.1 j.1 else 0
  ⟨A, by
    constructor <;> ext ⟨a, b⟩ ⟨i, j⟩ <;>
      fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, Qubit.X, Qubit.Z]⟩

example : Implements controlledXZ Qubit.X (Ket.basis 0) ∧
    Implements controlledXZ Qubit.Z (Ket.basis 1) ∧
    Braket.dot ((Ket.basis (0 : Qubit)) : Bra Qubit) (Ket.basis 1) = 0 := by
  have h (i : Qubit) : Implements controlledXZ (if i = 0 then Qubit.X else Qubit.Z)
      (Ket.basis i) := by
    intro x; refine ⟨Ket.basis i, ?_⟩; funext ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> fin_cases i <;>
      norm_num [controlledXZ, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Qubit.X, Qubit.Z, Ket.prod, Ket.basis, Ket.apply]
  have hx := h 0; have hz := h 1; simp only [ite_true] at hx; norm_num at hz
  refine ⟨hx, hz, no_programming controlledXZ Qubit.X Qubit.Z _ _ hx hz ?_⟩
  rintro ⟨z, _, e⟩; have e₀ := congrFun₂ e 0 0; norm_num [Qubit.X, Qubit.Z] at e₀

-- The Bell encodings of X and Z also have disjoint computational supports. Not every pair
-- of inequivalent gates has orthogonal Bell encodings: identity and S overlap by (1+i)/2.
example : Braket.dot ((bellProgram Qubit.X) : Bra _) (bellProgram Qubit.Z) = 0 ∧
    Braket.dot ((bellProgram 1) : Bra _) (bellProgram Qubit.S) = (1 + I) / 2 := by
  constructor <;>
    norm_num [Braket.dot, Ket.to_bra, Bra.apply, Ket.apply, bellProgram, Qubit.X, Qubit.Z,
      Qubit.S, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, ← mul_assoc,
      ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]
  ring

/-- Non-real input $(|0\rangle+i|1\rangle)/\sqrt2$. -/
private def plusI : Ket Qubit where
  vec a := ((Real.sqrt 2 : ℂ)⁻¹) * (if a = 0 then 1 else I)
  normalized' := by norm_num [Fin.sum_univ_two, inv_pow, Real.sq_sqrt]

/-- Result of the bit flip on the non-real test input. -/
private def flipped : Ket Qubit where
  vec := ![(Real.sqrt 2 : ℂ)⁻¹ * I, (Real.sqrt 2 : ℂ)⁻¹]
  normalized' := by norm_num [Fin.sum_univ_two, inv_pow, Real.sq_sqrt]

-- The heralding probability is 1/4 and the normalized last qubit is (i,1)/√2, not its conjugate.
example : let Φ := Ket.MES Qubit
    let R := (MState.pure Φ).m ⊗ₖ (1 : Matrix Qubit Qubit ℂ)
    let v := fun z : (Qubit × Qubit) × Qubit ↦ plusI z.1.1 * bellProgram Qubit.X (z.1.2, z.2)
    let w := R *ᵥ v
    (∑ i, Complex.normSq (w i)) = 1 / 4 ∧ (2 : ℂ) • w = (Φ.prod flipped).vec := by
  obtain ⟨_, _, _, hprob, y, hy, hbranch, _⟩ := heralded_qubit_gate Qubit.X plusI
  have h : y = flipped := by
    apply Ket.ext; intro i; change y.vec i = _; rw [hy]; fin_cases i <;>
      norm_num [Qubit.X, plusI, flipped, Ket.apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hprob, ?_⟩; rw [hbranch, smul_smul, h]; norm_num

end ProgrammableGateExamples
