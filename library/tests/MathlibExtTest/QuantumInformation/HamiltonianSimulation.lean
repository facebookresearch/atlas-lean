/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.HamiltonianSimulation
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.QuantumInformation.HamiltonianSimulation
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

private abbrev Sys := Fin 1
private abbrev Anc := Fin 2

private def rotation : Matrix (Anc × Sys) (Anc × Sys) ℂ :=
  Matrix.of fun a b ↦
    if a.1 = b.1 then ((4 / 5 : ℝ) : ℂ)
    else if a.1 = 0 then ((-3 / 5 : ℝ) : ℂ) else ((3 / 5 : ℝ) : ℂ)

private theorem rotation_unitary : rotation ∈ Matrix.unitaryGroup (Anc × Sys) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [rotation, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.one_apply, Matrix.conjTranspose_apply, map_ofNat]

-- This is a unitary whose compressed error on the initialized block is only 1/5.
example : rotation ∈ Matrix.unitaryGroup (Anc × Sys) ℂ ∧
    ‖rotation (0, 0) (0, 0) - 1‖ ≤ (1 / 2 : ℝ) := by
  refine ⟨rotation_unitary, ?_⟩
  change ‖((4 / 5 : ℝ) : ℂ) - 1‖ ≤ (1 / 2 : ℝ)
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
  norm_num

-- The leaked component alone is 3/5, so the full error exceeds 1/2.
example : ¬ SimulatesOnInitializedAncilla (0 : Matrix Sys Sys ℂ) 0 (1 / 2) (0 : Anc)
    rotation := by
  intro h
  let ψ : EuclideanSpace ℂ Sys := PiLp.single 2 0 1
  have hψ : ‖ψ‖ = 1 := by simp [ψ, PiLp.norm_single]
  let out : EuclideanSpace ℂ (Anc × Sys) :=
    WithLp.toLp 2 (rotation *ᵥ WithLp.ofLp (initialized (0 : Anc) ψ))
  have hfull : ‖out - initialized (0 : Anc) ψ‖ ≤ (1 / 2 : ℝ) := by
    simpa [out, WithLp.toLp_ofLp] using h.2.2.2.2.2 ψ hψ
  have ht := (PiLp.norm_apply_le (out - initialized (0 : Anc) ψ) ((1 : Anc), (0 : Sys))).trans hfull
  have heval : (out - initialized (0 : Anc) ψ) (1, 0) = ((3 / 5 : ℝ) : ℂ) := by
    change out (1, 0) - 0 = _
    rw [sub_zero]
    simp [out, initialized, ψ, Matrix.mulVec, dotProduct, rotation, Fintype.sum_prod_type]
  rw [heval, Complex.norm_real] at ht
  norm_num at ht

-- The exact evolution at time zero leaves every initialized input unchanged.
example : SimulatesOnInitializedAncilla (0 : Matrix Sys Sys ℂ) 0 (1 / 2) (0 : Anc) 1 := by
  refine ⟨⟨0⟩, Matrix.IsHermitian.ext (by simp), by norm_num, by norm_num, one_mem _, ?_⟩
  intro ψ _
  simp

private theorem quarterTurn :
    NormedSpace.exp ((-(Real.pi / 2)) • (Complex.I • (1 : Matrix Sys Sys ℂ))) =
      -Complex.I • 1 := by
  rw [← smul_assoc, Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal,
    Matrix.smul_one_eq_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  congr 1
  funext i
  simpa [Algebra.smul_def, Complex.ofReal_div, neg_div] using Complex.exp_neg_pi_div_two_mul_I

private theorem negI_unitary :
    -Complex.I • (1 : Matrix (Unit × Sys) (Unit × Sys) ℂ) ∈
      Matrix.unitaryGroup (Unit × Sys) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_smul, star_neg, star_one, Complex.star_def,
    Complex.conj_I, neg_neg, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul,
    neg_mul, Complex.I_mul_I, neg_neg, one_smul]

-- Nonzero time distinguishes the prescribed phase from the identity or reversed evolution.
example : SimulatesOnInitializedAncilla (1 : Matrix Sys Sys ℂ) (Real.pi / 2) (1 / 2) ()
    (-Complex.I • 1) := by
  refine ⟨⟨0⟩, Matrix.isHermitian_one, by norm_num, by norm_num, negI_unitary, ?_⟩
  intro ψ _
  rw [quarterTurn]
  have heq :
      WithLp.toLp 2 ((-Complex.I • (1 : Matrix (Unit × Sys) (Unit × Sys) ℂ)) *ᵥ
        WithLp.ofLp (initialized () ψ)) =
      initialized () (WithLp.toLp 2 ((-Complex.I • (1 : Matrix Sys Sys ℂ)) *ᵥ WithLp.ofLp ψ)) := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec]
    ext ⟨u, i⟩
    cases u
    simp [initialized]
  rw [heq, sub_self, norm_zero]
  norm_num

-- The opposite phase differs by norm two even with just one initialized basis vector.
example : ¬ SimulatesOnInitializedAncilla (1 : Matrix Sys Sys ℂ) (Real.pi / 2) (1 / 2) ()
    (Complex.I • 1) := by
  intro h
  let ψ : EuclideanSpace ℂ Sys := PiLp.single 2 0 1
  have hψ : ‖ψ‖ = 1 := by simp [ψ, PiLp.norm_single]
  have hfull := h.2.2.2.2.2 ψ hψ
  rw [quarterTurn] at hfull
  have hentry := (PiLp.norm_apply_le _ ((), (0 : Sys))).trans hfull
  have hbad : ‖Complex.I - -Complex.I‖ ≤ (1 / 2 : ℝ) := by
    simpa [initialized, ψ, Matrix.smul_mulVec] using hentry
  rw [show Complex.I - -Complex.I = (2 : ℂ) * Complex.I by ring, norm_mul, Complex.norm_I,
    mul_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real] at hbad
  norm_num at hbad

-- There are no unit inputs in dimension zero; that does not make it a valid problem instance.
example : ¬ SimulatesOnInitializedAncilla (0 : Matrix (Fin 0) (Fin 0) ℂ) 0 (1 / 2) (0 : Anc) 1 :=
  fun h ↦ h.1.elim Fin.elim0

-- The set of available operations matters, even for a zero Hamiltonian.
example : IsEmpty (SumOfTermsAccess (0 : Matrix Sys Sys ℂ) Unit (fun _ ↦ False)) := by
  exact ⟨fun A ↦ (A.implements () 0).elim (fun _ h ↦ h.1)⟩

-- A nonzero diagonal entry cannot be covered when there are no sparsity slots.
example : IsEmpty (SparseHamiltonianAccess Unit (fun _ ↦ 1) (1 : Matrix Sys Sys ℂ) 0) := by
  refine ⟨fun A ↦ ?_⟩
  obtain ⟨i, _⟩ := A.covers 0 0 (by simp)
  exact Fin.elim0 i

private def imaginaryPair : Matrix Anc Anc ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then Complex.I else -Complex.I

private def imaginaryFormat (q : Fin 3) : ℂ :=
  if q = 0 then 0 else if q = 1 then Complex.I else -Complex.I

-- The queried entry must not be transposed: the two off-diagonal values are I and -I.
example (A : SparseHamiltonianAccess (Fin 3) imaginaryFormat imaginaryPair 1) :
    imaginaryFormat (A.entry.answer (0, 1)) = Complex.I := by
  simpa [imaginaryPair] using A.entry_correct 0 1

-- A lookup cannot use a code of its own choosing to represent 1 when the fixed format lacks it.
example : IsEmpty (SparseHamiltonianAccess Unit (fun _ ↦ 0) (1 : Matrix Sys Sys ℂ) 1) := by
  refine ⟨fun A ↦ ?_⟩
  have h := A.entry_correct 0 0
  simp at h
