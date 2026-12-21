/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.LinearDifferenceStability
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Filter
open scoped Matrix.Norms.Operator Topology

namespace MathlibExtTest.Analysis.ODE.LinearDifferenceStability

open MathlibExt.Analysis.ODE.LinearDifferenceStability

private def nilpotentStep : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 0, 0]

private theorem nilpotentStep_sq : nilpotentStep ^ 2 = 0 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nilpotentStep, Matrix.mul_apply, Fin.sum_univ_two]

-- The map can enlarge one step by a factor of two, so it is not a one-step contraction.
example : (2 : ℝ) ≤ ‖nilpotentStep‖ := by
  simpa [nilpotentStep] using Matrix.norm_apply_le_linfty_opNorm nilpotentStep 0 1

-- Despite the transient growth, the second iterate and all subsequent iterates vanish.
-- This supplies the convergence hypothesis without using any spectral stability result.
example : HasGeometricPowerBound nilpotentStep := by
  apply (hasGeometricPowerBound_iff_tendsto_pow_mulVec nilpotentStep).mpr
  intro v
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  have h : k = k - 2 + 2 := by omega
  conv_rhs => rw [h, pow_add, nilpotentStep_sq, mul_zero, Matrix.zero_mulVec]

private def quarterTurn : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

-- A real rotation has an eigenvalue I of modulus one after complexification.
-- This rules out accepting the closed unit disk or checking real eigenvalues alone.
example : ¬ HasGeometricPowerBound quarterTurn := by
  intro h
  have rootI : (quarterTurn.map Complex.ofReal).charpoly.IsRoot Complex.I := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.det_fin_two]
    simp [quarterTurn, Matrix.scalar_apply, Matrix.sub_apply]
  have hcrit := real_stability_criterion quarterTurn norm zero_lt_one zero_lt_one (fun _ => by simp)
  have hr := (hcrit.1.out 2 1).mp h
  have hi := hr Complex.I rootI
  simp at hi

-- Use a different norm function at the prescribed rate 1/2. A change in rate would not pass.
example : ∃ C > 0, ∀ k : ℕ, 2 * ‖nilpotentStep ^ k‖ ≤ C * (1 / 2 : ℝ) ^ k := by
  have hcompare (B : Matrix (Fin 2) (Fin 2) ℝ) :
      ‖B‖ ≤ (1 / 2 : ℝ) * (2 * ‖B‖) ∧ 2 * ‖B‖ ≤ 2 * ‖B‖ := by
    rw [← mul_assoc]
    norm_num
  apply (exists_norm_pow_le_iff_of_comparable nilpotentStep (fun B => 2 * ‖B‖)
    (by norm_num) (by norm_num) hcompare (1 / 2)).mp
  refine ⟨4, by norm_num, fun k => ?_⟩
  rcases k with _ | k
  · norm_num
  rcases k with _ | k
  · have hsup : (Finset.univ : Finset (Fin 2)).sup
        (fun i => ∑ j : Fin 2, ‖nilpotentStep i j‖₊) ≤ (2 : NNReal) := by
      apply Finset.sup_le
      intro i _
      fin_cases i <;> norm_num [Fin.sum_univ_two, nilpotentStep]
    have hnorm : ‖nilpotentStep‖ ≤ 2 := by
      rw [Matrix.linfty_opNorm_def]
      exact_mod_cast hsup
    norm_num at ⊢
    exact hnorm
  · rw [show k + 1 + 1 = k + 2 by rfl, pow_add, nilpotentStep_sq, mul_zero, norm_zero]
    positivity

end MathlibExtTest.Analysis.ODE.LinearDifferenceStability
