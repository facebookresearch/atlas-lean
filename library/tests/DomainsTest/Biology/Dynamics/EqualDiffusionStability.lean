/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.EqualDiffusionStability
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for equal diffusion stability

A two-species linear reaction with Jacobian `[[-1, -1], [1, -1]]` has damped oscillatory
modes. With diffusion rate `1` and squared wavenumber `2`, the tests exercise Hurwitz
stability and the exclusion of Turing and wave neutral and growing modes. Additional tests
cover a real spectral mode, zero diffusion, and an empty index type.

Source: E. Villar-Sepúlveda and A. R. Champneys, *General conditions for Turing and wave
instabilities in reaction–diffusion systems*, J. Math. Biol. 86 (2023), 39, Section 4,
Theorem 3, doi:10.1007/s00285-023-01870-3.
-/

@[expose] public section

namespace DomainsTest.Biology.EqualDiffusionStability

open Matrix
open Domains.Biology.EqualDiffusionStability

private def J : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1; 1, -1]

private theorem stable : J.IsHurwitz := by
  intro z hz
  have hd : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z -
      J.map (algebraMap ℝ ℂ)).det = 0 := by
    simpa only [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] using hz
  have heq : (z + 1) * (z + 1) + 1 = 0 := by
    simpa [J, det_fin_two, algebraMap_matrix_apply] using hd
  have hre : (z.re + 1) * (z.re + 1) - z.im * z.im + 1 = 0 := by
    simpa using congrArg Complex.re heq
  have him : (z.re + 1) * z.im + z.im * (z.re + 1) = 0 := by
    simpa using congrArg Complex.im heq
  by_cases hi : z.im = 0
  · nlinarith
  · have hprod : (z.re + 1) * z.im = 0 := by linarith
    have hr := (mul_eq_zero.mp hprod).resolve_right hi
    linarith

private def A : Matrix (Fin 2) (Fin 2) ℝ := J - (2 : ℝ) • diagonal (fun _ => (1 : ℝ))

private theorem mode_stability :
    A.IsHurwitz ∧ A.det ≠ 0 ∧
      (∀ ω : ℝ, ω ≠ 0 → (ω : ℂ) * Complex.I ∉ spectrum ℂ (A.map (algebraMap ℝ ℂ))) ∧
      (∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), z.im = 0 → ¬ 0 < z.re) ∧
      (∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), z.im ≠ 0 → ¬ 0 < z.re) := by
  exact isHurwitz_sub_smul_diagonal_of_forall_eq (fun y => J *ᵥ y) 0
    (LinearMap.toContinuousLinearMap (mulVecLin J)).differentiableAt
    (mulVec_zero J) (MetaMathlibExt.jacobianMatrix_fun_mulVec J 0) stable
    (fun _ => 1) 1 (by norm_num) (fun _ => rfl) 2 (by norm_num)

example : (-3 : ℂ) + Complex.I ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  norm_num [A, J, det_fin_two, algebraMap_matrix_apply, Complex.ext_iff]

example : A.IsHurwitz := mode_stability.1

example : A.det ≠ 0 := mode_stability.2.1

example : Complex.I ∉ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
  simpa using mode_stability.2.2.1 1 (by norm_num)

example (z : ℂ) (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)))
    (hi : z.im = 0) : ¬ 0 < z.re :=
  mode_stability.2.2.2.1 z hz hi

example (z : ℂ) (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)))
    (hi : z.im ≠ 0) : ¬ 0 < z.re :=
  mode_stability.2.2.2.2 z hz hi

example : J.IsHurwitz := by
  have h := isHurwitz_sub_smul_diagonal_of_forall_eq (fun y => J *ᵥ y) 0
    (LinearMap.toContinuousLinearMap (mulVecLin J)).differentiableAt
    (mulVec_zero J) (MetaMathlibExt.jacobianMatrix_fun_mulVec J 0) stable
    (fun _ => 0) 0 (by norm_num) (fun _ => rfl) 2 (by norm_num)
  simpa using h.1

example :
    let M := (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (2 : ℝ) • diagonal (fun _ => (1 : ℝ))
    M.IsHurwitz ∧
      ∀ z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), z.im = 0 → ¬ 0 < z.re := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (-1 : ℝ) • 1
  have h := isHurwitz_sub_smul_diagonal_of_forall_eq (fun y => M *ᵥ y) 0
    (LinearMap.toContinuousLinearMap (mulVecLin M)).differentiableAt
    (mulVec_zero M) (MetaMathlibExt.jacobianMatrix_fun_mulVec M 0)
    (isHurwitz_smul_one (by norm_num)) (fun _ => 1) 1 (by norm_num)
    (fun _ => rfl) 2 (by norm_num)
  exact ⟨h.1, h.2.2.2.1⟩

example : (-3 : ℂ) ∈ spectrum ℂ
    (((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (2 : ℝ) • diagonal (fun _ => (1 : ℝ))).map (algebraMap ℝ ℂ)) := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  norm_num [det_fin_two, algebraMap_matrix_apply]

example : (0 : Matrix (Fin 0) (Fin 0) ℝ).det ≠ 0 := by
  let M : Matrix (Fin 0) (Fin 0) ℝ := 0
  have h := isHurwitz_sub_smul_diagonal_of_forall_eq (fun y => M *ᵥ y) 0
    (LinearMap.toContinuousLinearMap (mulVecLin M)).differentiableAt
    (mulVec_zero _) (MetaMathlibExt.jacobianMatrix_fun_mulVec _ 0)
    (fun z hz => by simp [spectrum.of_subsingleton] at hz)
    (fun _ => 1) 1 (by norm_num) (fun _ => rfl) 2 (by norm_num)
  convert h.2.1 using 1; simp [M]

end DomainsTest.Biology.EqualDiffusionStability
