/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.SelfPredictiveLearning
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Tests for self-predictive learning

Two states, `T` the swap matrix, unit weights and one feature, so that a representation is a
column `(cos θ, sin θ)`, the trace objective is `(sin 2θ)²` and the flow reads `θ' = sin 4θ`.

* A moving solution on the whole line: `θ(t) = arctan (e^{4t}) / 2`, with latent model `sin 2θ`.
  Its Gram matrix is constant and its trace objective is nondecreasing.

* At `θ = π/4`, the representation `(√2/2, √2/2)` with latent model `1` is a constant solution on
  every set of times; the theorem gives `P = Φᵀ T Φ`, and the trace objective is `1`.
* At `θ = 0`, the representation `(1, 0)` with latent model `0` is a constant solution with trace
  objective `0`: its velocity is `0`, but `T Φ ≠ Φ P`, so the invertibility of `P` is needed in
  the characterization of the points where the velocity vanishes.
* For the non-symmetric matrix `T = [[1, 1], [0, 2]]`, the representation `(1, 0)` with latent
  model `1` is a constant solution, and the theorem gives `P = Φᵀ T Φ`.
-/

namespace CSLibExtTest.MachineLearning.SelfPredictiveLearning

open Cslib.MachineLearning.SelfPredictiveLearning Matrix

/-- The swap of two states. -/
def swap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- The feature `(cos (π/4), sin (π/4)) = (√2/2, √2/2)`. -/
noncomputable def diagonalFeature : Matrix (Fin 2) (Fin 1) ℝ := !![√2 / 2; √2 / 2]

/-- The feature `(cos 0, sin 0) = (1, 0)`. -/
def firstFeature : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

theorem swap_transpose : swapᵀ = swap := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem sqrt_two_mul_self : √2 / 2 * (√2 / 2) = (1 / 2 : ℝ) := by
  rw [div_mul_div_comm, Real.mul_self_sqrt zero_le_two]
  norm_num

theorem gram_diagonalFeature : diagonalFeatureᵀ * diagonalFeature = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [diagonalFeature, Matrix.mul_apply, Fin.sum_univ_two, sqrt_two_mul_self]
  norm_num

theorem isSelfPredictiveFlow_diagonalFeature (I : Set ℝ) :
    IsSelfPredictiveFlow (fun _ => (1 : ℝ)) swap I (fun _ => diagonalFeature) (fun _ => 1) := by
  intro t _
  have hv : velocity (fun _ => (1 : ℝ)) swap diagonalFeature 1 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [velocity, diagonalFeature, swap]
  refine ⟨?_, fun x k => ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [diagonalFeature, swap, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hv]
    exact hasDerivWithinAt_const _ _ _

example : (1 : Matrix (Fin 1) (Fin 1) ℝ) = diagonalFeatureᵀ * swap * diagonalFeature :=
  (hasDerivWithinAt_trace_sq_of_isSelfPredictiveFlow (isSelfPredictiveFlow_diagonalFeature
    Set.univ) convex_univ one_ne_zero (Set.mem_univ 0) gram_diagonalFeature).1 0 (Set.mem_univ 0)

example : trace ((diagonalFeatureᵀ * swap * diagonalFeature) ^ 2) = 1 := by
  simp [sq, Matrix.trace, diagonalFeature, swap, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← two_mul, sqrt_two_mul_self]
  norm_num

theorem isSelfPredictiveFlow_firstFeature (I : Set ℝ) :
    IsSelfPredictiveFlow (fun _ => (1 : ℝ)) swap I (fun _ => firstFeature) (fun _ => 0) := by
  intro t _
  refine ⟨?_, fun x k => ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [firstFeature, swap, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [show velocity (fun _ => (1 : ℝ)) swap firstFeature 0 = 0 by simp [velocity]]
    exact hasDerivWithinAt_const _ _ _

example : trace ((firstFeatureᵀ * swap * firstFeature) ^ 2) = 0 := by
  simp [sq, Matrix.trace, firstFeature, swap, Matrix.mul_apply, Fin.sum_univ_two]

example : velocity (fun _ => (1 : ℝ)) swap firstFeature 0 = 0 ∧
    swap * firstFeature ≠ firstFeature * (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine ⟨by simp [velocity], fun h => ?_⟩
  have := congrFun (congrFun h 1) 0
  simp [firstFeature, swap, Matrix.mul_apply, Fin.sum_univ_two] at this

/-- A non-symmetric matrix. -/
def upper : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 2]

theorem isSelfPredictiveFlow_upper (I : Set ℝ) :
    IsSelfPredictiveFlow (fun _ => (1 : ℝ)) upper I (fun _ => firstFeature) (fun _ => 1) := by
  intro t _
  have hv : velocity (fun _ => (1 : ℝ)) upper firstFeature 1 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [velocity, firstFeature, upper]
  refine ⟨?_, fun x k => ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [firstFeature, upper, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hv]
    exact hasDerivWithinAt_const _ _ _

theorem gram_firstFeature : firstFeatureᵀ * firstFeature = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [firstFeature, Matrix.mul_apply, Fin.sum_univ_two]

example : (1 : Matrix (Fin 1) (Fin 1) ℝ) = firstFeatureᵀ * upper * firstFeature :=
  (hasDerivWithinAt_trace_sq_of_isSelfPredictiveFlow (isSelfPredictiveFlow_upper Set.univ)
    convex_univ one_ne_zero (Set.mem_univ 0) gram_firstFeature).1 0 (Set.mem_univ 0)

/-! ### A moving solution -/

/-- The angle `arctan (e^{4t}) / 2`. -/
noncomputable def angle (t : ℝ) : ℝ := Real.arctan (Real.exp (4 * t)) / 2

/-- The feature `(cos θ, sin θ)` at the angle `θ(t)`. -/
noncomputable def rotating (t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  !![Real.cos (angle t); Real.sin (angle t)]

/-- The latent model `sin 2θ`. -/
noncomputable def rotatingModel (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := !![Real.sin (2 * angle t)]

/-- The angle solves `θ' = 2 sin 2θ cos 2θ = sin 4θ`. -/
theorem hasDerivAt_angle (t : ℝ) :
    HasDerivAt angle (2 * Real.sin (2 * angle t) * Real.cos (2 * angle t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (4 * s)) (Real.exp (4 * t) * 4) t := by
    simpa using ((hasDerivAt_id t).const_mul 4).exp
  refine (h1.arctan.div_const 2).congr_deriv ?_
  have h2 : 2 * angle t = Real.arctan (Real.exp (4 * t)) := by
    unfold angle
    ring
  have h3 : (0 : ℝ) < 1 + Real.exp (4 * t) ^ 2 := by positivity
  rw [h2, Real.sin_arctan, Real.cos_arctan, mul_assoc, div_mul_div_comm, Real.mul_self_sqrt h3.le]
  field_simp
  ring

theorem isSelfPredictiveFlow_rotating (I : Set ℝ) :
    IsSelfPredictiveFlow (fun _ => (1 : ℝ)) swap I rotating rotatingModel := by
  intro t _
  have hc := Real.cos_sq_add_sin_sq (angle t)
  refine ⟨?_, fun x k => ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [rotating, rotatingModel, swap, Matrix.mul_apply, Fin.sum_univ_two, Real.sin_two_mul]
    linear_combination (2 * Real.sin (angle t) * Real.cos (angle t)) * hc
  · have hv : ∀ x k, velocity (fun _ => (1 : ℝ)) swap (rotating t) (rotatingModel t) x k =
        -2 * ((rotating t x 0 * Real.sin (2 * angle t) -
          ∑ y, swap x y * rotating t y 0) * Real.sin (2 * angle t)) := by
      intro x k
      fin_cases k
      simp only [velocity, Matrix.diagonal_one, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply, Finset.univ_unique,
        Finset.sum_singleton]
      rfl
    rw [hv]
    fin_cases x <;> fin_cases k
    · refine ((hasDerivAt_angle t).cos.congr_deriv ?_).hasDerivWithinAt
      simp [rotating, swap, Real.sin_two_mul, Real.cos_two_mul]
      ring
    · refine ((hasDerivAt_angle t).sin.congr_deriv ?_).hasDerivWithinAt
      simp [rotating, swap, Real.sin_two_mul, Real.cos_two_mul]
      linear_combination (8 * Real.sin (angle t) * Real.cos (angle t) ^ 2) * hc

theorem gram_rotating (t : ℝ) : (rotating t)ᵀ * rotating t = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [rotating, Matrix.mul_apply, Fin.sum_univ_two, ← sq]

/-- Its trace objective is nondecreasing on the whole line. -/
example : Monotone fun s => trace (((rotating s)ᵀ * swap * rotating s) ^ 2) :=
  monotoneOn_univ.1 (((hasDerivWithinAt_trace_sq_of_isSelfPredictiveFlow
    (isSelfPredictiveFlow_rotating Set.univ) convex_univ one_ne_zero (Set.mem_univ 0)
    (gram_rotating 0)).2.2 swap_transpose).2.1 one_pos)

end CSLibExtTest.MachineLearning.SelfPredictiveLearning
