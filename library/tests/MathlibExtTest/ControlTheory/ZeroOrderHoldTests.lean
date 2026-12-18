/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import MathlibExt.ControlTheory.StateSpace.Discrete
import MathlibExt.ControlTheory.ZeroOrderHold

open ControlTheory MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator Real

-- At period 2, the input starts at 3 and changes to -1 at time 2.
private def input (k : ℕ) : Fin 1 → ℝ := fun _ => if k = 0 then 3 else -1

private def state (t : ℝ) : Fin 1 → ℝ := fun _ => 1 + 3 * t - 4 * max (t - 2) 0

private theorem state_continuous : Continuous state := by
  refine continuous_pi fun _ => ?_
  unfold state
  fun_prop

private theorem state_ode (k : ℕ) (t : ℝ) (ht : t ∈ Icc ((k : ℝ) * 2) ((k + 1) * 2)) :
    HasDerivWithinAt state (input k) (Icc (k * 2) ((k + 1) * 2)) t := by
  rw [hasDerivWithinAt_pi]
  intro i
  by_cases hk : k = 0
  · subst k
    have hd : HasDerivAt (fun s : ℝ => 1 + 3 * s) 3 t := by
      simpa using ((hasDerivAt_id t).const_mul 3).const_add 1
    apply (show HasDerivAt (fun s : ℝ => 1 + 3 * s) (input 0 i) t by simpa [input] using hd)
      |>.hasDerivWithinAt.congr_of_mem _ ht
    intro s hs
    have hs' : s ≤ 2 := by simpa using hs.2
    simp [state, max_eq_right (sub_nonpos.mpr hs')]
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have hd : HasDerivAt (fun s : ℝ => 9 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 9
    apply (show HasDerivAt (fun s : ℝ => 9 - s) (input k i) t by simpa [input, hk] using hd)
      |>.hasDerivWithinAt.congr_of_mem _ ht
    intro s hs
    have hs' : 2 ≤ s := by linarith [hs.1]
    simp only [state, max_eq_left (sub_nonneg.mpr hs')]
    ring

-- Independent samples with nonzero initial state and different slopes on the two sides of 2.
example : state 0 0 = 1 ∧ state 2 0 = 7 ∧ state 4 0 = 5 := by norm_num [state]

example :
    (∫ s in (0 : ℝ)..2, NormedSpace.exp (s • (0 : Matrix (Fin 1) (Fin 1) ℝ))) * 1 =
      !![2] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [intervalIntegral.integral_const, Matrix.one_apply]

-- Client: the sampled trajectory is the existing discrete state-space trajectory.
example :
    (fun k : ℕ => state (k * 2)) =
      (StateSpaceCoeffs.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) ((2 : ℝ) • 1)
        (0 : Matrix Unit (Fin 1) ℝ) 0).dtTraj input (state 0) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hode (k : ℕ) (t : ℝ) (ht : t ∈ Icc ((k : ℝ) * 2) ((k + 1) * 2)) :
      HasDerivWithinAt state (A *ᵥ state t + B *ᵥ input k) (Icc (k * 2) ((k + 1) * 2)) t := by
    simpa [A, B] using state_ode k t ht
  obtain ⟨hstep, -, -, hzero, -⟩ := zero_order_hold_sampling A B 2 (by norm_num) input state
    state_continuous.continuousOn hode
  apply StateSpaceCoeffs.dtTraj_unique
  · simp
  · intro k
    rw [StateSpaceCoeffs.ofMatrix_A_apply, StateSpaceCoeffs.ofMatrix_B_apply]
    rw [hzero rfl] at hstep
    simpa only [A, B, smul_zero, NormedSpace.exp_zero, Nat.cast_add, Nat.cast_one] using hstep k

-- A nonzero square-zero matrix: the exponential truncates after its linear term.
private def nilpotent : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

private theorem nilpotent_exp (t : ℝ) :
    NormedSpace.exp (t • nilpotent) = 1 + t • nilpotent := by
  have hsq : (t • nilpotent) ^ 2 = 0 := by
    have h : nilpotent * nilpotent = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [nilpotent, Matrix.mul_apply, Fin.sum_univ_two]
    rw [pow_two, smul_mul_smul_comm, h, smul_zero]
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro j hj
    have hj' : 2 ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hj'
    rw [pow_add, hsq, zero_mul, smul_zero]

-- Integrating the truncated polynomial with either time parameter gives 2 I + 2 A.
private theorem nilpotent_integral :
    (∫ s in (0 : ℝ)..2, NormedSpace.exp (s • nilpotent)) = (2 : ℝ) • 1 + (2 : ℝ) • nilpotent := by
  simp_rw [nilpotent_exp]
  have hc : Continuous (fun s : ℝ => s • nilpotent) := continuous_id.smul continuous_const
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (hc.intervalIntegrable 0 2),
    intervalIntegral.integral_const, intervalIntegral.integral_smul_const, integral_id]
  norm_num

private theorem nilpotent_integral_reversed :
    (∫ s in (0 : ℝ)..2, NormedSpace.exp ((2 - s) • nilpotent)) = (2 : ℝ) • 1 + (2 : ℝ) • nilpotent := by
  simp_rw [nilpotent_exp]
  have hc : Continuous (fun s : ℝ => (2 - s) • nilpotent) :=
    (continuous_const.sub continuous_id).smul continuous_const
  have h' : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 2 :=
    continuous_const.intervalIntegrable _ _
  have hs : IntervalIntegrable (fun s : ℝ => s) volume 0 2 := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (hc.intervalIntegrable 0 2),
    intervalIntegral.integral_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_sub h' hs, intervalIntegral.integral_const, integral_id]
  norm_num

-- Both sides of A H = F - I are the same concrete nonzero matrix.
example :
    nilpotent * (∫ s in (0 : ℝ)..2, NormedSpace.exp ((2 - s) • nilpotent)) = !![0, 2; 0, 0] ∧
      NormedSpace.exp ((2 : ℝ) • nilpotent) - 1 = !![0, 2; 0, 0] := by
  rw [nilpotent_integral_reversed, nilpotent_exp]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [nilpotent, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

-- For x(t) = (1 + 3t + t²/2, 3 + t) and constant input 1, the state at t = 2 is (9, 5).
-- The homogeneous contribution is (7, 3) and the held input contributes (2, 2).
example :
    NormedSpace.exp ((2 : ℝ) • nilpotent) *ᵥ ![1, 3] +
      ((∫ s in (0 : ℝ)..2, NormedSpace.exp (s • nilpotent)) * (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ))
        *ᵥ ![1] = ![9, 5] := by
  rw [nilpotent_exp, nilpotent_integral]
  ext i
  fin_cases i <;> norm_num [nilpotent, Matrix.mulVec, Matrix.mul_apply, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.one_apply]

-- A complex one-state example: A = i, delta = pi. The two scalar integrations give
-- Re H = 0 and Im H = 2; the inverse calculation uses i⁻¹ = -i and F = -1.
private def imaginary : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal fun _ => Complex.I

private theorem imaginary_exp (t : ℝ) : NormedSpace.exp (t • imaginary) =
    Matrix.diagonal (fun _ => Complex.exp ((t : ℂ) * Complex.I)) := by
  rw [imaginary, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simp [← Complex.exp_eq_exp_ℂ, Algebra.smul_def]
  · simp [Matrix.diagonal_apply_ne _ h]

private theorem imaginary_integral :
    (∫ t in (0 : ℝ)..π, NormedSpace.exp (t • imaginary)) = !![2 * Complex.I] := by
  ext i j
  have hi0 : i = 0 := Subsingleton.elim _ _
  have hj0 : j = 0 := Subsingleton.elim _ _
  subst i j
  let L := (Matrix.entryLinearMap ℝ ℂ (0 : Fin 1) (0 : Fin 1)).toContinuousLinearMap
  change L (∫ t in (0 : ℝ)..π, NormedSpace.exp (t • imaginary)) = (2 : ℂ) * Complex.I
  have he : Continuous (fun t : ℝ => NormedSpace.exp (t • imaginary)) :=
    (differentiable_exp_smul_const ℝ imaginary).continuous
  have hcomm : L (∫ t in (0 : ℝ)..π, NormedSpace.exp (t • imaginary)) =
      ∫ t in (0 : ℝ)..π, L (NormedSpace.exp (t • imaginary)) :=
    (L.intervalIntegral_comp_comm (he.intervalIntegrable 0 π)).symm
  rw [hcomm]
  simp_rw [imaginary_exp]
  change (∫ t in (0 : ℝ)..π, Complex.exp ((t : ℂ) * Complex.I)) = (2 : ℂ) * Complex.I
  have hi : IntervalIntegrable (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) volume 0 π :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).intervalIntegrable 0 π
  apply Complex.ext
  · rw [show Complex.re (∫ t in (0 : ℝ)..π, Complex.exp ((t : ℂ) * Complex.I)) =
        ∫ t in (0 : ℝ)..π, Complex.re (Complex.exp ((t : ℂ) * Complex.I)) from
      (intervalIntegral.intervalIntegral_re hi).symm]
    simp_rw [Complex.exp_ofReal_mul_I_re]
    simp
  · rw [show Complex.im (∫ t in (0 : ℝ)..π, Complex.exp ((t : ℂ) * Complex.I)) =
        ∫ t in (0 : ℝ)..π, Complex.im (Complex.exp ((t : ℂ) * Complex.I)) from
      (intervalIntegral.intervalIntegral_im hi).symm]
    simp_rw [Complex.exp_ofReal_mul_I_im]
    norm_num [integral_sin]

example :
    (∫ t in (0 : ℝ)..π, NormedSpace.exp (t • imaginary)) * 1 = !![2 * Complex.I] ∧
      imaginary⁻¹ * (NormedSpace.exp (π • imaginary) - 1) * 1 = !![2 * Complex.I] := by
  have hinv : imaginary⁻¹ = !![-Complex.I] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i
    fin_cases j
    simp [imaginary, Matrix.mul_apply, Complex.I_mul_I]
  rw [imaginary_integral, imaginary_exp, Complex.exp_pi_mul_I, hinv]
  constructor
  · simp
  · ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    ring
