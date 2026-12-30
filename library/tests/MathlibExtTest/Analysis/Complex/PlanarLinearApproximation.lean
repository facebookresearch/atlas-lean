/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.PlanarLinearApproximation
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.NormNum

open Complex Set MathlibExt.PlanarApproximation
open scoped ComplexConjugate

-- The map z ↦ z + conj z collapses the imaginary axis and has maximum stretch two.
example : let S := (fun z : ℂ ↦ ‖z + conj z‖) '' {z | ‖z‖ = 1}
    IsGreatest S 2 ∧ IsLeast S 0 := by
  have h := extreme_stretches (1 : ℂ) 1
  norm_num at h ⊢; exact h

-- Multiplication by i is represented by the familiar quarter-turn matrix in the real basis 1,i.
-- Jiří Lebl, *Basic Analysis II*, v6.3, §11.1, Exercise 11.1.6(a), p. 143 concerns the matrix
-- action. Its exact operator distance to a conjugate multiplier is a separate calculation.
example (z c : ℂ) :
    ((Algebra.leftMulMatrix basisOneI) I).mulVec (basisOneI.repr z) = basisOneI.repr (I * z) ∧
    ‖I • ContinuousLinearMap.id ℝ ℂ - c • (conjCLE : ℂ →L[ℝ] ℂ)‖ = 1 + ‖c‖ := by
  refine ⟨Algebra.leftMulMatrix_mulVec_repr _ _ _, ?_⟩
  have h := distance_to_split (I • ContinuousLinearMap.id ℝ ℂ) 0 c
  have zm : (0 : ℂ) • ContinuousLinearMap.id ℝ ℂ = 0 := by ext w; simp
  simpa [zm, I_mul_I] using h

-- For conjugation, the zero complex multiplier attains distance one, and no other one does.
example (c : ℂ) : ‖(conjCLE : ℂ →L[ℝ] ℂ) - c • ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 ↔ c = 0 := by
  have h := (optimal_multipliers (conjCLE : ℂ →L[ℝ] ℂ) c).1
  simpa [conjCLE_apply, I_mul_I] using h

-- For the identity, the zero conjugate multiplier attains distance one, and it alone does.
example (c : ℂ) : ‖ContinuousLinearMap.id ℝ ℂ - c • (conjCLE : ℂ →L[ℝ] ℂ)‖ ≤ 1 ↔ c = 0 := by
  simpa [I_mul_I] using (optimal_multipliers (ContinuousLinearMap.id ℝ ℂ) c).2

-- For the mixed map z ↦ 2z + conj z the nearest complex multiplier is 2 with error one.
-- The conjugate multiplier 1 achieves error at most two for that same mixed map.
example : let L := (2 : ℂ) • ContinuousLinearMap.id ℝ ℂ + (conjCLE : ℂ →L[ℝ] ℂ)
    (∀ c : ℂ, ‖L - c • ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 → c = 2) ∧
      ‖L - (1 : ℂ) • (conjCLE : ℂ →L[ℝ] ℂ)‖ ≤ 2 := by
  let L := (2 : ℂ) • ContinuousLinearMap.id ℝ ℂ + (conjCLE : ℂ →L[ℝ] ℂ)
  have h1 : L 1 = 3 := by norm_num [L, conjCLE_apply]
  have hI : L I = I := by simp [L, two_mul]
  have A : (L 1 - I * L I) / 2 = 2 := by rw [h1, hI, I_mul_I]; norm_num
  have B : (L 1 + I * L I) / 2 = 1 := by rw [h1, hI, I_mul_I]; norm_num
  constructor
  · intro c h; have t := (optimal_multipliers L c).1
    rw [A, B, norm_one] at t; exact t.mp h
  · have t := (optimal_multipliers L 1).2
    rw [A, B, Complex.norm_ofNat] at t; exact t.mpr rfl

-- A mixed map with coefficients 3 and 2 stretches by 5 in one direction and by 1 in another.
example : let S := (fun z : ℂ ↦ ‖3 * z + 2 * conj z‖) '' {z | ‖z‖ = 1}
    IsGreatest S 5 ∧ IsLeast S 1 := by
  have h := extreme_stretches (3 : ℂ) 2
  norm_num at h ⊢; exact h
