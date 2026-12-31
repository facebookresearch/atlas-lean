/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import MathlibExt.Analysis.Calculus.HypersphericalCoordinates

/-! # Tests for hyperspherical coordinates volume factor -/

open MathlibExt.Analysis.Calculus.HypersphericalCoordinates

-- 2D polar coordinates (m = 0): coordinate formulas x₀ = r cos θ, x₁ = r sin θ.
example (r θ : ℝ) :
    let p : Fin 2 → ℝ := ![r, θ]
    EuclideanSpace.equiv (Fin 2) ℝ (hypersphericalMap 0 p) 0 = r * Real.cos θ ∧
    EuclideanSpace.equiv (Fin 2) ℝ (hypersphericalMap 0 p) 1 = r * Real.sin θ := by
  intro p
  have hf0 : Finset.univ.filter (fun j : Fin 2 => 0 < j.val ∧ j.val ≤ 0) = ∅ := by
    ext j; fin_cases j <;> simp
  have hf1 : Finset.univ.filter (fun j : Fin 2 => 0 < j.val ∧ j.val ≤ 1) = {1} := by
    ext j; fin_cases j <;> simp
  constructor
  · change p 0 * (∏ j ∈ Finset.univ.filter (fun j : Fin 2 => 0 < j.val ∧ j.val ≤ 0),
        Real.sin (p j)) * Real.cos (p 1) = r * Real.cos θ
    rw [hf0, Finset.prod_empty, mul_one]; rfl
  · change p 0 * (∏ j ∈ Finset.univ.filter (fun j : Fin 2 => 0 < j.val ∧ j.val ≤ 1),
        Real.sin (p j)) * 1 = r * Real.sin θ
    rw [hf1, Finset.prod_singleton, mul_one]; rfl

-- 2D polar coordinates (m = 0): |det DΦ(2, π/3)| = 2.
example :
    let p : Fin 2 → ℝ := ![2, Real.pi / 3]
    |LinearMap.det (Matrix.toLin' (MetaMathlibExt.jacobianMatrix
      (fun q => EuclideanSpace.equiv (Fin 2) ℝ (hypersphericalMap 0 q)) p))| = 2 := by
  have h := abs_det_jacobianMatrix_hypersphericalMap 0 ![2, Real.pi / 3]
    (by norm_num)
    (fun j h1 h2 => by omega)
    (by
      change 0 < (![2, Real.pi / 3] : Fin 2 → ℝ) 1 ∧
        (![2, Real.pi / 3] : Fin 2 → ℝ) 1 < 2 * Real.pi
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ⟨by positivity, by linarith [Real.pi_pos]⟩)
  have hfilt : Finset.univ.filter (fun j : Fin 2 => 0 < j.val ∧ j.val < 1) = ∅ := by
    ext j; fin_cases j <;> simp
  rw [hfilt] at h
  exact h.trans (by norm_num)

-- 3D spherical coordinates (m = 1): |det DΦ(2, π/2, π/4)| = 2^2 * sin(π/2) = 4.
example :
    let p : Fin 3 → ℝ := ![2, Real.pi / 2, Real.pi / 4]
    |LinearMap.det (Matrix.toLin' (MetaMathlibExt.jacobianMatrix
      (fun q => EuclideanSpace.equiv (Fin 3) ℝ (hypersphericalMap 1 q)) p))| = 4 := by
  have h := abs_det_jacobianMatrix_hypersphericalMap 1 ![2, Real.pi / 2, Real.pi / 4]
    (by norm_num)
    (fun j h1 h2 => by
      fin_cases j <;> dsimp only at h1 h2 ⊢
      · omega
      · exact ⟨by simp; positivity, by simp; linarith [Real.pi_pos]⟩
      · omega)
    (by
      change 0 < (![2, Real.pi / 2, Real.pi / 4] : Fin 3 → ℝ) 2 ∧
        (![2, Real.pi / 2, Real.pi / 4] : Fin 3 → ℝ) 2 < 2 * Real.pi
      simp only [Matrix.cons_val]
      exact ⟨by positivity, by linarith [Real.pi_pos]⟩)
  have hfilt : Finset.univ.filter (fun j : Fin 3 => 0 < j.val ∧ j.val < 2) = {1} := by
    ext j; fin_cases j <;> simp
  rw [hfilt, Finset.prod_singleton] at h
  exact h.trans (by
    simp only [Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_pi_div_two]
    norm_num)

-- 3D spherical coordinates (m = 1): |det DΦ(3, π/6, π)| = 3^2 * sin(π/6) = 9/2.
example :
    let p : Fin 3 → ℝ := ![3, Real.pi / 6, Real.pi]
    |LinearMap.det (Matrix.toLin' (MetaMathlibExt.jacobianMatrix
      (fun q => EuclideanSpace.equiv (Fin 3) ℝ (hypersphericalMap 1 q)) p))| = 9 / 2 := by
  have h := abs_det_jacobianMatrix_hypersphericalMap 1 ![3, Real.pi / 6, Real.pi]
    (by norm_num)
    (fun j h1 h2 => by
      fin_cases j <;> dsimp only at h1 h2 ⊢
      · omega
      · exact ⟨by simp; positivity, by simp; linarith [Real.pi_pos]⟩
      · omega)
    (by
      change 0 < (![3, Real.pi / 6, Real.pi] : Fin 3 → ℝ) 2 ∧
        (![3, Real.pi / 6, Real.pi] : Fin 3 → ℝ) 2 < 2 * Real.pi
      simp only [Matrix.cons_val]
      exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩)
  have hfilt : Finset.univ.filter (fun j : Fin 3 => 0 < j.val ∧ j.val < 2) = {1} := by
    ext j; fin_cases j <;> simp
  rw [hfilt, Finset.prod_singleton] at h
  exact h.trans (by
    simp only [Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_pi_div_six]
    norm_num)

-- 4D hyperspherical coordinates (m = 2): |det DΦ(2, π/6, π/2, π)| = 2^3 * (1/2)^2 * 1 = 2.
example :
    let p : Fin 4 → ℝ := ![2, Real.pi / 6, Real.pi / 2, Real.pi]
    |LinearMap.det (Matrix.toLin' (MetaMathlibExt.jacobianMatrix
      (fun q => EuclideanSpace.equiv (Fin 4) ℝ (hypersphericalMap 2 q)) p))| = 2 := by
  have h := abs_det_jacobianMatrix_hypersphericalMap 2
    ![2, Real.pi / 6, Real.pi / 2, Real.pi]
    (by norm_num)
    (fun j h1 h2 => by
      fin_cases j <;> dsimp only at h1 h2 ⊢
      · omega
      · exact ⟨by simp; positivity, by simp; linarith [Real.pi_pos]⟩
      · exact ⟨by simp; positivity, by simp; linarith [Real.pi_pos]⟩
      · omega)
    (by
      change 0 < (![2, Real.pi / 6, Real.pi / 2, Real.pi] : Fin 4 → ℝ) 3 ∧
        (![2, Real.pi / 6, Real.pi / 2, Real.pi] : Fin 4 → ℝ) 3 < 2 * Real.pi
      simp only [Matrix.cons_val]
      exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩)
  have hfilt : Finset.univ.filter (fun j : Fin 4 => 0 < j.val ∧ j.val < 3) = {1, 2} := by
    ext j; fin_cases j <;> simp
  rw [hfilt, Finset.prod_pair (by decide)] at h
  exact h.trans (by
    simp only [Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.sin_pi_div_six, Real.sin_pi_div_two]
    norm_num)
