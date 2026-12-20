/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RealQuadraticNullity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix LinearMap Module

-- One real chain of length two for the roots ±i. Its quadratic operator sends
-- (v₀, v₁, v₂, v₃) to (-2v₃, 2v₂, 0, 0), hence has nullities 2 and 4 at powers 1 and 2.
private abbrev A : Matrix (Fin 4) (Fin 4) ℝ := !![0, -1, 1, 0; 1, 0, 0, 1; 0, 0, 0, -1; 0, 0, 1, 0]
private abbrev Q : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, -2; 0, 0, 2, 0; 0, 0, 0, 0; 0, 0, 0, 0]

private lemma quad : A ^ 2 + 1 = Q := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Q, sq, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma quad_sq : Q ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, sq, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma ker_coords (v : Fin 4 → ℝ) : v ∈ ker Q.mulVecLin ↔ v 2 = 0 ∧ v 3 = 0 := by
  change Q *ᵥ v = 0 ↔ _; constructor
  · intro h
    have h₀ := congrFun h 0; have h₁ := congrFun h 1
    norm_num [Q, mulVec, dotProduct, Fin.sum_univ_succ] at h₀ h₁
    exact ⟨h₁, h₀⟩
  · rintro ⟨h₂, h₃⟩; funext i
    fin_cases i <;> simp [Q, mulVec, dotProduct, Fin.sum_univ_succ, h₂, h₃]

private def firstPair : ker Q.mulVecLin ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![v.val 0, v.val 1]
  invFun w := ⟨![w 0, w 1, 0, 0], (ker_coords _).2 ⟨rfl, rfl⟩⟩
  left_inv v := by
    obtain ⟨h₂, h₃⟩ := (ker_coords v.val).1 v.property
    apply Subtype.ext; funext i; fin_cases i <;> simp [h₂, h₃]
  right_inv w := by funext i; fin_cases i <;> rfl
  map_add' v w := by funext i; fin_cases i <;> rfl
  map_smul' t v := by funext i; fin_cases i <;> rfl

example : let T := Matrix.toLinAlgEquiv' (A.map Complex.ofRealHom)
    let d (z : ℂ) (k : ℕ) := finrank ℂ (ker ((T - algebraMap ℂ (Module.End ℂ (Fin 4 → ℂ)) z) ^ k))
    d Complex.I 1 = 1 ∧ d (-Complex.I) 1 = 1 ∧ d Complex.I 2 = 2 ∧ d (-Complex.I) 2 = 2 := by
  intro T d
  have bridge (k : ℕ) : d (-Complex.I) k = d Complex.I k ∧
      finrank ℝ (ker (toLinAlgEquiv' (Q ^ k))) = 2 * d Complex.I k := by
    have h := A.real_quadratic_power_nullity 0 1 one_ne_zero k
    change d ((0 : ℂ) - 1 * Complex.I) k = d ((0 : ℂ) + 1 * Complex.I) k ∧
      finrank ℝ (ker (toLinAlgEquiv' (((A - (0 : ℝ) • 1) ^ 2 + (1 : ℝ) ^ 2 • 1) ^ k))) =
        2 * d ((0 : ℂ) + 1 * Complex.I) k at h
    rwa [one_mul, zero_sub, zero_add, zero_smul, sub_zero, one_pow, one_smul, quad] at h
  have h₁ := bridge 1; have h₂ := bridge 2
  rw [pow_one] at h₁; rw [quad_sq, map_zero, ker_zero, finrank_top] at h₂
  have hn₁ : finrank ℝ (ker Q.mulVecLin) = 2 := by simpa using firstPair.finrank_eq
  change d (-Complex.I) 1 = d Complex.I 1 ∧ finrank ℝ (ker Q.mulVecLin) = 2 * d Complex.I 1 at h₁
  have hn₂ : finrank ℝ (Fin 4 → ℝ) = 4 := by simp
  omega
