/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Hyperbolic.LorentzMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases

/-!
# Tests for Lorentz transformations
-/

open MathlibExt.Hyperbolic Real
open scoped Matrix

-- A Lorentz map is additive, although only form preservation was assumed.
example {n : ℕ} {f : Minkowski n → Minkowski n} (hf : IsLorentzMap f) (x y : Minkowski n) :
    f (x + y) = f x + f y := by
  obtain ⟨L, rfl⟩ := hf.exists_linearMap
  exact L.map_add x y

-- Negation is a negative Lorentz map, and so is the reflection in the time axis.
example (n : ℕ) : IsNegativeLorentzMap (fun x : Minkowski n => -x) := by
  have h : IsLorentzMap (fun x : Minkowski n => -x) := fun x y => by
    change lorentzForm (-x) (-y) = _
    rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  refine (h.isPositive_or_isNegative).resolve_left fun hp => ?_
  have := (isPositiveLorentzMap_iff h).mp hp
  norm_num at this

example (n : ℕ) :
    IsNegativeLorentzMap (lorentzReflection (u := ((1, 0) : Minkowski n))
      (by simp [lorentzForm_apply])) := by
  have hu : lorentzForm ((1, 0) : Minkowski n) (1, 0) ≠ 0 := by simp [lorentzForm_apply]
  have h := isLorentzMap_lorentzReflection hu
  refine (h.isPositive_or_isNegative).resolve_left fun hp => ?_
  have := (isPositiveLorentzMap_iff h).mp hp
  rw [lorentzReflection, Module.reflection_apply_self] at this
  norm_num at this

-- Lorentz reflections belong to the Lorentz group.
example (n : ℕ) (u : Minkowski n) (hu : lorentzForm u u ≠ 0) :
    lorentzReflection hu ∈ lorentzGroup n :=
  lorentzReflection_mem_lorentzGroup hu

-- A Lorentz boost of the plane `ℝ × ℝ¹` is a Lorentz map of determinant one.
private noncomputable def boost (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cosh t, sinh t; sinh t, cosh t]

example (t : ℝ) : IsLorentzMap (matrixToLin (boost t)) := by
  rw [isLorentzMap_matrixToLin_iff]
  have h := cosh_sq_sub_sinh_sq t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boost, lorentzSignature, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

example (t : ℝ) : (boost t).det = 1 := by
  rw [boost, Matrix.det_fin_two_of]
  linarith [cosh_sq_sub_sinh_sq t]

-- The Lorentz products of the standard basis vectors: the time axis has square `-1`.
example (n : ℕ) :
    lorentzForm (standardBasis n 0) (standardBasis n 0) = -1 := by
  rw [lorentzForm_standardBasis]
  simp [lorentzSignature]

-- Elements of the positive Lorentz group preserve the future cone and the Lorentz form.
example {n : ℕ} (g : positiveLorentzGroup n) (x : Minkowski n) (hx : IsFutureTimelike x) :
    IsFutureTimelike ((g : Minkowski n ≃ₗ[ℝ] Minkowski n) x) ∧
      lorentzForm ((g : Minkowski n ≃ₗ[ℝ] Minkowski n) x) ((g : Minkowski n ≃ₗ[ℝ] Minkowski n) x) =
        lorentzForm x x :=
  ⟨g.2.2 x hx, g.2.1 x x⟩
