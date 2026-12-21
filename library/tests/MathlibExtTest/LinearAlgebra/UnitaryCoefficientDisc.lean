/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.UnitaryCoefficientDisc
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

open Module Set
open scoped InnerProductSpace

private abbrev Plane (K : Type*) [RCLike K] := EuclideanSpace K (Fin 2)

-- On a real plane the scalar ball is exactly [-1,1], for every choice of the unit vector.
example {v : Plane ℝ} (hv : ‖v‖ = 1) :
    range (fun U : Plane ℝ ≃ₗᵢ[ℝ] Plane ℝ => ⟪U v, v⟫_ℝ) = Icc (-1) 1 := by
  ext b
  exact (LinearIsometryEquiv.exists_inner_apply_self_eq_iff
    (by rw [finrank_euclideanSpace_fin]) hv b).trans abs_le

-- A genuinely nonreal point in the interior, and not just a rotation of modulus one.
example {v : Plane ℂ} (hv : ‖v‖ = 1) :
    ∃ U : Plane ℂ ≃ₗᵢ[ℂ] Plane ℂ, ⟪U v, v⟫_ℂ = Complex.I / 2 := by
  apply (LinearIsometryEquiv.exists_inner_apply_self_eq_iff
    (by rw [finrank_euclideanSpace_fin]) hv _).mpr
  rw [norm_div, Complex.norm_I]; norm_num

-- Dimension one cannot realize the center even over the complex field: all coefficients at
-- the unit vector 1 have modulus one.
example : ¬ ∃ U : ℂ ≃ₗᵢ[ℂ] ℂ, ⟪U 1, (1 : ℂ)⟫_ℂ = 0 := by
  rintro ⟨U, h⟩
  simp [RCLike.inner_apply] at h
