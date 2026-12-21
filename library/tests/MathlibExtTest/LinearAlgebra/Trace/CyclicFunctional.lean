/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Trace.CyclicFunctional
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

open Module LinearMap Matrix

noncomputable section

private abbrev E := Fin 2 → ℂ

-- Twice the top-left entry is normalized in dimension two but is not cyclic.
private def corner : End ℂ E →ₗ[ℂ] ℂ where
  toFun f := 2 * f (Pi.single 0 1) 0
  map_add' f g := by simp [mul_add]
  map_smul' c f := by simp [mul_left_comm]

example : corner 1 = (finrank ℂ E : ℂ) ∧ ¬ ∀ S T : End ℂ E, corner (S * T) = corner (T * S) := by
  have hdim : finrank ℂ E = 2 := by simp [E]
  have hnorm : corner 1 = (finrank ℂ E : ℂ) := by simp [corner, hdim]
  refine ⟨hnorm, fun h => ?_⟩
  have he := (cyclic_and_apply_one_iff_eq_trace corner).mp ⟨h, hnorm⟩
  let P : Matrix (Fin 2) (Fin 2) ℂ := single 1 1 1
  have hx := DFunLike.congr_fun he P.toLin'
  change 2 * (P *ᵥ Pi.single 0 1) 0 = trace ℂ E P.toLin' at hx
  rw [Matrix.trace_toLin'_eq, Matrix.mulVec_single_one] at hx
  norm_num [P, Matrix.single, Matrix.trace, Fin.sum_univ_two] at hx

-- The zero functional is cyclic in real dimension two, but it fails the identity normalization.
example : (∀ S T : End ℝ (Fin 2 → ℝ),
    (0 : End ℝ (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (S * T) = (0 : End ℝ (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (T * S)) ∧
    (0 : End ℝ (Fin 2 → ℝ) →ₗ[ℝ] ℝ) ≠ trace ℝ (Fin 2 → ℝ) := by
  refine ⟨fun _ _ => rfl, fun he => ?_⟩
  have hnorm := ((cyclic_and_apply_one_iff_eq_trace _).mpr he).2
  norm_num at hnorm

-- Determine the value on a non-diagonal real operator using only the two defining properties.
example (τ : End ℝ (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (h : ∀ A B, τ (A * B) = τ (B * A)) (hI : τ 1 = 2) :
    τ (toLin' (!![3, 7; -1, 2] : Matrix (Fin 2) (Fin 2) ℝ)) = 5 := by
  rw [(cyclic_and_apply_one_iff_eq_trace τ).mp ⟨h, by simpa using hI⟩, Matrix.trace_toLin'_eq]
  norm_num [Matrix.trace, Fin.sum_univ_two]

example (τ : End ℂ (Fin 0 → ℂ) →ₗ[ℂ] ℂ) : τ = trace ℂ (Fin 0 → ℂ) := by
  apply (cyclic_and_apply_one_iff_eq_trace τ).mp
  refine ⟨fun _ _ => congrArg τ (Subsingleton.elim _ _), ?_⟩
  rw [Subsingleton.elim (1 : End ℂ (Fin 0 → ℂ)) 0, map_zero]; simp
