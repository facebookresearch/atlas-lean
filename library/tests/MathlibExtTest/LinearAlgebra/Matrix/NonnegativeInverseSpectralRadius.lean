/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.LinearAlgebra.Matrix.NonnegativeInverseSpectralRadius

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.NonnegativeInverseSpectralRadius

/-- For the empty matrix both sides hold: `1 - B` lives in the zero ring, so it is a unit, and
there are no entries to check. -/
example : spectralRadius ℂ ((0 : Matrix (Fin 0) (Fin 0) ℝ).map (algebraMap ℝ ℂ)) < 1 :=
  (spectralRadius_lt_one_iff_inv_one_sub_nonneg fun i => i.elim0).mpr
    ⟨isUnit_of_subsingleton _, fun i => i.elim0⟩

/-- A scalar matrix `c • 1` with `0 ≤ c < 1` has the nonnegative inverse `(1 - c)⁻¹ • 1` of
`1 - c • 1`, so its spectral radius is below one. -/
example {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    spectralRadius ℂ ((c • 1 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) < 1 := by
  have hB : ∀ i j, 0 ≤ (c • 1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun i j => by
    rw [Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp [hc0]
  have hsub : (1 - c • 1 : Matrix (Fin 2) (Fin 2) ℝ) = (1 - c) • 1 := by
    rw [sub_smul, one_smul]
  have hne : (1 - c) ≠ 0 := by linarith
  have hleft : ((1 - c)⁻¹ • 1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 - c • 1) = 1 := by
    rw [hsub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hne,
      one_smul]
  have hinv : (1 - c • 1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = (1 - c)⁻¹ • 1 :=
    Matrix.inv_eq_left_inv hleft
  refine (spectralRadius_lt_one_iff_inv_one_sub_nonneg hB).mpr
    ⟨(Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse hleft), fun i j => ?_⟩
  rw [hinv, Matrix.smul_apply, Matrix.one_apply]
  have : 0 ≤ (1 - c)⁻¹ := inv_nonneg.mpr (by linarith)
  split_ifs <;> simp [this]

/-- The identity matrix has spectral radius at least one, as `1 - 1 = 0` is not invertible. -/
example : ¬ spectralRadius ℂ ((1 : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ)) < 1 := by
  intro h
  have hB : ∀ i j, 0 ≤ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := fun i j => by
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  have hu := ((spectralRadius_lt_one_iff_inv_one_sub_nonneg hB).mp h).1
  rw [sub_self] at hu
  exact not_isUnit_zero hu

/-- Invertibility of `1 - B` alone does not suffice: for `B = 2 • 1`, `1 - B = -1` is invertible,
but its inverse `-1` has a negative entry, so the spectral radius is not below one. -/
example : ¬ spectralRadius ℂ ((2 • 1 : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ)) < 1 := by
  intro h
  have hB : ∀ i j, 0 ≤ (2 • 1 : Matrix (Fin 1) (Fin 1) ℝ) i j := fun i j => by
    rw [Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> norm_num
  have hsub : (1 - 2 • 1 : Matrix (Fin 1) (Fin 1) ℝ) = -1 := by
    rw [two_smul]
    abel
  have hinv : (1 - 2 • 1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = -1 :=
    Matrix.inv_eq_left_inv (by rw [hsub, neg_mul_neg, Matrix.one_mul])
  have h0 := ((spectralRadius_lt_one_iff_inv_one_sub_nonneg hB).mp h).2 0 0
  rw [hinv] at h0
  norm_num at h0

end MathlibExtTest.LinearAlgebra.Matrix.NonnegativeInverseSpectralRadius
