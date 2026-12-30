/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Domains.Biology.StatisticalGenetics.HendersonInverseInvEqSum

/-!
# Henderson's relationship-matrix factorization

Henderson's factorization of the tabular relationship matrix and strict positivity of its
diagonal, for the pedigree, tabular relationship matrix, Mendelian sampling variances and
parent-average matrix of `Domains.Biology.StatisticalGenetics.HendersonInverseInvEqSum`.

Sources: C. R. Henderson, "A simple method for computing the inverse of a numerator relationship
matrix used in prediction of breeding values", Biometrics 32 (1976) 69–83; the `L D Lᵀ` form as
presented in course notes on Henderson's rules (secondary source; the primary was not read
locally).
-/


@[expose] public section

namespace Domains.Biology.StatisticalGenetics.HendersonInverseEqLdl

open Matrix
open WantedExt.Biology.StatisticalGenetics.HendersonInverseWanted
open Pedigree renaming mendelianVar_pos → variance_pos, det_L → residual_det,
  LALt_eq_diagonal → residual_eq_diagonal

variable {n : ℕ} (ped : Pedigree n)

/-- **Henderson's `T D Tᵀ` factorization** (Henderson 1976): if `A` is the numerator
relationship matrix of a pedigree with parents before offspring, then every Mendelian sampling
variance `D_i` is positive and `A = (I - P)⁻¹ D ((I - P)⁻¹)ᵀ`.

Source: Henderson (1976). -/
public theorem eq_ldl_of_isTabular (A : Matrix (Fin n) (Fin n) ℝ) (hA : ped.IsTabular A) :
    (∀ i, 0 < ped.mendelianVar A i) ∧
      A = (1 - ped.parentMatrix)⁻¹ * diagonal (ped.mendelianVar A) *
        ((1 - ped.parentMatrix)⁻¹)ᵀ := by
  refine ⟨variance_pos ped A hA, ?_⟩
  let B := 1 - ped.parentMatrix
  have hB : IsUnit B.det := by
    change IsUnit (1 - ped.parentMatrix).det
    rw [residual_det ped]
    exact isUnit_one
  calc
    A = B⁻¹ * (B * A * Bᵀ) * (B⁻¹)ᵀ := by
      simp only [← Matrix.mul_assoc, nonsing_inv_mul B hB, Matrix.one_mul]
      rw [Matrix.mul_assoc, ← transpose_mul, nonsing_inv_mul B hB,
        transpose_one, Matrix.mul_one]
    _ = B⁻¹ * diagonal (ped.mendelianVar A) * (B⁻¹)ᵀ := by
      rw [residual_eq_diagonal ped A hA]

end Domains.Biology.StatisticalGenetics.HendersonInverseEqLdl
