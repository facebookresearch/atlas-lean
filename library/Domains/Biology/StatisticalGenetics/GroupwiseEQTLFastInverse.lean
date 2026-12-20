/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Fast covariance inversion for the group-wise eQTL latent model

The positive residual scale ensures positive definiteness of the gene-space and group-space
matrices, without rank assumptions on the group or confounder matrices. The first inverse is
verified by multiplication, and Mathlib's Woodbury identity gives the second inversion.

## Main results

* `Domains.Biology.StatisticalGenetics.GroupwiseEQTLFastInverse.covariance_inv_eq`:
  the covariance inverse expressed through group-space and confounder-space inverses.

Source: W. Cheng, Y. Shi, X. Zhang and W. Wang, "Fast and robust group-wise eQTL mapping using
sparse graphical models", BMC Bioinformatics 16 (2015), 2, Theorem 1 and Eqs. (12)–(13),
https://doi.org/10.1186/s12859-014-0421-z.
-/

@[expose] public section

namespace WantedExt.Biology.GroupwiseEQTLFastInverseWanted

open scoped Matrix

/-- The covariance of the group-wise eQTL latent model admits two successive Woodbury
inversions. Here `B` maps hidden groups to genes and `W` maps confounders to genes.

The positive residual noise scale `σ₂` is explicit to ensure that the covariance and the
matrices inverted below are nonsingular; no rank assumption on `B` or `W` is needed.
The expression inverts only an `m × m` matrix and an `h × h` matrix, replacing the direct
`n × n` covariance inversion when the numbers of groups and confounders are small.

Source: W. Cheng, Y. Shi, X. Zhang and W. Wang, "Fast and robust group-wise eQTL mapping using
sparse graphical models", BMC Bioinformatics 16 (2015), 2, Theorem 1 and Eqs. (12)–(13),
https://doi.org/10.1186/s12859-014-0421-z. -/
public theorem covariance_inv_eq (n m h : ℕ)
    (B : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin h) ℝ)
    (σ₁ σ₂ : ℝ) (hσ₂ : 0 < σ₂) :
    let covariance : Matrix (Fin n) (Fin n) ℝ :=
      σ₂ ^ 2 • 1 + σ₁ ^ 2 • (B * Bᵀ) + W * Wᵀ
    let T : Matrix (Fin n) (Fin n) ℝ :=
      (σ₂ ^ 2)⁻¹ •
        (1 - σ₁ ^ 2 •
          (B * (σ₂ ^ 2 • 1 + σ₁ ^ 2 • (Bᵀ * B))⁻¹ * Bᵀ))
    let S : Matrix (Fin h) (Fin h) ℝ := 1 + Wᵀ * T * W
    covariance⁻¹ = T - T * W * S⁻¹ * Wᵀ * T
    := by
  dsimp only
  let A : Matrix (Fin n) (Fin n) ℝ := σ₂ ^ 2 • 1 + σ₁ ^ 2 • (B * Bᵀ)
  let Q : Matrix (Fin m) (Fin m) ℝ := σ₂ ^ 2 • 1 + σ₁ ^ 2 • (Bᵀ * B)
  have hscale : 0 < σ₂ ^ 2 := pow_pos hσ₂ 2
  have hA : A.PosDef := (Matrix.PosDef.one.smul hscale).add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_self_mul_conjTranspose B).smul (sq_nonneg σ₁))
  have hQ : Q.PosDef := (Matrix.PosDef.one.smul hscale).add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self B).smul (sq_nonneg σ₁))
  have hAB : A * B = B * Q := by
    simp only [A, Q, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hQinv : Q * Q⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)
  have hprod : A * (B * Q⁻¹ * Bᵀ) = B * Bᵀ := by
    calc
      A * (B * Q⁻¹ * Bᵀ) = (A * B) * Q⁻¹ * Bᵀ := by simp only [Matrix.mul_assoc]
      _ = B * Bᵀ := by rw [hAB]; simp only [Matrix.mul_assoc, hQinv, Matrix.one_mul]
  have hT : A⁻¹ = (σ₂ ^ 2)⁻¹ • (1 - σ₁ ^ 2 • (B * Q⁻¹ * Bᵀ)) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hprod]
    simp only [A, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hscale.ne', one_smul]
  have hS : (1 + Wᵀ * A⁻¹ * W).PosDef := Matrix.PosDef.one.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.inv.posSemidef.conjTranspose_mul_mul_same W)
  change (A + W * Wᵀ)⁻¹ = _
  rw [← hT]
  simpa only [Matrix.mul_one, inv_one] using
    Matrix.add_mul_mul_inv_eq_sub A W 1 Wᵀ hA.isUnit isUnit_one
      (by simpa only [inv_one] using hS.isUnit)

end WantedExt.Biology.GroupwiseEQTLFastInverseWanted

namespace Domains.Biology.StatisticalGenetics.GroupwiseEQTLFastInverse

export WantedExt.Biology.GroupwiseEQTLFastInverseWanted (covariance_inv_eq)

end Domains.Biology.StatisticalGenetics.GroupwiseEQTLFastInverse
