/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt

/-!
# Real diagonalization under positive diagonal weights

Positive row weights that make a real matrix symmetric give a real basis of eigenvectors.

## i. Overview

Write `D` for the diagonal matrix of the positive square roots of the weights and
`E` for its inverse. If `D * D * A` is symmetric, multiplying on both sides by `E`
gives the symmetric matrix `D * A * E`. Its orthogonal diagonalization yields
mutually inverse changes of coordinates for `A`. The diagonal entries give the
linear factors of the characteristic polynomial, with multiplicities.

## ii. Key results

- `weighted_spectral` gives both the real factorization and the change of coordinates
  for a matrix of any finite size, including size zero.

## iii. Table of contents

- A. Scaling by the square roots of the weights
- B. Real eigenvalues and modal coordinates

## iv. References

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `Matrix.isHermitian_mul_mul_conjTranspose` and
  `Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary` for the Hermitian
  congruence and spectral theorem, and `Matrix.charpoly_mul_comm` and
  `Matrix.charpoly_diagonal` for the polynomial identities.
-/

namespace PhyslibExt.EarthScience.SecularStability

open Matrix Polynomial

/-! ## A. Scaling by the square roots of the weights -/

private lemma symmetric_scaling {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (hw : ∀ j, 0 < w j) (hA : (Matrix.diagonal w * A).IsSymm) :
    ∃ D E : Matrix (Fin N) (Fin N) ℝ, D * E = 1 ∧ E * D = 1 ∧ (D * A * E).IsHermitian := by
  let D := Matrix.diagonal fun j => Real.sqrt (w j)
  let E := Matrix.diagonal fun j => (Real.sqrt (w j))⁻¹
  have hDD : D * D = Matrix.diagonal w := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun j => Real.mul_self_sqrt (hw j).le)
  have hED : E * D = 1 := by
    unfold D E
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun j => inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw j)).ne')
  have hDE : D * E = 1 := by
    have hc : Commute D E := Matrix.commute_diagonal _ _
    exact hc.eq.trans hED
  have hE : E.IsHermitian := isHermitian_iff_isSymm.mpr (isSymm_diagonal _)
  have hs := isHermitian_mul_mul_conjTranspose E (isHermitian_iff_isSymm.mpr hA)
  rw [hE.eq, ← hDD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hED, one_mul] at hs
  exact ⟨D, E, hDE, hED, hs⟩

/-! ## B. Real eigenvalues and modal coordinates -/

/-- If `A` is a real square matrix and `diagonal w * A` is symmetric with every `w j > 0`,
then the characteristic polynomial of `A` splits into real linear factors indexed by
`Fin N`. The same real eigenvalues `g` give inverse matrices `P, Q` satisfying
`P * Q = 1`, `Q * P = 1` and `Q * A = diagonal g * Q`. Repeated eigenvalues and `N = 0`
are allowed.

Derived here by diagonal scaling and Mathlib's Hermitian spectral theorem
`Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary`. -/
public lemma weighted_spectral {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (hw : ∀ j, 0 < w j) (hA : (Matrix.diagonal w * A).IsSymm) :
    ∃ g : Fin N → ℝ, A.charpoly = ∏ i, (X - C (g i)) ∧
      ∃ P Q : Matrix (Fin N) (Fin N) ℝ,
        P * Q = 1 ∧ Q * P = 1 ∧ Q * A = Matrix.diagonal g * Q := by
  obtain ⟨D, E, hDE, hED, hs⟩ := symmetric_scaling A w hw hA
  let U : Matrix (Fin N) (Fin N) ℝ := hs.eigenvectorUnitary
  let V := star U
  have hUV : U * V = 1 := Unitary.coe_mul_star_self hs.eigenvectorUnitary
  have hVU : V * U = 1 := Unitary.coe_star_mul_self hs.eigenvectorUnitary
  let P := E * U
  let Q := V * D
  have hPQ : P * Q = 1 := by
    unfold P Q
    rw [← Matrix.mul_assoc, Matrix.mul_assoc E U V, hUV, mul_one, hED]
  have hQP : Q * P = 1 := by
    unfold P Q
    rw [← Matrix.mul_assoc, Matrix.mul_assoc V D E, hDE, mul_one, hVU]
  have hdiag : Q * A * P = Matrix.diagonal hs.eigenvalues := by
    have h := hs.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at h
    calc
      Q * A * P = V * (D * A * E) * U := by simp only [P, Q, Matrix.mul_assoc]
      _ = _ := h
  refine ⟨hs.eigenvalues, ?_, P, Q, hPQ, hQP, ?_⟩
  · calc
      A.charpoly = (P * (Q * A)).charpoly := by rw [← Matrix.mul_assoc, hPQ, one_mul]
      _ = (Q * A * P).charpoly := Matrix.charpoly_mul_comm _ _
      _ = _ := by rw [hdiag, Matrix.charpoly_diagonal]
  · rw [← hdiag, Matrix.mul_assoc (Q * A) P Q, hPQ, mul_one]

end PhyslibExt.EarthScience.SecularStability
