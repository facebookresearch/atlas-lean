/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.LinearCombination

/-!
# The Routh–Hurwitz test for real `3 × 3` matrices

The characteristic polynomial of a `3 × 3` matrix `M` is
`X³ - tr M · X² + m₂ X - det M`, where `m₂` is the sum of the principal `2 × 2` minors
(`Matrix.charpoly_fin_three`). Writing the characteristic polynomial of a real `3 × 3` matrix `A`
as `λ³ + Ψ₁ λ² + Ψ₂ λ + Ψ₃`, the matrix is Hurwitz (every complex eigenvalue has negative real
part) exactly when `Ψ₁ > 0`, `Ψ₃ > 0` and `Ψ₁ Ψ₂ > Ψ₃`
(`Matrix.isHurwitz_iff_charpoly_coeff_fin_three`), by the Routh–Hurwitz test for cubics,
`MetaMathlibExt.routhHurwitzCubic_iff`.

## Main results

* `Matrix.charpoly_fin_three`: the characteristic polynomial of a `3 × 3` matrix.
* `Matrix.charpoly_coeff_fin_three`: its coefficients.
* `Matrix.isHurwitz_iff_charpoly_coeff_fin_three`: the Routh–Hurwitz test for real `3 × 3`
  matrices.

## References

* K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and Engineers*,
  2nd ed., Princeton University Press, 2021; numbering of the authors' electronic edition v3.1.5
  (2020-07-24) (the version read): §2.2, p. 2-10, condition (2.18).
-/

@[expose] public section

open Polynomial

namespace Matrix

/-- **Characteristic polynomial of a `3 × 3` matrix.** For a `3 × 3` matrix `M` over a commutative
ring, `det (X - M) = X³ - tr M · X² + m₂ X - det M`, where
`m₂ = M₀₀ M₁₁ - M₀₁ M₁₀ + (M₀₀ M₂₂ - M₀₂ M₂₀) + (M₁₁ M₂₂ - M₁₂ M₂₁)` is the sum of the principal
`2 × 2` minors of `M`.

Source: derived here, by expanding the determinant of `X - M` along its first row. -/
theorem charpoly_fin_three {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.charpoly = X ^ 3 - C M.trace * X ^ 2 +
      C (M 0 0 * M 1 1 - M 0 1 * M 1 0 + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
        (M 1 1 * M 2 2 - M 1 2 * M 2 1)) * X - C M.det := by
  simp only [charpoly, charmatrix_apply, det_fin_three, trace_fin_three, Matrix.diagonal_apply,
    Fin.isValue]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, map_sub, map_add, map_mul]
  ring

/-- **Coefficients of the characteristic polynomial of a `3 × 3` matrix.** For a `3 × 3` matrix
`M` over a commutative ring, the coefficients of `λ²`, `λ` and `1` in the characteristic polynomial
of `M` are `-tr M`, the sum `M₀₀ M₁₁ - M₀₁ M₁₀ + (M₀₀ M₂₂ - M₀₂ M₂₀) + (M₁₁ M₂₂ - M₁₂ M₂₁)` of the
principal `2 × 2` minors, and `-det M`.

Source: derived here from `Matrix.charpoly_fin_three`. -/
theorem charpoly_coeff_fin_three {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.charpoly.coeff 2 = -M.trace ∧
      M.charpoly.coeff 1 = M 0 0 * M 1 1 - M 0 1 * M 1 0 + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
        (M 1 1 * M 2 2 - M 1 2 * M 2 1) ∧
      M.charpoly.coeff 0 = -M.det := by
  rw [charpoly_fin_three]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;>
    norm_num

/-- **Routh–Hurwitz test for a real `3 × 3` matrix.** Write the characteristic polynomial of a
real `3 × 3` matrix `A` as `λ³ + Ψ₁ λ² + Ψ₂ λ + Ψ₃`. Then `A` is Hurwitz (every complex eigenvalue
has negative real part) if and only if `Ψ₁ > 0`, `Ψ₃ > 0` and `Ψ₃ < Ψ₁ Ψ₂`.

Source: K. J. Åström and R. M. Murray, *Feedback Systems*, 2nd ed., Princeton University Press,
2021; numbering of the authors' electronic edition v3.1.5 (2020-07-24) (the version read): §2.2,
p. 2-10, condition (2.18), for the polynomial, which also lists `Ψ₂ > 0`, implied by the other
conditions; derived here for the matrix from `MetaMathlibExt.routhHurwitzCubic_iff` and
`Matrix.charpoly_fin_three`. -/
theorem isHurwitz_iff_charpoly_coeff_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.IsHurwitz ↔ 0 < A.charpoly.coeff 2 ∧ 0 < A.charpoly.coeff 0 ∧
      A.charpoly.coeff 0 < A.charpoly.coeff 2 * A.charpoly.coeff 1 := by
  obtain ⟨hc2, hc1, hc0⟩ := charpoly_coeff_fin_three A
  -- a complex number is an eigenvalue exactly when it is a root of the cubic
  have hspec : ∀ z : ℂ, z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔
      z ^ 3 + ((A.charpoly.coeff 2 : ℝ) : ℂ) * z ^ 2 + ((A.charpoly.coeff 1 : ℝ) : ℂ) * z +
        ((A.charpoly.coeff 0 : ℝ) : ℂ) = 0 := by
    intro z
    rw [hc2, hc1, hc0, mem_spectrum_iff_isRoot_charpoly, charpoly_map, IsRoot, eval_map,
      charpoly_fin_three]
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X,
      Complex.ofReal_neg, Complex.coe_algebraMap]
    constructor <;> intro h <;> linear_combination h
  rw [← MetaMathlibExt.routhHurwitzCubic_iff]
  exact ⟨fun h z hz => h z ((hspec z).2 hz), fun h z hz => h z ((hspec z).1 hz)⟩

end Matrix
