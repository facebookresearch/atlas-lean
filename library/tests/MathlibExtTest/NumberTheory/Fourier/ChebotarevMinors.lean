/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.RootsOfUnity.Complex
import MathlibExt.NumberTheory.Fourier.ChebotarevMinors

/-! Concrete clients and boundary cases for Chebotarev's theorem. -/

open scoped BigOperators

namespace ChebotarevMinorsTest

private noncomputable def rootThree : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

private theorem rootThree_primitive : IsPrimitiveRoot rootThree 3 :=
  Complex.isPrimitiveRoot_exp 3 (by decide)

private def rowsThree : Fin 2 → Fin 3 := ![0, 1]
private def colsThree : Fin 2 → Fin 3 := ![0, 2]

-- A proper, nonprincipal 2 × 2 minor of the order-three Fourier matrix.
private theorem nonprincipalMinor_det_ne_zero :
    (Matrix.of fun i j => rootThree ^ ((rowsThree i : ℕ) * (colsThree j : ℕ))).det ≠ 0 :=
  rootThree_primitive.det_fourier_submatrix_ne_zero (by decide)
    rowsThree colsThree (by decide) (by decide)

private theorem nonprincipalMinor_has_trivial_kernel (a : Fin 2 → ℂ)
    (ha : ∀ i, ∑ j : Fin 2, a j * rootThree ^ ((rowsThree i : ℕ) * (colsThree j : ℕ)) = 0) :
    a = 0 :=
  rootThree_primitive.eq_zero_of_fourier_submatrix_sum_eq_zero (by decide)
    rowsThree colsThree (by decide) (by decide) a ha

-- Boundary: the empty minor is allowed.
private theorem emptyMinor_det_ne_zero :
    (Matrix.of fun i j : Fin 0 =>
      rootThree ^ ((Fin.elim0 i : ℕ) * (Fin.elim0 j : ℕ))).det ≠ 0 :=
  rootThree_primitive.det_fourier_submatrix_ne_zero (by decide)
    (Fin.elim0 : Fin 0 → Fin 3) Fin.elim0
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

private def indicesFour : Fin 2 → Fin 4 := ![0, 2]

-- Negative control: at composite order four, distinct row and column indices can
-- still give a singular minor. Every entry of this minor is one.
private theorem compositeMinor_det_eq_zero :
    IsPrimitiveRoot Complex.I 4 ∧ ¬ Nat.Prime 4 ∧ Function.Injective indicesFour ∧
      (Matrix.of fun i j => Complex.I ^ ((indicesFour i : ℕ) * (indicesFour j : ℕ))).det = 0 := by
  refine ⟨Complex.isPrimitiveRoot_I, by decide, by decide, ?_⟩
  rw [Matrix.det_fin_two]
  change Complex.I ^ 0 * Complex.I ^ 4 - Complex.I ^ 0 * Complex.I ^ 0 = 0
  simp [Complex.isPrimitiveRoot_I.pow_eq_one]

end ChebotarevMinorsTest
