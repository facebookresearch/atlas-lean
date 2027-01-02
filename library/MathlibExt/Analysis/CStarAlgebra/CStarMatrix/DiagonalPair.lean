/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Literal diagonal pairs of star homomorphisms

Two actual homomorphisms form the two diagonal entries of a homomorphism
into the existing matrix type copy. Multiplication is genuine matrix
multiplication; no norm, commutativity, stable fold or class-sum law is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped CStarAlgebra Matrix

universe uC uP uQ uA


namespace NonUnitalStarAlgHom

variable {C : Type uC} {Q : Type uQ}
variable [NonUnitalNonAssocSemiring C] [DistribMulAction ℂ C] [Star C]
variable [NonUnitalNonAssocSemiring Q] [StarAddMonoid Q] [DistribMulAction ℂ Q]

/-- Let `C` and `Q` be possibly nonunital, nonassociative semirings. `ℂ` acts on `C` and on `Q`
preserving addition and zero. `C` has a star operation. `Q` has an additive star involution. For
`phi` and `psi : C →⋆ₙₐ[ℂ] Q`. Literal two-entry diagonal pairing into the `CStarMatrix`
representation. The source need not be unital and the target need not be unital, associative,
commutative or normed. A semiring `Q` with a star reversing products and a complex algebra
structure is a special case.
-/
noncomputable def diagonalPair (phi psi : C →⋆ₙₐ[ℂ] Q) :
    C →⋆ₙₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) Q where
  toFun a := CStarMatrix.ofMatrix
    (Matrix.diagonal (fun k : Fin 2 => (if k = 0 then phi else psi) a))
  map_zero' := by
    apply CStarMatrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' a b := by
    apply CStarMatrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [CStarMatrix.add_apply]
  map_smul' c a := by
    apply CStarMatrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [CStarMatrix.smul_apply]
  map_mul' a b := by
    apply CStarMatrix.ext
    intro i j
    rw [CStarMatrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply]
  map_star' a := by
    apply CStarMatrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [CStarMatrix.star_apply, map_star]

/-- Let `C` and `Q` be possibly nonunital, nonassociative semirings. `ℂ` acts on `C` and on `Q`
preserving addition and zero. `C` has a star operation. `Q` has an additive star involution. For
`phi` and `psi : C →⋆ₙₐ[ℂ] Q`, `a : C` and `i` and `j : Fin 2`. Exact entries of the diagonal
pairing, including both off-diagonal zeros. A semiring `Q` with a star reversing products and a
complex algebra structure is a special case.
-/
theorem diagonalPair_apply (phi psi : C →⋆ₙₐ[ℂ] Q) (a : C) (i j : Fin 2) :
    diagonalPair phi psi a i j =
      if i = j then (if i = 0 then phi a else psi a) else 0 := by
  change Matrix.diagonal
      (fun k : Fin 2 => (if k = 0 then phi else psi) a) i j = _
  rw [Matrix.diagonal_apply]
  split_ifs <;> rfl

end NonUnitalStarAlgHom
