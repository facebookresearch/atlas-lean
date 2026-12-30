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

public import MathlibExt.Analysis.CStarAlgebra.CStarMatrix.Basic
public import MathlibExt.LinearAlgebra.Matrix.ZeroExtension
public import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Finite square C-star matrix padding

The map retains the original entries through the actual finite index
embedding and is nonunital. Its C-star specialization preserves the actual
operator norm, including empty source stages and zero coefficient algebras.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CStarMatrix

universe u

/-- Let `A` be a possibly nonunital, not necessarily associative semiring with a distributive
complex scalar action and an additive star involution; a possibly nonunital ring with a complex
module structure is a special case. For natural numbers `n` and `m`. Assume `n ≤ m`. Top-left finite
padding, with the existing matrix zero-extension value, bundled as a nonunital complex star-algebra
homomorphism.
-/
def zeroExtendStarAlgHom
    {A : Type u} [NonUnitalNonAssocSemiring A] [DistribMulAction ℂ A] [StarAddMonoid A]
    {n m : ℕ} (h : n ≤ m) :
    CStarMatrix (Fin n) (Fin n) A →⋆ₙₐ[ℂ] CStarMatrix (Fin m) (Fin m) A where
  toFun X := ofMatrix (Matrix.zeroExtend h (ofMatrix.symm X))
  map_zero' := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.zeroExtend h (ofMatrix.symm (0 : CStarMatrix (Fin n) (Fin n) A)) i j = 0
    rw [Matrix.zeroExtend_apply]
    split_ifs <;> rfl
  map_add' X Y := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.zeroExtend h (ofMatrix.symm (X + Y)) i j =
      Matrix.zeroExtend h (ofMatrix.symm X) i j + Matrix.zeroExtend h (ofMatrix.symm Y) i j
    simp only [Matrix.zeroExtend_apply]
    split_ifs
    · rfl
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
  map_smul' z X := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.zeroExtend h (ofMatrix.symm (z • X)) i j =
      z • Matrix.zeroExtend h (ofMatrix.symm X) i j
    simp only [Matrix.zeroExtend_apply]
    split_ifs
    · rfl
    · exact (smul_zero z).symm
    · exact (smul_zero z).symm
  map_mul' X Y := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.zeroExtend h (ofMatrix.symm (X * Y)) i j =
      ∑ k : Fin m, Matrix.zeroExtend h (ofMatrix.symm X) i k *
        Matrix.zeroExtend h (ofMatrix.symm Y) k j
    by_cases hi : i.val < n
    · by_cases hj : j.val < n
      · rw [Matrix.zeroExtend_apply, dite_eq_left hi, dite_eq_left hj]
        change ∑ l : Fin n, X ⟨i.val, hi⟩ l * Y l ⟨j.val, hj⟩ = _
        refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ ?_ ?_
        · intro k hk
          have hkn : ¬ k.val < n := fun hkn => hk ⟨⟨k.val, hkn⟩, Fin.ext rfl⟩
          simp only [Matrix.zeroExtend_apply, hkn, hi, ↓reduceDIte, zero_mul]
        · intro l
          simp only [Matrix.zeroExtend_apply, hi, hj, Fin.val_castLE, l.is_lt, ↓reduceDIte]
          rfl
      · rw [Matrix.zeroExtend_apply, dite_eq_left hi, dite_eq_right hj]
        symm
        apply Finset.sum_eq_zero
        intro k _
        simp only [Matrix.zeroExtend_apply, hj, ↓reduceDIte, dite_eq_ite, ite_self, mul_zero]
    · rw [Matrix.zeroExtend_apply, dite_eq_right hi]
      symm
      apply Finset.sum_eq_zero
      intro k _
      simp only [Matrix.zeroExtend_apply, hi, ↓reduceDIte, zero_mul]
  map_star' X := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.zeroExtend h (ofMatrix.symm (star X)) i j =
      star (Matrix.zeroExtend h (ofMatrix.symm X) j i)
    by_cases hi : i.val < n <;> by_cases hj : j.val < n <;>
      simp only [Matrix.zeroExtend_apply, hi, hj, ↓reduceDIte,
        ofMatrix_symm_apply, CStarMatrix.star_apply, star_zero]

/-- Let `A` be a possibly nonunital, not necessarily associative semiring with a distributive
complex scalar action and an additive star involution; a possibly nonunital ring with a complex
module structure is a special case. For natural numbers `n` and `m` and
`X : CStarMatrix (Fin n) (Fin n) A`. Assume `n ≤ m`. The bundled padding map has exactly the
existing matrix zero-extension value.
-/
@[simp]
theorem zeroExtendStarAlgHom_apply
    {A : Type u} [NonUnitalNonAssocSemiring A] [DistribMulAction ℂ A] [StarAddMonoid A]
    {n m : ℕ} (h : n ≤ m) (X : CStarMatrix (Fin n) (Fin n) A) :
    zeroExtendStarAlgHom h X = ofMatrix (Matrix.zeroExtend h (ofMatrix.symm X)) :=
  rfl

/-- Let `A` be a possibly nonunital, not necessarily associative semiring with a distributive
complex scalar action and an additive star involution; a possibly nonunital ring with a complex
module structure is a special case. For natural numbers `n` and `m`,
`X : CStarMatrix (Fin n) (Fin n) A` and `i` and `j : Fin m`. Assume `n ≤ m`. Padding retains every
entry and makes the added rows and columns zero.
-/
theorem zeroExtendStarAlgHom_apply_entry
    {A : Type u} [NonUnitalNonAssocSemiring A] [DistribMulAction ℂ A] [StarAddMonoid A]
    {n m : ℕ} (h : n ≤ m) (X : CStarMatrix (Fin n) (Fin n) A) (i j : Fin m) :
    zeroExtendStarAlgHom h X i j =
      if hi : i.val < n then
        if hj : j.val < n then X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else 0 :=
  rfl

/-- Let `A` be a possibly nonunital, not necessarily associative semiring with a distributive
complex scalar action and an additive star involution; a possibly nonunital ring with a complex
module structure is a special case. For natural numbers `n` and `m`. Assume `n ≤ m`. Finite zero
padding is injective through the retained entries, with no norm or nonzero-coefficient hypothesis.
-/
theorem zeroExtendStarAlgHom_injective
    {A : Type u} [NonUnitalNonAssocSemiring A] [DistribMulAction ℂ A] [StarAddMonoid A]
    {n m : ℕ} (h : n ≤ m) :
    Function.Injective (zeroExtendStarAlgHom (A := A) h) := by
  intro X Y hXY
  apply (ofMatrix (m := Fin n) (n := Fin n) (A := A)).symm.injective
  apply Matrix.zeroExtend_injective h
  have hCopy :=
    congrArg (ofMatrix (m := Fin m) (n := Fin m) (A := A)).symm hXY
  change Matrix.zeroExtend h (ofMatrix.symm X) =
    Matrix.zeroExtend h (ofMatrix.symm Y) at hCopy
  exact hCopy

/-- Let `A` be a possibly nonunital complex C*-algebra. For natural numbers `n` and `m`. Assume `n ≤ m`.
Use the spectral order on `A`. Finite square padding preserves the operator metric for complete
nonunital C-star coefficients, under their computed spectral order.
-/
theorem zeroExtendStarAlgHom_isometry
    {A : Type u} [NonUnitalCStarAlgebra A]
    {n m : ℕ} (h : n ≤ m) :
    letI : PartialOrder A := CStarAlgebra.spectralOrder A;
    letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A;
    Isometry (zeroExtendStarAlgHom (A := A) h :
      CStarMatrix (Fin n) (Fin n) A → CStarMatrix (Fin m) (Fin m) A) := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact NonUnitalStarAlgHom.isometry (zeroExtendStarAlgHom (A := A) h)
    (zeroExtendStarAlgHom_injective (A := A) h)

end CStarMatrix
