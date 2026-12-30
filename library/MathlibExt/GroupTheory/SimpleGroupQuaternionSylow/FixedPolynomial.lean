/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.FixedRestriction
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Basic

/-!
# Polynomials commute with restriction to fixed indices

Reduce modulo two before restricting the matrix. Equivariance suffices for the restriction of a
matrix polynomial to be the same polynomial of the restricted matrix.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open Matrix Polynomial

private theorem fixed_product {K X Y : Type*} [CommRing K] [CharP K 2] [Fintype X] [Fintype Y]
    (τ : Equiv.Perm X) (ht : ∀ x, τ (τ (τ (τ x))) = x) (e : Y ≃ {x // τ x = x})
    (A B : Matrix X X K) (ha : A.submatrix τ τ = A) (hb : B.submatrix τ τ = B) :
    let ι := fun y ↦ (e y).val
    (A * B).submatrix ι ι = A.submatrix ι ι * B.submatrix ι ι := by
  classical
  intro ι
  have hm := restrict_mul_fourth_power τ ht A B (fun i j ↦ congrFun (congrFun ha i) j)
    (fun i j ↦ congrFun (congrFun hb i) j)
  have he := congrArg (fun M : Matrix {x // τ x = x} {x // τ x = x} K ↦ M.submatrix e e) hm
  rw [← submatrix_mul_equiv _ _ e e e] at he
  exact he

/-- **Polynomial restriction in residue characteristic two.** Let $A$ be a square matrix over a
commutative ring $R$, indexed by a finite set $X$, and invariant under applying a permutation
$\tau$ with $\tau^4=1$ to both indices. Let $Y$ enumerate the fixed indices, and $B$ be another
matrix on $Y$. If the restriction of $A$ agrees with $B$ after the homomorphism $R\to K$ to a
commutative ring of characteristic two, the same holds for $p(A)$ and $p(B)$ for every
$p\in R[X]$. The fixed set need not be nonempty.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, Proposition 13.2, equation (13.3), pp. 301–302)][dade1971simple]. -/
public theorem fixed_polynomial {R K X Y : Type*} [CommRing R] [CommRing K] [CharP K 2]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (r : R →+* K)
    (τ : Equiv.Perm X) (ht : ∀ x, τ (τ (τ (τ x))) = x) (e : Y ≃ {x // τ x = x})
    (A : Matrix X X R) (B : Matrix Y Y R) (ha : A.submatrix τ τ = A)
    (hB : (r.mapMatrix A).submatrix (fun y ↦ (e y).val) (fun y ↦ (e y).val) = r.mapMatrix B)
    (p : R[X]) : (r.mapMatrix (aeval A p)).submatrix (fun y ↦ (e y).val) (fun y ↦ (e y).val) =
      r.mapMatrix (aeval B p) := by
  let ι := fun y ↦ (e y).val
  have hi : Function.Injective ι := Subtype.val_injective.comp e.injective
  have hInv : (r.mapMatrix A).submatrix τ τ = r.mapMatrix A := congrArg r.mapMatrix ha
  suffices h : (r.mapMatrix (aeval A p)).submatrix τ τ = r.mapMatrix (aeval A p) ∧
      (r.mapMatrix (aeval A p)).submatrix ι ι = r.mapMatrix (aeval B p) from h.2
  induction p using Polynomial.induction_on with
  | C a =>
    constructor
    · ext i j
      simp [aeval_C, RingHom.mapMatrix_apply, submatrix_apply, algebraMap_matrix_apply]
    · ext i j
      simp [aeval_C, RingHom.mapMatrix_apply, submatrix_apply, algebraMap_matrix_apply, hi.eq_iff]
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨congrArg₂ (· + ·) hp.1 hq.1, congrArg₂ (· + ·) hp.2 hq.2⟩
  | monomial n a ih =>
    let q : Polynomial R := C a * Polynomial.X ^ n
    rw [pow_succ, ← mul_assoc]
    change (r.mapMatrix (aeval A (q * Polynomial.X))).submatrix τ τ =
        r.mapMatrix (aeval A (q * Polynomial.X)) ∧
      (r.mapMatrix (aeval A (q * Polynomial.X))).submatrix ι ι =
        r.mapMatrix (aeval B (q * Polynomial.X))
    simp only [map_mul, aeval_X]
    change (r.mapMatrix ((aeval A) q) * r.mapMatrix A).submatrix τ τ = _ ∧ _
    constructor
    · rw [← submatrix_mul_equiv _ _ τ τ τ, ih.1, hInv]
    · rw [fixed_product τ ht e _ _ ih.1 hInv, ih.2, hB]

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
