/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Bernstein.Generic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Auxiliary definitions for the planar Bernstein theorem

The common zeros in the torus of two sparse Laurent polynomials, the lowest and highest heights
of a support, the left and right boundaries of its Newton polygon with their trapezoid sums, and
the resultant in `y` of two sparse Laurent polynomials, a Laurent polynomial in `x`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.Bernstein

open MathlibExt.AlgebraicGeometry.BernsteinWanted
open scoped Pointwise
open MeasureTheory

/-- The set of common zeros in the torus `(ℂ^*)²` of the two sparse Laurent polynomials with
supports `A` and `B` and coefficients `a` and `b`. -/
def zeroSet (A B : Finset (Fin 2 → ℤ)) (a : A → ℂ) (b : B → ℂ) : Set (ℂˣ × ℂˣ) :=
  {z | sparseEval A a z = 0 ∧ sparseEval B b z = 0}

/-- The conclusion of Bernstein's theorem in the plane for two fixed nonempty supports `A` and `B`:
for generic coefficients, the set of common zeros in the torus `(ℂ^*)²` is finite and its
cardinality is the mixed area of the Newton polygons of `A` and `B`. -/
def Statement (A B : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty) : Prop :=
  IsGeneric A B (fun a b ↦ (zeroSet A B a b).Finite ∧
    ((zeroSet A B a b).ncard : ℝ) = mixedArea A B hA hB)

/-- The lowest height of a nonempty support `S ⊆ ℤ²`, that is, the least second coordinate of its
exponents. -/
def lo (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) : ℤ := (S.image fun u ↦ u 1).min' (hS.image _)

/-- The highest height of a nonempty support `S ⊆ ℤ²`, that is, the greatest second coordinate of
its exponents. -/
def hi (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) : ℤ := (S.image fun u ↦ u 1).max' (hS.image _)

/-- **Left boundary of a Newton polygon.** The infimum of the first coordinates of the points of the
Newton polygon of `S` at height `j`, that is, with second coordinate `j`. It is `0` when there is no
such point. -/
def leftB (S : Finset (Fin 2 → ℤ)) (j : ℝ) : ℝ :=
  sInf ((fun p : Fin 2 → ℝ ↦ p 0) '' {p | p ∈ newtonPolygon S ∧ p 1 = j})

/-- **Right boundary of a Newton polygon.** The supremum of the first coordinates of the points of
the Newton polygon of `S` at height `j`, that is, with second coordinate `j`. It is `0` when there
is no such point. -/
def rightB (S : Finset (Fin 2 → ℤ)) (j : ℝ) : ℝ :=
  sSup ((fun p : Fin 2 → ℝ ↦ p 0) '' {p | p ∈ newtonPolygon S ∧ p 1 = j})

/-- The trapezoid sum of the left boundary of the Newton polygon of a nonempty support `S`: the sum
of `(leftB S k + leftB S (k + 1)) / 2` over the integers `k` with `lo S ≤ k < hi S`. -/
def Lsum (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) : ℝ :=
  ∑ k ∈ Finset.Ico (lo S hS) (hi S hS), (leftB S k + leftB S (k + 1)) / 2

/-- The trapezoid sum of the right boundary of the Newton polygon of a nonempty support `S`: the sum
of `(rightB S k + rightB S (k + 1)) / 2` over the integers `k` with `lo S ≤ k < hi S`. -/
def Rsum (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) : ℝ :=
  ∑ k ∈ Finset.Ico (lo S hS) (hi S hS), (rightB S k + rightB S (k + 1)) / 2

/-- The coordinatewise inclusion `ℤ² → ℝ²`, as an additive homomorphism. -/
def castHom : (Fin 2 → ℤ) →+ (Fin 2 → ℝ) where
  toFun u i := (u i : ℝ)
  map_zero' := by ext; simp
  map_add' u v := by ext; simp

/-- The sparse Laurent polynomial with nonempty support `S` and coefficients `c`, divided by `y` to
the power `lo S`, as a polynomial in `y` over the Laurent polynomials in `x`: the sum of
`c_u x^{u_0} y^{u_1 - lo S}` over `u ∈ S`. -/
def ypoly (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) (c : S → ℂ) :
    Polynomial (LaurentPolynomial ℂ) :=
  ∑ u : S, Polynomial.monomial ((u : Fin 2 → ℤ) 1 - lo S hS).toNat
    (LaurentPolynomial.C (c u) * LaurentPolynomial.T ((u : Fin 2 → ℤ) 0))

/-- **Resultant in `y` of two sparse Laurent polynomials.** For nonempty supports `A` and `B` and
coefficients `a` and `b`, the resultant with respect to `y` of `ypoly A hA a` and `ypoly B hB b`,
taken in the formal degrees `hi A - lo A` and `hi B - lo B`. It is a Laurent polynomial in `x`. -/
def res (A B : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty) (a : A → ℂ)
    (b : B → ℂ) : LaurentPolynomial ℂ :=
  Polynomial.resultant (ypoly A hA a) (ypoly B hB b) (hi A hA - lo A hA).toNat
    (hi B hB - lo B hB).toNat

/-- The lowest exponent with a nonzero coefficient in a Laurent polynomial in one variable over `ℂ`,
with value `0` for the zero polynomial. -/
def lowExp (p : LaurentPolynomial ℂ) : ℤ :=
  if h : p.coeff.support.Nonempty then p.coeff.support.min' h else 0

/-- The highest exponent with a nonzero coefficient in a Laurent polynomial in one variable over
`ℂ`, with value `0` for the zero polynomial. -/
def highExp (p : LaurentPolynomial ℂ) : ℤ :=
  if h : p.coeff.support.Nonempty then p.coeff.support.max' h else 0

/-- A nonempty support `S ⊆ ℤ²` has unique ends when exactly one of its exponents lies at the
highest height `hi S` and exactly one lies at the lowest height `lo S`. -/
def UniqueEnds (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) : Prop :=
  (S.filter fun u ↦ u 1 = hi S hS).card = 1 ∧ (S.filter fun u ↦ u 1 = lo S hS).card = 1

/-- Two supports `A, B ⊆ ℤ²` are degenerate when every difference of two exponents of `A` is
parallel to every difference of two exponents of `B`: the determinant of the two differences is
zero. -/
def Degenerate (A B : Finset (Fin 2 → ℤ)) : Prop :=
  ∀ u ∈ A, ∀ u' ∈ A, ∀ v ∈ B, ∀ v' ∈ B,
    (u 0 - u' 0) * (v 1 - v' 1) - (u 1 - u' 1) * (v 0 - v' 0) = 0

/-- The shear `(i, j) ↦ (i, j + k i)` of the exponent lattice `ℤ²`, for an integer `k`, as a
bijection. -/
def shear (k : ℤ) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun u := ![u 0, u 1 + k * u 0]
  invFun u := ![u 0, u 1 - k * u 0]
  left_inv u := by ext i; fin_cases i <;> simp
  right_inv u := by ext i; fin_cases i <;> simp

-- The bijection between a support and its sheared copy.
private def shearEquiv (k : ℤ) (A : Finset (Fin 2 → ℤ)) : A ≃ A.map (shear k).toEmbedding where
  toFun u := ⟨shear k u, Finset.mem_map_of_mem _ u.2⟩
  invFun v := ⟨(shear k).symm v, by
    obtain ⟨u, hu, h⟩ := Finset.mem_map.mp v.2
    rw [← h]
    simpa using hu⟩
  left_inv u := by ext1; simp
  right_inv v := by ext1; simp

-- The real shear `(p₀, p₁) ↦ (p₀, p₁ + k p₀)`.
private def realShear (k : ℤ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  Matrix.toLin' !![1, 0; (k : ℝ), 1]

private theorem realShear_apply (k : ℤ) (p : Fin 2 → ℝ) :
    realShear k p = ![p 0, p 1 + k * p 0] := by
  ext i
  fin_cases i
  · simp [realShear, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [realShear, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

private theorem newtonPolygon_shear (k : ℤ) (A : Finset (Fin 2 → ℤ)) :
    newtonPolygon (A.map (shear k).toEmbedding) = realShear k '' newtonPolygon A := by
  rw [newtonPolygon, newtonPolygon, LinearMap.image_convexHull, Set.image_image]
  congr 1
  ext p
  simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe,
    exists_exists_and_eq_and]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [realShear_apply]
  constructor <;> rintro rfl <;> ext i <;> fin_cases i <;> simp [shear]

private theorem volume_realShear (k : ℤ) (s : Set (Fin 2 → ℝ)) :
    volume (realShear k '' s) = volume s := by
  rw [MeasureTheory.Measure.addHaar_image_linearMap, realShear, LinearMap.det_toLin',
    Matrix.det_fin_two_of]
  simp

private theorem mixedArea_shear (k : ℤ) (A B : Finset (Fin 2 → ℤ)) (hA : A.Nonempty)
    (hB : B.Nonempty) :
    mixedArea (A.map (shear k).toEmbedding) (B.map (shear k).toEmbedding) hA.map hB.map =
      mixedArea A B hA hB := by
  simp only [mixedArea, newtonPolygon_shear]
  rw [← Set.image_add (realShear k), volume_realShear, volume_realShear, volume_realShear]

-- The torus automorphism matching a sheared support with the original one.
private def torusShear (k : ℤ) : ℂˣ × ℂˣ ≃ ℂˣ × ℂˣ where
  toFun z := (z.1 * z.2 ^ k, z.2)
  invFun z := (z.1 * z.2 ^ (-k), z.2)
  left_inv z := by ext1 <;> simp [mul_assoc]
  right_inv z := by ext1 <;> simp [mul_assoc]

private theorem sparseEval_shear (k : ℤ) (A : Finset (Fin 2 → ℤ)) (a : A → ℂ) (z : ℂˣ × ℂˣ) :
    sparseEval (A.map (shear k).toEmbedding) (a ∘ (shearEquiv k A).symm) z =
      sparseEval A a (torusShear k z) := by
  rw [sparseEval, sparseEval, ← (shearEquiv k A).sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  congr 2
  change z.1 ^ ((u : Fin 2 → ℤ) 0) * z.2 ^ ((u : Fin 2 → ℤ) 1 + k * (u : Fin 2 → ℤ) 0) =
    (z.1 * z.2 ^ k) ^ ((u : Fin 2 → ℤ) 0) * z.2 ^ ((u : Fin 2 → ℤ) 1)
  rw [mul_zpow, ← zpow_mul, zpow_add, mul_assoc]
  congr 1
  exact mul_comm _ _

/-- **Invariance under shears.** Let `A` and `B` be nonempty supports and `k` an integer. If the
conclusion of Bernstein's theorem in the plane holds for the images of `A` and `B` under the shear
`(i, j) ↦ (i, j + k i)`, then it holds for `A` and `B`. -/
theorem statement_of_shear (k : ℤ) (A B : Finset (Fin 2 → ℤ)) (hA : A.Nonempty)
    (hB : B.Nonempty)
    (h : Statement (A.map (shear k).toEmbedding) (B.map (shear k).toEmbedding) (hA.map) (hB.map)) :
    Statement A B hA hB := by
  obtain ⟨D, hD, hgood⟩ := h
  refine ⟨MvPolynomial.rename (Sum.map (shearEquiv k A).symm (shearEquiv k B).symm) D, ?_, ?_⟩
  · exact fun h0 ↦ hD (MvPolynomial.rename_injective _
      (Sum.map_injective.mpr ⟨(shearEquiv k A).symm.injective, (shearEquiv k B).symm.injective⟩)
      (h0.trans (map_zero _).symm))
  intro a b hab
  rw [MvPolynomial.eval_rename, Sum.elim_comp_map] at hab
  obtain ⟨hfin, hcard⟩ := hgood _ _ hab
  have hset : zeroSet (A.map (shear k).toEmbedding) (B.map (shear k).toEmbedding)
      (a ∘ (shearEquiv k A).symm) (b ∘ (shearEquiv k B).symm) =
      torusShear k ⁻¹' zeroSet A B a b := by
    ext z
    simp [zeroSet, sparseEval_shear]
  have himage : zeroSet A B a b = torusShear k '' zeroSet (A.map (shear k).toEmbedding)
      (B.map (shear k).toEmbedding) (a ∘ (shearEquiv k A).symm) (b ∘ (shearEquiv k B).symm) := by
    rw [hset, Equiv.image_preimage]
  refine ⟨?_, ?_⟩
  · rw [himage]
    exact hfin.image _
  · rw [himage, Set.ncard_image_of_injective _ (torusShear k).injective, ← mixedArea_shear k]
    exact hcard

/-- The reflection `(i, j) ↦ (-i, j)` of the exponent lattice `ℤ²`, as a bijection. -/
def negFirst : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun u := ![-u 0, u 1]
  invFun u := ![-u 0, u 1]
  left_inv u := by ext i; fin_cases i <;> simp
  right_inv u := by ext i; fin_cases i <;> simp

/-- The image of a support `S ⊆ ℤ²` under the reflection `(i, j) ↦ (-i, j)`. -/
def refl (S : Finset (Fin 2 → ℤ)) : Finset (Fin 2 → ℤ) := S.map negFirst.toEmbedding

end MathlibExt.AlgebraicGeometry.Bernstein
