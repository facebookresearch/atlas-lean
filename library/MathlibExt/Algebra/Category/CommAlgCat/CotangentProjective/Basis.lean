/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.Cotangent
public import MathlibExt.Algebra.Category.CommAlgCat.Free
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Projective cotangent coefficients from polynomial presentations

A polynomial presentation over a target algebra gives a basis of its
cotangent coefficients by extension of scalars along the presented
augmentation. Transport along the presentation isomorphism proves
projectivity of the cotangent coefficient object.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace CommAlgCat

variable (k : Type u) [CommRing k] (A : CommAlgCat.{max u v} k)

attribute [local instance] cotangentAlgebra cotangentScalarTower

/-- The polynomial source with the actual augmentation of its presentation. -/
def polynomialPresentationOver (P : Over A) (σ : Type (max u v))
    (e : (free.{u, v} k).obj σ ≅ P.left) : Over A :=
  Over.mk (e.hom ≫ P.hom)

/-- The native basis after extension along the actual presented augmentation. -/
def polynomialCotangentBasis (P : Over A) (σ : Type (max u v))
    (e : (free.{u, v} k).obj σ ≅ P.left) :
    Module.Basis σ A (cotangent k A (polynomialPresentationOver k A P σ e)) := by
  letI : Algebra (MvPolynomial σ k) A := (e.hom ≫ P.hom).hom.toRingHom.toAlgebra
  exact (KaehlerDifferential.mvPolynomialBasis k σ).baseChange A

/-- Polynomial linearization is projective over an arbitrary final target. -/
theorem polynomialCotangent_projective (P : Over A) (σ : Type (max u v))
    (e : (free.{u, v} k).obj σ ≅ P.left) : Projective (cotangent k A P) := by
  let eOver : polynomialPresentationOver k A P σ e ≅ P := Over.isoMk e rfl
  have hpoly : Projective (cotangent k A (polynomialPresentationOver k A P σ e)) :=
    ModuleCat.projective_of_free (polynomialCotangentBasis k A P σ e)
  exact Projective.of_iso ((cotangentFunctor k A).mapIso eOver) hpoly

end CommAlgCat

end
