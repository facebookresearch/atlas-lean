/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The projection of the multiplicative group

The Laurent polynomial algebra is smooth by localization of the polynomial algebra. Evaluation
at one splits the projection on spectra.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace FrameProjection
open _root_.AlgebraicGeometry LaurentPolynomial CategoryTheory

variable (A : Type*) [CommRing A]

/-- The structural morphism of the scheme of frames of a trivial line. -/
def projection : Spec (.of (LaurentPolynomial A)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (LaurentPolynomial A)))

/-- The Laurent spectrum is smooth over the coefficient ring. -/
lemma smooth : Smooth (projection A) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).2
  apply RingHom.smooth_algebraMap.2
  have tower : IsScalarTower A (Polynomial A) (LaurentPolynomial A) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (Polynomial.toLaurent_C r).symm
  have pol : Algebra.Smooth A (Polynomial A) := ⟨inferInstance, inferInstance⟩
  have loc : Algebra.Smooth (Polynomial A) (LaurentPolynomial A) :=
    Algebra.Smooth.of_isLocalization_Away Polynomial.X
  exact Algebra.Smooth.comp A (Polynomial A) (LaurentPolynomial A)

/-- The Laurent spectrum covers the base: evaluation at one gives a section. -/
lemma surjective : Surjective (projection A) := by
  let e := LaurentPolynomial.eval₂ (RingHom.id A) 1
  let j := Spec.map (CommRingCat.ofHom e)
  have h : j ≫ projection A = 𝟙 _ := by
    unfold j projection
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    exact LaurentPolynomial.eval₂_C _ _ _
  exact ⟨fun x ↦ ⟨j x, congrArg (fun k : Spec (.of A) ⟶ Spec (.of A) ↦ k x) h⟩⟩

end FrameProjection
end AlgebraicGeometry.RootStackArtin
