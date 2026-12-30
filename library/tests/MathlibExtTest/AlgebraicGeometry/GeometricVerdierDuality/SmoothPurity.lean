/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GeometricVerdierDuality.SmoothPurity

/-!
# Tests for the dualizing complex of a smooth complex variety

The theorem applies to a point, and to affine space of every dimension, for which the hypotheses
are checked from the polynomial presentation of its coordinate ring.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.GeometricVerdierDuality.SmoothPurity

open CategoryTheory
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.BettiRealization
open MathlibExt.AlgebraicGeometry.CompactSupportBetti
open WantedExt.AlgebraicGeometry.GeometricVerdierDualityWanted

attribute [local instance] HasDerivedCategory.standard

/-- The point, as a scheme over `ℂ`. -/
def point : ComplexScheme := Over.mk (𝟙 (Spec (.of ℂ)))

instance point_isComplexVariety : IsComplexVariety point :=
  have : IsSeparated point.hom := inferInstanceAs (IsSeparated (𝟙 (Spec (.of ℂ))))
  have : LocallyOfFiniteType point.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  have : QuasiCompact point.hom := inferInstanceAs (QuasiCompact (𝟙 (Spec (.of ℂ))))
  have : IsReduced point.left := inferInstanceAs (IsReduced (Spec (.of ℂ)))
  .of_isReduced point

instance point_smooth : SmoothOfRelativeDimension 0 point.hom :=
  inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 (Spec (.of ℂ))))

example (D : DualizingComplex (space point)) :
    Nonempty (D.obj ≅ (rationalUnit (space point))⟦(2 * (0 : ℕ) : ℤ)⟧) :=
  smooth_purity point 0 D

/-- Affine space of dimension `d`, as a scheme over `ℂ`. -/
def affineSpace (d : ℕ) : ComplexScheme :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin d) ℂ))))

instance affineSpace_isComplexVariety (d : ℕ) : IsComplexVariety (affineSpace d) := by
  let f := CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin d) ℂ))
  have : IsSeparated (affineSpace d).hom := inferInstanceAs (IsSeparated (Spec.map f))
  have : LocallyOfFiniteType (affineSpace d).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := f)).2
      (RingHom.finiteType_algebraMap.2 inferInstance)
  have : QuasiCompact (affineSpace d).hom := inferInstanceAs (QuasiCompact (Spec.map f))
  have : IsReduced (affineSpace d).left :=
    inferInstanceAs (IsReduced (Spec (.of (MvPolynomial (Fin d) ℂ))))
  exact .of_isReduced (affineSpace d)

instance affineSpace_smooth (d : ℕ) : SmoothOfRelativeDimension d (affineSpace d).hom :=
  (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)
    (φ := CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin d) ℂ)))).2
      (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
        ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).2 inferInstance))

example (d : ℕ) (D : DualizingComplex (space (affineSpace d))) :
    Nonempty (D.obj ≅ (rationalUnit (space (affineSpace d)))⟦(2 * d : ℤ)⟧) :=
  smooth_purity (affineSpace d) d D

end MathlibExtTest.AlgebraicGeometry.GeometricVerdierDuality.SmoothPurity
