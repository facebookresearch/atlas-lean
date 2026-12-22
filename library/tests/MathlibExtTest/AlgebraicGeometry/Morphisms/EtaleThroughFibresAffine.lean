/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.Morphisms.EtaleThroughFibresAffine

/-! Tests for `MathlibExt.AlgebraicGeometry.Morphisms.EtaleThroughFibresAffine`. -/

open CategoryTheory Limits AlgebraicGeometry

namespace MathlibExtTest.EtaleThroughFibresAffine

universe u

-- The fibre map commutes with the inclusions of the fibres.
example {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) (s : S) :
    Over.fiberHom f s ≫ Y.hom.fiberι s = X.hom.fiberι s ≫ f.left :=
  (Over.isPullback_fiberHom f s).w

-- An étale morphism over `S` is étale at every point of each of its fibre maps.
example {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) [Etale f.left] (s : S)
    (z : X.hom.fiber s) :
    haveI := Over.locallyOfFinitePresentation_fiberHom f s
    z ∈ (Over.fiberHom f s).etaleLocus := by
  have : Etale (Over.fiberHom f s) :=
    MorphismProperty.of_isPullback (P := @Etale) (Over.isPullback_fiberHom f s).flip ‹_›
  rw [Scheme.Hom.etaleLocus_eq_top]
  trivial

-- The affine case, from the morphism to the fibre: the point corresponding to `x` is in the
-- étale locus of the fibre map.
example (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] [Module.Flat A B] [Algebra.FinitePresentation A B]
    [hAB : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    (x : PrimeSpectrum B)
    (hx : x ∈ (Spec.map (CommRingCat.ofHom (algebraMap A B))).etaleLocus) :
    (Spec.map (CommRingCat.ofHom (algebraMap R B))).asFiber x ∈
      @Scheme.Hom.etaleLocus _ _
        (Over.fiberHom (Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))))
          (V := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))
          (Spec.map (CommRingCat.ofHom (algebraMap A B)))
          (by
            change Spec.map _ ≫ Spec.map _ = Spec.map _
            rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]))
          (Spec.map (CommRingCat.ofHom (algebraMap R B)) x))
        (@Over.locallyOfFinitePresentation_fiberHom _ _ _ _ hAB _) :=
  (Spec.mem_etaleLocus_iff_mem_etaleLocus_fiberHom R A B x).1 hx

end MathlibExtTest.EtaleThroughFibresAffine
