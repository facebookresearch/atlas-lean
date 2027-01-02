/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonClassicalPullbackPreservesSource

/-!
# Tests for preservation of the source conditions by classical pullback

The derived inverse image acts on the groupoid fibres, two successive derived inverse images
preserve both conditions, and each condition can be read off on its own.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps

universe u

namespace MathlibExtTest.AlgebraicGeometry
namespace DerivedClassicalComplexComparisonClassicalPullbackPreservesSource

variable (O : ∀ X : Scheme.{u}, EtaleStructureSource X) (L : EtalePullbackSystem O)
  {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C) (J : AffineEtaleModuleSource O A)
  (J' : AffineEtaleModuleSource O B) (J'' : AffineEtaleModuleSource O C)

/-- The induced functor on groupoid fibres is the derived inverse image on objects. -/
example (E : ComplexesFibre L J) :
    ((classicalPullback (classical_pullback_preserves_source O L A B f J J')).obj E).of.obj =
      (etaleDerivedPullback (L.derived (Spec.map f))).obj E.of.obj :=
  rfl

include J' in
/-- Two successive derived inverse images preserve both conditions. -/
private theorem preserves_twice (E : EtaleDerived O (Spec A)) (h : ComplexesProperty L J E) :
    ComplexesProperty L J'' ((etaleDerivedPullback (L.derived (Spec.map g))).obj
      ((etaleDerivedPullback (L.derived (Spec.map f))).obj E)) :=
  (classical_pullback_preserves_source O L B C g J' J'').preserves _
    ((classical_pullback_preserves_source O L A B f J J').preserves E h)

/-- The derived inverse image has a bounded finite projective presentation over the target. -/
example (E : EtaleDerived O (Spec A)) (h : ComplexesProperty L J E) :
    ∃ P : StrictPerfectComplex B, Nonempty ((etaleDerivedPullback (L.derived (Spec.map f))).obj E ≅
      associatedEtaleDerived J' P.complex) :=
  ((classical_pullback_preserves_source O L A B f J J').preserves E h).1

/-- The self-Ext group in degree `-1` vanishes on every field fibre of the derived inverse image. -/
example (E : EtaleDerived O (Spec A)) (h : ComplexesProperty L J E) (K : Type u) [Field K]
    (b : B →+* K) :
    let E' := (etaleDerivedPullback (L.derived (Spec.map (CommRingCat.ofHom b)))).obj
      ((etaleDerivedPullback (L.derived (Spec.map f))).obj E)
    Subsingleton (E' ⟶ E'⟦(-1 : ℤ)⟧) :=
  ((classical_pullback_preserves_source O L A B f J J').preserves E h).2 K b (-1) (by decide)

end DerivedClassicalComplexComparisonClassicalPullbackPreservesSource
end MathlibExtTest.AlgebraicGeometry
