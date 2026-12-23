/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonClassicalEtaleCompositeDerivation

/-!
# Tests for the classical étale composite derivation

Derived inverse images of complexes of étale modules compose without a further hypothesis. The
composition isomorphism is compatible with the derivation counits, maps to the composite are
determined by the comparison, and the isomorphisms iterate to three composable morphisms.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence

namespace MathlibExtTest.AlgebraicGeometry
namespace DerivedClassicalComplexComparisonClassicalEtaleCompositeDerivation

universe u

attribute [local instance] HasDerivedCategory.standard

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {L : EtalePullbackSystem O}
  (C : EtalePushforwardCoherence L) {X Y Z T : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T)

/-- The composition isomorphism takes the comparison of the composite to the derivation counit
of the inverse image along `f ≫ g`. -/
private theorem composition_compatible_with_counits :
    Functor.whiskerLeft DerivedCategory.Q
        (etaleDerivedComp (classical_etale_composite_derivation O L C X Y Z f g)).hom ≫
      etaleCompositeDerivedComparison C f g = etaleDerivedPullbackCounit (L.derived (f ≫ g)) := by
  have := (classical_etale_composite_derivation O L C X Y Z f g).isLeftDerived
  exact (Functor.leftDerivedNatTrans_fac _ _ _ (etaleCompositeDerivedComparison C f g)
    (HomologicalComplex.quasiIso (EtaleModules O Z) (.up ℤ)) _).trans (Category.comp_id _)

/-- A natural transformation to the composite of derived inverse images is determined by its
composite with the comparison. -/
private theorem hom_ext_of_comparison {G : EtaleDerived O Z ⥤ EtaleDerived O X}
    (a b : G ⟶ etaleDerivedPullback (L.derived g) ⋙ etaleDerivedPullback (L.derived f))
    (hab : Functor.whiskerLeft DerivedCategory.Q a ≫ etaleCompositeDerivedComparison C f g =
      Functor.whiskerLeft DerivedCategory.Q b ≫ etaleCompositeDerivedComparison C f g) : a = b :=
  have := (classical_etale_composite_derivation O L C X Y Z f g).isLeftDerived
  Functor.leftDerived_ext _ (etaleCompositeDerivedComparison C f g)
    (HomologicalComplex.quasiIso (EtaleModules O Z) (.up ℤ)) G a b hab

include C in
/-- The derived inverse image along three composable morphisms is the composite of the three
derived inverse images. -/
private theorem three_morphisms :
    Nonempty (etaleDerivedPullback (L.derived (f ≫ g ≫ h)) ≅
      (etaleDerivedPullback (L.derived h) ⋙ etaleDerivedPullback (L.derived g)) ⋙
        etaleDerivedPullback (L.derived f)) :=
  ⟨etaleDerivedComp (classical_etale_composite_derivation O L C X Y T f (g ≫ h)) ≪≫
    Functor.isoWhiskerRight
      (etaleDerivedComp (classical_etale_composite_derivation O L C Y Z T g h)) _⟩

end DerivedClassicalComplexComparisonClassicalEtaleCompositeDerivation
end MathlibExtTest.AlgebraicGeometry
