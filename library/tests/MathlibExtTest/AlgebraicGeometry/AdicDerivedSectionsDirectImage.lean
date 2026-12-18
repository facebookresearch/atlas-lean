/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.AdicDerivedSectionsDirectImage

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry AdicDerivedContracts AdicDerivedSectionsDirectImage
open ProEtaleCohomologyFunctoriality

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] HasDerivedCategory.standard

-- The inverse comparison is definitionally the canonical derived composition transformation.
example (R : Type) [CommRing R] {Y X : Scheme.{0}} (f : Y ⟶ X) :
    let F := pushforward R f
    let S := sections R X
    let T := sections R Y
    let e : F.mapCochainComplexPlus ⋙ S.mapCochainComplexPlus ≅ T.mapCochainComplexPlus :=
      NatIso.ofComponents (cochainSectionsPushforward R f) (by
        intro K L u
        apply (CochainComplex.Plus.ι (ModuleCat.{1} R)).map_injective
        exact ((Functor.mapHomologicalComplexCompIso (sectionsPushforward R f)
          (.up ℤ)).hom.naturality u.hom))
    (globalSectionsPushforward R f).comparison.inv =
      Functor.natTransOfIsRightDerivedFunctorComp e DerivedCategory.Plus.Q
        DerivedCategory.Plus.Q DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _)
        F.rightDerivedFunctorPlusUnit S.rightDerivedFunctorPlusUnit T.rightDerivedFunctorPlusUnit :=
  rfl

-- Traversing the comparison backwards gives the inverse cochain comparison followed by the units.
example (R : Type) [CommRing R] {Y X : Scheme.{0}} (f : Y ⟶ X) (K : Cochains R Y) :
    let e := (globalSectionsPushforward R f).comparison
    (sections R Y).rightDerivedFunctorPlusUnit.app K ≫ e.inv.app (DerivedCategory.Plus.Q.obj K) =
      (DerivedCategory.Plus.Q.mapIso (cochainSectionsPushforward R f K)).inv ≫
        (sections R X).rightDerivedFunctorPlusUnit.app
          ((pushforward R f).mapCochainComplexPlus.obj K) ≫
        (derivedSections R X).map ((pushforward R f).rightDerivedFunctorPlusUnit.app K) := by
  let c := globalSectionsPushforward R f
  let e := DerivedCategory.Plus.Q.mapIso (cochainSectionsPushforward R f K)
  have h := congrArg (fun z => e.inv ≫ z ≫ (c.comparison.app (DerivedCategory.Plus.Q.obj K)).inv)
    (c.normalized K).symm
  simpa [e, Category.assoc, derivedPushforward, derivedSections, -Functor.mapIso_hom,
    -Functor.mapIso_inv] using h
