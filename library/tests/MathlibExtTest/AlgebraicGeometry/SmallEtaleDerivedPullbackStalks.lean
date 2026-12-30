/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SmallEtaleDerivedPullbackStalks
import MathlibExt.AlgebraicGeometry.SmallEtaleModuleScalars

/-!
# The structure sheaf on the small étale site

The structure sheaf has projective stalks, so its derived inverse image is its inverse image, and
invertible global functions act on small étale modules by isomorphisms.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SmallEtaleDerivedPullback
open MathlibExt.AlgebraicGeometry.SmallEtaleModuleScalars

namespace MathlibExtTest.AlgebraicGeometry.SmallEtaleDerivedPullbackStalks

universe u

attribute [local instance] HasDerivedCategory.standard

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {X Y : Scheme.{u}}

private theorem hasProjectiveStalks_unit :
    HasProjectiveStalks (SheafOfModules.unit (etaleStructureRing O Y)) :=
  fun _ _ _ _ => SheafOfModules.projective_stalkFunctor_unit _

private theorem hasProjectiveStalks_of_isZero {M : EtaleModules O Y} (hM : IsZero M) :
    HasProjectiveStalks M :=
  fun _ _ _ s => (SheafOfModules.stalkFunctor (Scheme.pointSmallEtale s)
    (R := etaleStructureRing O Y)).map_isZero hM |>.projective

private theorem isIso_derivedPullbackCounit_unit {f : X ⟶ Y} {D : EtaleRingedMapSource O f}
    (L : EtaleDerivedPullbackSource D) :
    IsIso ((etaleDerivedPullbackCounit L).app ((HomologicalComplex.single (EtaleModules O Y)
      (.up ℤ) 0).obj (SheafOfModules.unit (etaleStructureRing O Y)))) := by
  refine isIso_derivedPullbackCounit_app L _ 0 fun j => ?_
  by_cases hj : j = 0
  · subst hj
    intro Ω _ _ s
    exact (hasProjectiveStalks_unit Ω s).of_iso ((SheafOfModules.stalkFunctor
      (Scheme.pointSmallEtale s) (R := etaleStructureRing O Y)).mapIso
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).symm)
  · exact hasProjectiveStalks_of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj)

private theorem isIso_scalar_of_isUnit {r : Γ(X, ⊤)} (hr : IsUnit r) (M : EtaleModules O X) :
    IsIso ((scalarRingHom O X r).app M) := by
  have := (isUnit_iff_isIso _).1 (hr.map (scalarRingHom O X))
  exact inferInstanceAs (IsIso ((scalarRingHom O X r).asHom.app M))

end MathlibExtTest.AlgebraicGeometry.SmallEtaleDerivedPullbackStalks
