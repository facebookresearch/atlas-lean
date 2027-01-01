/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.AlgebraicGeometry.Modules.Affine

/-!
# Examples for the affine module bridge
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {X : Scheme.{u}} (V : X.Opens) (hV : IsAffineOpen V) (E : X.Modules)

example (s : Γ(E, V)) :
    affineSectionsEquiv V hV E ((affineSectionsEquiv V hV E).symm s) = s :=
  (affineSectionsEquiv V hV E).apply_symm_apply s

example (r : Γ(X, V))
    (s : (moduleSpecΓFunctor.obj (E.restrict hV.fromSpec) : Type u)) :
    affineSectionsEquiv V hV E (r • s) = r • affineSectionsEquiv V hV E s :=
  (affineSectionsEquiv V hV E).map_smul r s

example : (affineBridge V hV).functor.obj (E.over V) ≅ E.restrict hV.fromSpec :=
  affineBridgeObjIso V hV E

example (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (affineBridge V hV).functor := by
  infer_instance

example (R : CommRingCat.{u}) : (Spec R).Modules ≌ (Spec R).Modules :=
  restrictEquivOfIso (Iso.refl (Spec R))

example :
    SheafOfModules.unit (Spec (CommRingCat.of Γ(X, V))).ringCatSheaf ≅
      (affineBridge V hV).functor.obj (SheafOfModules.unit (X.ringCatSheaf.over V)) :=
  affineBridgeUnitIso V hV

end
