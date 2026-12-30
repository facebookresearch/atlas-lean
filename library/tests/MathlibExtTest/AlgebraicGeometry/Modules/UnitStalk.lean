/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.Modules.UnitStalk

/-!
# The germ of one

Check the inverse equivalence on the germ of the constant section one.
-/

open CategoryTheory Opposite AlgebraicGeometry Scheme.Modules

example {X : Scheme} (x : X) (U : X.Opens) (h : x ∈ U) :
    (unitStalkEquiv x).symm
      (TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf U x h
        (1 : X.presheaf.obj (op U))) = 1 := by
  apply (unitStalkEquiv x).symm_apply_eq.mpr
  exact (toUnitStalk_germ x U h 1).symm.trans (congrArg (toUnitStalk x) (map_one _))
