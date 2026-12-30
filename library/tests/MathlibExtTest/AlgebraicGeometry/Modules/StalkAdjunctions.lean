/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.Modules.StalkAdjunctions

/-!
# The stalk comparisons on schemes

Use the given local ring map at a scheme point, and check the
compatibility with the unit of the pullback adjunction.
-/

open CategoryTheory AlgebraicGeometry SheafOfModules

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)

noncomputable example : Scheme.Modules.pullback f ⋙ moduleStalk X.sheaf x ≅
    moduleStalk Y.sheaf (f x) ⋙ ModuleCat.extendScalars (f.stalkMap x).hom :=
  pullStalk f.base X.sheaf Y.sheaf f.toRingCatSheafHom x (f.stalkMap x).hom
    (fun U => f.germ_stalkMap_apply U x)

example (P : Y.Modules) :
    (moduleStalk Y.sheaf (f x)).map ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app P) ≫
      pushStalkHom f.base X.sheaf Y.sheaf f.toRingCatSheafHom x (f.stalkMap x).hom
        (fun U => f.germ_stalkMap_apply U x) ((Scheme.Modules.pullback f).obj P) ≫
        (ModuleCat.restrictScalars (f.stalkMap x).hom).map
          ((pullStalk f.base X.sheaf Y.sheaf f.toRingCatSheafHom x (f.stalkMap x).hom
            (fun U => f.germ_stalkMap_apply U x)).hom.app P) =
      (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom).unit.app
        ((moduleStalk Y.sheaf (f x)).obj P) :=
  unit_pullStalk f.base X.sheaf Y.sheaf f.toRingCatSheafHom x (f.stalkMap x).hom
    (fun U => f.germ_stalkMap_apply U x) P
