/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.AlgebraicGeometry.Modules.PullbackRestrictCommute
import MathlibExt.AlgebraicGeometry.Modules.PullbackRestrictUnit

/-!
# Examples for the pullback and restriction comparison

For a commuting square with two opposite open immersions, the examples use the natural
comparison, its pushforward mate and the unit equations.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

variable {W X Y U : Scheme.{u}} (p : X ⟶ Y) (k : W ⟶ X) [IsOpenImmersion k]
    (i : U ⟶ Y) [IsOpenImmersion i] (pW : W ⟶ U) (h : k ≫ p = pW ≫ i)
    (F : Y.Modules)

example :
    (Scheme.pullbackRestrictCommuteNatIso p k i pW h).app F =
      Scheme.pullbackRestrictCommuteIso p k i pW h F :=
  Scheme.pullbackRestrictCommuteNatIso_app p k i pW h F

example :
    conjugateEquiv
        ((Scheme.Modules.pullbackPushforwardAdjunction p).comp (Scheme.Modules.restrictAdjunction k))
        ((Scheme.Modules.restrictAdjunction i).comp (Scheme.Modules.pullbackPushforwardAdjunction pW))
        (Scheme.pullbackRestrictCommuteNatIso p k i pW h).inv =
      (Scheme.pushforwardCommuteIso p k i pW h).hom :=
  Scheme.pullbackRestrictCommuteIso_conjugate p k i pW h

example :
    ((Scheme.Modules.pullbackPushforwardAdjunction p).comp (Scheme.Modules.restrictAdjunction k)).unit.app F ≫
        (Scheme.pushforwardCommuteIso p k i pW h).hom.app
          ((Scheme.Modules.pullback p ⋙ Scheme.Modules.restrictFunctor k).obj F) =
      ((Scheme.Modules.restrictAdjunction i).comp
        (Scheme.Modules.pullbackPushforwardAdjunction pW)).unit.app F ≫
        (Scheme.Modules.pushforward pW ⋙ Scheme.Modules.pushforward i).map
          ((Scheme.pullbackRestrictCommuteNatIso p k i pW h).inv.app F) :=
  Scheme.pullbackRestrictCommuteIso_unit p k i pW h F

set_option backward.isDefEq.respectTransparency.types false in
example :
    (Scheme.Modules.pullbackUnitIso p).hom =
      SheafOfModules.pullbackObjUnitToUnit p.toRingCatSheafHom :=
  Scheme.Modules.pullbackUnitIso_hom p

example :
    (Scheme.Modules.pullback k).map (Scheme.Modules.pullbackUnitIso p).hom ≫
        (Scheme.Modules.pullbackUnitIso k).hom =
      (Scheme.Modules.pullbackComp k p).hom.app
          (SheafOfModules.unit Y.ringCatSheaf) ≫
        (Scheme.Modules.pullbackUnitIso (k ≫ p)).hom :=
  Scheme.Modules.pullbackUnitIso_comp k p

example {q : X ⟶ Y} (hpq : p = q) :
    (Scheme.Modules.pullbackCongr hpq).hom.app (SheafOfModules.unit Y.ringCatSheaf) ≫
        (Scheme.Modules.pullbackUnitIso q).hom = (Scheme.Modules.pullbackUnitIso p).hom :=
  Scheme.Modules.pullbackUnitIso_congr hpq

set_option backward.isDefEq.respectTransparency.types false in
example :
    (Scheme.Modules.restrictFunctor k).map (SheafOfModules.pullbackObjUnitToUnit p.toRingCatSheafHom) ≫
        (Scheme.Modules.restrictUnitIso k).hom =
      (Scheme.pullbackRestrictCommuteIso p k i pW h (SheafOfModules.unit Y.ringCatSheaf)).hom ≫
        (Scheme.Modules.pullback pW).map (Scheme.Modules.restrictUnitIso i).hom ≫
        SheafOfModules.pullbackObjUnitToUnit pW.toRingCatSheafHom :=
  Scheme.Modules.pullbackRestrictCommuteIso_structureUnit p k i pW h
