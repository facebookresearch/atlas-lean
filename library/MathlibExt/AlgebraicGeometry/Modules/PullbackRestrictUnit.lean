/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
/-
Historical source credit

The unit-restriction proof generalizes the original proof by @toskua to
an arbitrary commuting square of open immersions.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.PullbackRestrictCommute
public import MathlibExt.AlgebraicGeometry.Modules.PullbackUnitComparison

/-!
# The structure module in a commuting pullback-restriction square

For a commuting square with two opposite open immersions, the pullback-restriction comparison is
compatible with the unit morphisms of the structure modules.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency.types false in
/-- On the structure module, the restricted unit morphism of `p` is the pullback-restriction
comparison followed by the unit morphism of `pW`, through the restriction isomorphisms of the unit
modules. -/
theorem pullbackRestrictCommuteIso_structureUnit
    {W X Y U : Scheme.{u}} (p : X ⟶ Y) (k : W ⟶ X) [IsOpenImmersion k]
    (i : U ⟶ Y) [IsOpenImmersion i] (pW : W ⟶ U) (h : k ≫ p = pW ≫ i) :
    (restrictFunctor k).map (SheafOfModules.pullbackObjUnitToUnit p.toRingCatSheafHom) ≫
        (restrictUnitIso k).hom =
      (_root_.AlgebraicGeometry.Scheme.pullbackRestrictCommuteIso p k i pW h
        (SheafOfModules.unit Y.ringCatSheaf)).hom ≫
        (pullback pW).map (restrictUnitIso i).hom ≫
        SheafOfModules.pullbackObjUnitToUnit pW.toRingCatSheafHom := by
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let OW : W.Modules := SheafOfModules.unit W.ringCatSheaf
  let OU : U.Modules := SheafOfModules.unit U.ringCatSheaf
  let Rk := restrictFunctor k
  let Pk := pullback k
  let PW := pullback pW
  let dk := restrictFunctorIsoPullback k
  let di := restrictFunctorIsoPullback i
  let ekp := pullbackComp k p
  let eWi := pullbackComp pW i
  let eh := pullbackCongr h
  let up : (pullback p).obj OY ⟶ OX := (pullbackUnitIso p).hom
  let uk : Pk.obj OX ⟶ OW := (pullbackUnitIso k).hom
  let ui : (pullback i).obj OY ⟶ OU := (pullbackUnitIso i).hom
  let uW : PW.obj OU ⟶ OW := (pullbackUnitIso pW).hom
  let rk : Rk.obj OX ⟶ OW := (restrictUnitIso k).hom
  let ri : (restrictFunctor i).obj OY ⟶ OU := (restrictUnitIso i).hom
  let vkp : (pullback (k ≫ p)).obj OY ⟶ OW := (pullbackUnitIso (k ≫ p)).hom
  let vWi : (pullback (pW ≫ i)).obj OY ⟶ OW := (pullbackUnitIso (pW ≫ i)).hom
  let ρ := _root_.AlgebraicGeometry.Scheme.pullbackRestrictCommuteIso p k i pW h OY
  change Rk.map up ≫ rk = ρ.hom ≫ PW.map ri ≫ uW
  have hk : dk.hom.app OX ≫ uk = rk := restrictFunctorIsoPullback_hom_app_unit k
  have hi : di.hom.app OY ≫ ui = ri := restrictFunctorIsoPullback_hom_app_unit i
  have hinv : di.inv.app OY ≫ ri = ui := by
    rw [← hi, Iso.inv_hom_id_app_assoc]
  have hn : Rk.map up ≫ dk.hom.app OX =
      dk.hom.app ((pullback p).obj OY) ≫ Pk.map up := dk.hom.naturality up
  have hck : Pk.map up ≫ uk = ekp.hom.app OY ≫ vkp := pullbackUnitIso_comp k p
  have hcW : PW.map ui ≫ uW = eWi.hom.app OY ≫ vWi := pullbackUnitIso_comp pW i
  have hh : eh.hom.app OY ≫ vWi = vkp := pullbackUnitIso_congr h
  have hρ : ρ.hom = dk.hom.app ((pullback p).obj OY) ≫
      ekp.hom.app OY ≫ eh.hom.app OY ≫ eWi.inv.app OY ≫ PW.map (di.inv.app OY) := rfl
  rw [hρ]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, hinv, hcW]
  rw [Iso.inv_hom_id_app_assoc, hh]
  rw [← hck, ← Category.assoc (dk.hom.app ((pullback p).obj OY)) (Pk.map up) uk,
    ← hn, Category.assoc, hk]

end AlgebraicGeometry.Scheme.Modules
