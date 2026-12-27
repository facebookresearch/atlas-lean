/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.Limits.IsConnected

/-!
# The unit morphism under restriction and pullback

The restriction unit isomorphism has the ringed-site unit morphism as its adjunction mate, so
the comparison from restriction to pullback preserves the unit morphism. The unit comparison for
pullback is compatible with composition and with equality of morphisms.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

section UnitIsomorphism

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

set_option backward.isDefEq.respectTransparency.types false in
/-- The pullback of the unit sheaf is the unit sheaf. -/
def pullbackUnitIso :
    (_root_.AlgebraicGeometry.Scheme.Modules.pullback f).obj
        (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit X.ringCatSheaf := by
  have : (TopologicalSpace.Opens.map f.base).Final := by
    constructor
    intro U
    let t : StructuredArrow U (TopologicalSpace.Opens.map f.base) :=
      StructuredArrow.mk (Y := (⊤ : Y.Opens)) (homOfLE (by simp))
    let ht : Limits.IsTerminal t := Limits.IsTerminal.ofUniqueHom
      (fun a => StructuredArrow.homMk (homOfLE (show a.right ≤ (⊤ : Y.Opens) from le_top))
        (Subsingleton.elim _ _))
      (fun a m => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _))
    exact isConnected_of_isTerminal _ ht
  have hIso : IsIso (SheafOfModules.pullbackObjUnitToUnit
      (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom) :=
    SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal
      (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom
  exact @asIso X.Modules _ _ _
    (SheafOfModules.pullbackObjUnitToUnit
      (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom) hIso

set_option backward.isDefEq.respectTransparency.types false in
/-- The unit comparison is the morphism `SheafOfModules.pullbackObjUnitToUnit`. -/
@[simp]
theorem pullbackUnitIso_hom :
    (pullbackUnitIso f).hom =
      SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom := rfl

end UnitIsomorphism

set_option backward.isDefEq.respectTransparency.types false in
/-- The unit comparison is compatible with composition: the pulled-back comparison of `g` followed
by the comparison of `f` is `pullbackComp` followed by the comparison of `f ≫ g`. -/
@[reassoc]
theorem pullbackUnitIso_comp {X Y Z : _root_.AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (_root_.AlgebraicGeometry.Scheme.Modules.pullback f).map (pullbackUnitIso g).hom ≫
        (pullbackUnitIso f).hom =
      (_root_.AlgebraicGeometry.Scheme.Modules.pullbackComp f g).hom.app
          (show Z.Modules from SheafOfModules.unit Z.ringCatSheaf) ≫
        (pullbackUnitIso (f ≫ g)).hom := by
  let A := (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f)
  let B := _root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let OZ : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
  let E := _root_.AlgebraicGeometry.Scheme.Modules.pullbackComp f g
  let T := _root_.AlgebraicGeometry.Scheme.Modules.pushforwardComp f g
  let uf : (_root_.AlgebraicGeometry.Scheme.Modules.pullback f).obj OY ⟶ OX :=
    (pullbackUnitIso f).hom
  let ug : (_root_.AlgebraicGeometry.Scheme.Modules.pullback g).obj OZ ⟶ OY :=
    (pullbackUnitIso g).hom
  let ufg : (_root_.AlgebraicGeometry.Scheme.Modules.pullback (f ≫ g)).obj OZ ⟶ OX :=
    (pullbackUnitIso (f ≫ g)).hom
  let pf : OY ⟶ (_root_.AlgebraicGeometry.Scheme.Modules.pushforward f).obj OX :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  let pg : OZ ⟶ (_root_.AlgebraicGeometry.Scheme.Modules.pushforward g).obj OY :=
    SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom
  let pfg : OZ ⟶ (_root_.AlgebraicGeometry.Scheme.Modules.pushforward (f ≫ g)).obj OX :=
    SheafOfModules.unitToPushforwardObjUnit (f ≫ g).toRingCatSheafHom
  change (_root_.AlgebraicGeometry.Scheme.Modules.pullback f).map ug ≫ uf = E.hom.app OZ ≫ ufg
  have hu : A.unit.app OZ ≫ T.hom.app _ =
      B.unit.app OZ ≫ (_root_.AlgebraicGeometry.Scheme.Modules.pushforward (f ≫ g)).map
        (E.inv.app OZ) := by
    have h := unit_conjugateEquiv A B E.inv OZ
    rw [_root_.AlgebraicGeometry.Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
    exact h
  have hx : (A.homEquiv OZ OX) (E.hom.app OZ ≫ ufg) ≫ T.hom.app OX =
      (B.homEquiv OZ OX) ufg := by
    calc
      _ = (A.unit.app OZ ≫ T.hom.app _) ≫
          (_root_.AlgebraicGeometry.Scheme.Modules.pushforward (f ≫ g)).map
            (E.hom.app OZ ≫ ufg) := by
        rw [Adjunction.homEquiv_unit, Category.assoc, T.hom.naturality]
        rw [← Category.assoc]
      _ = (B.unit.app OZ ≫
          (_root_.AlgebraicGeometry.Scheme.Modules.pushforward (f ≫ g)).map (E.inv.app OZ)) ≫
          (_root_.AlgebraicGeometry.Scheme.Modules.pushforward (f ≫ g)).map
            (E.hom.app OZ ≫ ufg) := by rw [hu]
      _ = B.unit.app OZ ≫
          (_root_.AlgebraicGeometry.Scheme.Modules.pushforward (f ≫ g)).map ufg := by
        rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app_assoc]
      _ = _ := (Adjunction.homEquiv_unit B OZ OX ufg).symm
  have hf : (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
      OY OX uf = pf := by
    exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  have hg : (_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv
      OZ OY ug = pg := by
    exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  have hfg : (B.homEquiv OZ OX) ufg = pfg := by
    exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  apply (A.homEquiv OZ OX).injective
  apply (cancel_mono (T.hom.app OX)).mp
  rw [hx, hfg]
  dsimp only [A]
  rw [Adjunction.comp_homEquiv]
  change ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv OZ _)
    (((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ OX)
      ((_root_.AlgebraicGeometry.Scheme.Modules.pullback f).map ug ≫ uf)) ≫ T.hom.app OX = pfg
  rw [Adjunction.homEquiv_naturality_left, hf,
    Adjunction.homEquiv_naturality_right, hg]
  ext U
  rfl

/-- The unit comparison is compatible with `pullbackCongr`. -/
theorem pullbackUnitIso_congr {X Y : _root_.AlgebraicGeometry.Scheme.{u}}
    {f g : X ⟶ Y} (h : f = g) :
    (_root_.AlgebraicGeometry.Scheme.Modules.pullbackCongr h).hom.app
        (SheafOfModules.unit Y.ringCatSheaf) ≫ (pullbackUnitIso g).hom =
      (pullbackUnitIso f).hom := by
  cases h
  change (𝟙 _) ≫ (pullbackUnitIso f).hom = (pullbackUnitIso f).hom
  exact Category.id_comp _

/-- The restriction unit isomorphism is the adjoint transpose of the ringed-site unit morphism. -/
theorem restrictAdjunction_homEquiv_restrictUnitIso_hom
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (restrictAdjunction f).homEquiv
        (SheafOfModules.unit Y.ringCatSheaf) (SheafOfModules.unit X.ringCatSheaf)
        (restrictUnitIso f).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let a : (restrictFunctor f).obj OY ⟶ OX := (restrictUnitIso f).hom
  let b : OY ⟶ (pushforward f).obj OX :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  change (restrictAdjunction f).homEquiv OY OX a = b
  rw [Adjunction.homEquiv_unit]
  ext U r
  change (f.appIso (f ⁻¹ᵁ U)).hom
      (Y.presheaf.map (homOfLE (f.image_preimage_le U)).op r) = f.app U r
  have h : Y.presheaf.map (homOfLE (f.image_preimage_le U)).op ≫
      (f.appIso (f ⁻¹ᵁ U)).hom = f.app U := by
    apply (cancel_mono (f.appIso (f ⁻¹ᵁ U)).inv).mp
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact (f.app_appIso_inv U).symm
  exact congr($h r)

set_option backward.isDefEq.respectTransparency.types false in
/-- The comparison from restriction to pullback, followed by the unit morphism of the pullback, is
the restriction unit isomorphism. -/
theorem restrictFunctorIsoPullback_hom_app_unit
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (restrictFunctorIsoPullback f).hom.app (SheafOfModules.unit Y.ringCatSheaf) ≫
        (show (pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ⟶
            SheafOfModules.unit X.ringCatSheaf from
          SheafOfModules.pullbackObjUnitToUnit.{u}
            (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom) =
      (restrictUnitIso f).hom := by
  let A := restrictAdjunction f
  let B := pullbackPushforwardAdjunction f
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let a : (pullback f).obj OY ⟶ OX :=
    SheafOfModules.pullbackObjUnitToUnit.{u}
      (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom
  let b : (restrictFunctor f).obj OY ⟶ OX := (restrictUnitIso f).hom
  change (A.leftAdjointUniq B).hom.app OY ≫ a = b
  apply (A.homEquiv OY OX).injective
  rw [Adjunction.homEquiv_naturality_right]
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
  rw [← Adjunction.homEquiv_unit]
  have ha : B.homEquiv OY OX a =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  exact ha.trans (restrictAdjunction_homEquiv_restrictUnitIso_hom f).symm

end AlgebraicGeometry.Scheme.Modules
