/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.ModuleSkyscraper

/-!
# Pullback of modules on stalks

Under a continuous map of spaces with a compatible map of sheaves of
commutative rings, the skyscraper functors commute with pushforward
and restriction of scalars. Taking left adjoints identifies the stalk of
a pullback with extension of scalars on stalks.
-/

@[expose] public noncomputable section

namespace SheafOfModules

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Presheaf

universe u

variable {X Y : TopCat.{u}} (f : X ⟶ Y)
  (R : X.Sheaf CommRingCat.{u}) (S : Y.Sheaf CommRingCat.{u})
  (φ : (sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj S ⟶
    ((Opens.map f).sheafPushforwardContinuous _ _ _).obj
      ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R))
  (x : X) (ρ : ↑(stalk S.obj (f x)) →+* ↑(stalk R.obj x))
  (hg : ∀ (U : Opens Y) (h : f x ∈ U) (a : S.obj.obj (op U)),
    ρ (germ S.obj U (f x) h a) = germ R.obj ((Opens.map f).obj U) x h (φ.hom.app (op U) a))

include hg in
/-- Under a ring map on stalks compatible with the maps on sections,
the pushforward of a module skyscraper is the skyscraper of the
restriction of scalars. -/
def pushSky : skyFunctor R x ⋙ pushforward φ ≅
    ModuleCat.restrictScalars ρ ⋙ skyFunctor S (f x) :=
  NatIso.ofComponents (fun W =>
    let A := (pushforward φ).obj (moduleSky R x W)
    let B := moduleSky S (f x) ((ModuleCat.restrictScalars ρ).obj W)
    { hom := ⟨{
        app U := ModuleCat.ofHom (X := A.val.obj U) (Y := B.val.obj U)
          { toFun := fun m => m
            map_add' := fun _ _ => rfl
            map_smul' := fun a m => funext fun h =>
              congrArg (fun r : ↑(stalk R.obj x) => r • m h) (hg U.unop h.down a).symm }
        naturality := fun _ => rfl }⟩
      inv := ⟨{
        app U := ModuleCat.ofHom (X := B.val.obj U) (Y := A.val.obj U)
          { toFun := fun m => m
            map_add' := fun _ _ => rfl
            map_smul' := fun a m => funext fun h =>
              congrArg (fun r : ↑(stalk R.obj x) => r • m h) (hg U.unop h.down a) }
        naturality := fun _ => rfl }⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ => rfl)

set_option backward.isDefEq.respectTransparency.types false in
/-- If the maps on sections and on stalks agree on germs,
then taking stalks after pullback agrees with extension of scalars after
taking stalks, by `Adjunction.leftAdjointUniq`. -/
def pullStalk : pullback φ ⋙ moduleStalk R x ≅
    moduleStalk S (f x) ⋙ ModuleCat.extendScalars ρ :=
  Adjunction.leftAdjointUniq
    (((pullbackPushforwardAdjunction φ).comp (moduleStalkAdjunction R x)).ofNatIsoRight
      (pushSky f R S φ x ρ hg))
    ((moduleStalkAdjunction S (f x)).comp (ModuleCat.extendRestrictScalarsAdj ρ))

variable (M : SheafOfModules.{u} ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R))

/-- The comparison from the stalk of the pushforward to the original
module stalk with scalars restricted along the map on stalks. Compatibility
of the ring maps on germs gives linearity of `TopCat.Presheaf.stalkPushforward`. -/
def pushStalkHom : (moduleStalk S (f x)).obj ((pushforward φ).obj M) ⟶
    (ModuleCat.restrictScalars ρ).obj ((moduleStalk R x).obj M) :=
  let g := (stalkPushforward Ab.{u} f M.val.presheaf x).hom
  ModuleCat.ofHom (X := (moduleStalk S (f x)).obj ((pushforward φ).obj M))
    (Y := (ModuleCat.restrictScalars ρ).obj ((moduleStalk R x).obj M))
    { g with
      map_smul' := linear_on_germs S (f x) (M := (pushforward φ).obj M)
        (W := (ModuleCat.restrictScalars ρ).obj ((moduleStalk R x).obj M)) g fun U h a m => by
        have he (s : ((pushforward φ).obj M).val.obj (op U)) :
            g (germ ((pushforward φ).obj M).val.presheaf U (f x) h s) =
              germ M.val.presheaf ((Opens.map f).obj U) x h s :=
          ConcreteCategory.congr_hom (stalkPushforward_germ _ f M.val.presheaf U x h) s
        erw [he, he]
        exact (PresheafOfModules.germ_smul M.val x ((Opens.map f).obj U) h
          (φ.hom.app (op U) a) m).trans
            (congrArg (fun b : ↑(stalk R.obj x) =>
              b • germ M.val.presheaf ((Opens.map f).obj U) x h m) (hg U h a).symm) }

/-- The morphism of stalks of the pushforward acts on representatives by
inverse image of opens, by `TopCat.Presheaf.stalkPushforward_germ`. -/
lemma pushStalkHom_germ (U : Opens Y) (h : f x ∈ U)
    (m : ((pushforward φ).obj M).val.obj (op U)) :
    pushStalkHom f R S φ x ρ hg M
      (germ ((pushforward φ).obj M).val.presheaf U (f x) h m) =
        germ M.val.presheaf ((Opens.map f).obj U) x h m :=
  ConcreteCategory.congr_hom (stalkPushforward_germ _ f M.val.presheaf U x h) m

variable {M} {N : SheafOfModules.{u} ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R)}

/-- The comparison on pushforwards for compatible ring maps is natural in the module. -/
lemma pushStalkHom_naturality (g : M ⟶ N) :
    (moduleStalk S (f x)).map ((pushforward φ).map g) ≫ pushStalkHom f R S φ x ρ hg N =
      pushStalkHom f R S φ x ρ hg M ≫
        (ModuleCat.restrictScalars ρ).map ((moduleStalk R x).map g) := by
  ext t
  obtain ⟨U, h, m, rfl⟩ := exists_germ_eq ((pushforward φ).obj M).val.presheaf t
  exact (congrArg (pushStalkHom f R S φ x ρ hg N)
    (moduleStalk_map_germ S (f x) ((pushforward φ).map g) U h m)).trans <|
      (pushStalkHom_germ f R S φ x ρ hg N U h _).trans <|
        ((congrArg ((ModuleCat.restrictScalars ρ).map ((moduleStalk R x).map g))
          (pushStalkHom_germ f R S φ x ρ hg M U h m)).trans
            (moduleStalk_map_germ R x g ((Opens.map f).obj U) h m)).symm
/-- For an inducing map of spaces and compatible maps on stalks,
taking the stalk of a pushforward at an image point agrees with
restricting scalars on the stalk at the chosen source point. This uses
`TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing`. -/
def pushStalk (hf : Topology.IsInducing f) : pushforward φ ⋙ moduleStalk S (f x) ≅
    moduleStalk R x ⋙ ModuleCat.restrictScalars ρ :=
  NatIso.ofComponents (fun M => by
    have : IsIso ((forget₂ _ Ab).map (pushStalkHom f R S φ x ρ hg M)) :=
      stalkPushforward.stalkPushforward_iso_of_isInducing Ab.{u} hf M.val.presheaf x
    have := isIso_of_reflects_iso (pushStalkHom f R S φ x ρ hg M) (forget₂ _ Ab)
    exact asIso (pushStalkHom f R S φ x ρ hg M))
    (fun g => pushStalkHom_naturality f R S φ x ρ hg g)

set_option backward.isDefEq.respectTransparency.types false in

/-- With compatible maps on stalks and an adjoint pullback, the pullback unit
on the stalk at `f x` becomes the scalar extension unit after the pushforward
and pullback comparisons. This follows from `Adjunction.unit_leftAdjointUniq_hom_app`. -/
lemma unit_pullStalk
    (P : SheafOfModules.{u} ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj S)) :
    (moduleStalk S (f x)).map ((pullbackPushforwardAdjunction φ).unit.app P) ≫
      pushStalkHom f R S φ x ρ hg ((pullback φ).obj P) ≫
        (ModuleCat.restrictScalars ρ).map ((pullStalk f R S φ x ρ hg).hom.app P) =
      (ModuleCat.extendRestrictScalarsAdj ρ).unit.app ((moduleStalk S (f x)).obj P) := by
  let a := ((pullbackPushforwardAdjunction φ).comp (moduleStalkAdjunction R x)).ofNatIsoRight
      (pushSky f R S φ x ρ hg)
  let b := (moduleStalkAdjunction S (f x)).comp (ModuleCat.extendRestrictScalarsAdj ρ)
  have e := Adjunction.unit_leftAdjointUniq_hom_app a b P
  ext t
  obtain ⟨U, h, m, rfl⟩ := exists_germ_eq P.val.presheaf t
  let η := (pullbackPushforwardAdjunction φ).unit.app P
  let k := (ModuleCat.restrictScalars ρ).map ((pullStalk f R S φ x ρ hg).hom.app P)
  exact ((congrArg k ((congrArg (pushStalkHom f R S φ x ρ hg ((pullback φ).obj P))
    (moduleStalk_map_germ S (f x) η U h m)).trans
      (pushStalkHom_germ f R S φ x ρ hg ((pullback φ).obj P) U h _)))).trans
        (congrArg (fun t => t.val.app (op U) m ⟨h⟩) e)

end SheafOfModules
