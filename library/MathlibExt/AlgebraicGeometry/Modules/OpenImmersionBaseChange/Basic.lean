/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Modules.OpenImmersionBaseChange.Scalars
public import MathlibExt.CategoryTheory.InverseComponentNaturality

/-!
# Pushforward and restriction on a Cartesian square of open immersions

In a Cartesian square with two opposite open immersions, restricting a direct image agrees with
the direct image of the restriction. On sections, the comparison is transport along the equality
of two opens, which is linear over the sections of the base; its inverse is transport along the
opposite equality.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
universe u
namespace AlgebraicGeometry
variable {X Y U V : Scheme.{u}} (f : X ⟶ Y) (g : U ⟶ V) (iU : U ⟶ X) (iV : V ⟶ Y)
  [IsOpenImmersion iU] [IsOpenImmersion iV] (H : IsPullback g iU iV f)

/-- The component over `W` of the comparison from the restricted direct image to the direct image
of the restriction. -/
noncomputable def openImmersionBaseChangeComponent (M : X.Modules) (W : V.Opens) :
    ((restrictFunctor iV).obj ((Scheme.Modules.pushforward f).obj M)).val.obj (Opposite.op W) ⟶
      ((Scheme.Modules.pushforward g).obj ((restrictFunctor iU).obj M)).val.obj (Opposite.op W) := by
  let A := ((restrictFunctor iV).obj ((Scheme.Modules.pushforward f).obj M)).val.obj (Opposite.op W)
  let B := ((Scheme.Modules.pushforward g).obj ((restrictFunctor iU).obj M)).val.obj (Opposite.op W)
  let h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W
  let _ : Module (X.ringCatSheaf.obj.obj (Opposite.op (f ⁻¹ᵁ (iV ''ᵁ W)))) A :=
    (M.val.obj (Opposite.op (f ⁻¹ᵁ (iV ''ᵁ W)))).isModule
  let _ : Module (X.ringCatSheaf.obj.obj (Opposite.op (iU ''ᵁ (g ⁻¹ᵁ W))))
      (M.presheaf.obj (Opposite.op (iU ''ᵁ (g ⁻¹ᵁ W)))) :=
    (M.val.obj (Opposite.op (iU ''ᵁ (g ⁻¹ᵁ W)))).isModule
  refine ModuleCat.ofHom (X := A) (Y := B) ?_
  refine
    { toFun := M.presheaf.map (eqToHom h).op
      map_add' := map_add _
      map_smul' := ?_ }
  intro r x
  have hm := M.val.map_smul (eqToHom h).op
    (f.app (iV ''ᵁ W) ((iV.appIso W).inv r)) x
  exact hm.trans (congrArg (fun a => a • M.presheaf.map (eqToHom h).op x)
    (openImmersionBaseChange_scalar f g iU iV H W r))

/-- The component over `W` of the inverse comparison: transport along the opposite equality of
opens. -/
noncomputable def openImmersionBaseChangeComponentInv (M : X.Modules) (W : V.Opens) :
    ((Scheme.Modules.pushforward g).obj ((restrictFunctor iU).obj M)).val.obj (Opposite.op W) ⟶
      ((restrictFunctor iV).obj ((Scheme.Modules.pushforward f).obj M)).val.obj (Opposite.op W) := by
  let A := ((restrictFunctor iV).obj ((Scheme.Modules.pushforward f).obj M)).val.obj (Opposite.op W)
  let B := ((Scheme.Modules.pushforward g).obj ((restrictFunctor iU).obj M)).val.obj (Opposite.op W)
  let h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W
  let _ : Module (X.ringCatSheaf.obj.obj (Opposite.op (f ⁻¹ᵁ (iV ''ᵁ W))))
      (M.presheaf.obj (Opposite.op (f ⁻¹ᵁ (iV ''ᵁ W)))) :=
    (M.val.obj (Opposite.op (f ⁻¹ᵁ (iV ''ᵁ W)))).isModule
  let _ : Module (X.ringCatSheaf.obj.obj (Opposite.op (iU ''ᵁ (g ⁻¹ᵁ W)))) B :=
    (M.val.obj (Opposite.op (iU ''ᵁ (g ⁻¹ᵁ W)))).isModule
  refine ModuleCat.ofHom (X := B) (Y := A) ?_
  refine
    { toFun := M.presheaf.map (eqToHom h.symm).op
      map_add' := map_add _
      map_smul' := ?_ }
  intro r x
  have hm := M.val.map_smul (eqToHom h.symm).op ((iU.appIso (g ⁻¹ᵁ W)).inv (g.app W r)) x
  exact hm.trans (congrArg (fun a => a • M.presheaf.map (eqToHom h.symm).op x)
    (openImmersionBaseChange_scalar_inverse f g iU iV H W r))

/-- The comparison component followed by the inverse component is the identity. -/
theorem openImmersionBaseChange_component_hom_inv (M : X.Modules) (W : V.Opens) :
    openImmersionBaseChangeComponent f g iU iV H M W ≫
      openImmersionBaseChangeComponentInv f g iU iV H M W = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Iso.hom_inv_id_apply
    (M.presheaf.mapIso (eqToIso
      (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W)).op) x

/-- The inverse component followed by the comparison component is the identity. -/
theorem openImmersionBaseChange_component_inv_hom (M : X.Modules) (W : V.Opens) :
    openImmersionBaseChangeComponentInv f g iU iV H M W ≫
      openImmersionBaseChangeComponent f g iU iV H M W = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Iso.inv_hom_id_apply
    (M.presheaf.mapIso (eqToIso
      (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W)).op) x

/-- The comparison components commute with restriction to smaller opens. -/
theorem openImmersionBaseChange_component_natural (M : X.Modules) {W Z : V.Opens}
    (j : Opposite.op W ⟶ Opposite.op Z) :
    (((restrictFunctor iV).obj ((Scheme.Modules.pushforward f).obj M)).val.map j) ≫
      (ModuleCat.restrictScalars (V.ringCatSheaf.obj.map j).hom).map
        (openImmersionBaseChangeComponent f g iU iV H M Z) =
    openImmersionBaseChangeComponent f g iU iV H M W ≫
      (((Scheme.Modules.pushforward g).obj ((restrictFunctor iU).obj M)).val.map j) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let a := ((TopologicalSpace.Opens.map f.base).map (iV.opensFunctor.map j.unop)).op
  let b := (iU.opensFunctor.map ((TopologicalSpace.Opens.map g.base).map j.unop)).op
  let eW := (eqToHom
    (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W)).op
  let eZ := (eqToHom
    (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H Z)).op
  have h : a ≫ eZ = eW ≫ b := Subsingleton.elim _ _
  have hm := (M.presheaf.map_comp a eZ).symm.trans
    ((congrArg M.presheaf.map h).trans (M.presheaf.map_comp eW b))
  exact ConcreteCategory.congr_hom hm x

/-- The comparison map from the restricted direct image to the direct image of the restriction. -/
noncomputable def openImmersionBaseChangeHom (M : X.Modules) :
    (restrictFunctor iV).obj ((Scheme.Modules.pushforward f).obj M) ⟶
      (Scheme.Modules.pushforward g).obj ((restrictFunctor iU).obj M) where
  val.app W := openImmersionBaseChangeComponent f g iU iV H M W.unop
  val.naturality j := openImmersionBaseChange_component_natural f g iU iV H M j

/-- The inverse components commute with restriction to smaller opens. -/
theorem openImmersionBaseChange_componentInv_natural (M : X.Modules) {W Z : V.Opens}
    (j : Opposite.op W ⟶ Opposite.op Z) :
    (((Scheme.Modules.pushforward g).obj ((restrictFunctor iU).obj M)).val.map j) ≫
      (ModuleCat.restrictScalars (V.ringCatSheaf.obj.map j).hom).map
        (openImmersionBaseChangeComponentInv f g iU iV H M Z) =
    openImmersionBaseChangeComponentInv f g iU iV H M W ≫
      (((restrictFunctor iV).obj ((Scheme.Modules.pushforward f).obj M)).val.map j) := by
  let R := ModuleCat.restrictScalars (V.ringCatSheaf.obj.map j).hom
  have hz : R.map (openImmersionBaseChangeComponent f g iU iV H M Z) ≫
      R.map (openImmersionBaseChangeComponentInv f g iU iV H M Z) = 𝟙 _ :=
    (R.map_comp _ _).symm.trans ((congrArg R.map
      (openImmersionBaseChange_component_hom_inv f g iU iV H M Z)).trans (R.map_id _))
  exact inverse_component_naturality
    (((restrictFunctor iV).obj ((Scheme.Modules.pushforward f).obj M)).val.map j)
    (((Scheme.Modules.pushforward g).obj ((restrictFunctor iU).obj M)).val.map j)
    (openImmersionBaseChangeComponent f g iU iV H M W)
    (openImmersionBaseChangeComponentInv f g iU iV H M W)
    (R.map (openImmersionBaseChangeComponent f g iU iV H M Z))
    (R.map (openImmersionBaseChangeComponentInv f g iU iV H M Z))
    (openImmersionBaseChange_component_hom_inv f g iU iV H M W)
    (openImmersionBaseChange_component_inv_hom f g iU iV H M W) hz
    (openImmersionBaseChange_component_natural f g iU iV H M j)

/-- The comparison map from the direct image of the restriction to the restricted direct image. -/
noncomputable def openImmersionBaseChangeInv (M : X.Modules) :
    (Scheme.Modules.pushforward g).obj ((restrictFunctor iU).obj M) ⟶
      (restrictFunctor iV).obj ((Scheme.Modules.pushforward f).obj M) where
  val.app W := openImmersionBaseChangeComponentInv f g iU iV H M W.unop
  val.naturality j := openImmersionBaseChange_componentInv_natural f g iU iV H M j

/-- Pushforward and open restriction commute on a Cartesian square. -/
noncomputable def openImmersionBaseChangeIso (M : X.Modules) :
    (restrictFunctor iV).obj ((Scheme.Modules.pushforward f).obj M) ≅
      (Scheme.Modules.pushforward g).obj ((restrictFunctor iU).obj M) where
  hom := openImmersionBaseChangeHom f g iU iV H M
  inv := openImmersionBaseChangeInv f g iU iV H M
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro W
    exact openImmersionBaseChange_component_hom_inv f g iU iV H M W.unop
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro W
    exact openImmersionBaseChange_component_inv_hom f g iU iV H M W.unop

end AlgebraicGeometry
