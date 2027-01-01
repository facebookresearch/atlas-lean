/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import MathlibExt.AlgebraicGeometry.Modules.OpenImmersionBaseChange.SectionMaps

/-!
# Ring scalars in a Cartesian square of open immersions

In a Cartesian square with two opposite open immersions, the image of a preimage is the preimage
of the image. Transport along this equality of opens is compatible with the section maps of the
two parallel morphisms and the section isomorphisms of the open immersions.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace AlgebraicGeometry

/-- Transport along the equality of opens carries a scalar mapped by `f` over the image open to
the scalar mapped by `g`, through the section isomorphisms of the open immersions. -/
theorem openImmersionBaseChange_scalar {X Y U V : Scheme.{u}}
    (f : X ⟶ Y) (g : U ⟶ V) (iU : U ⟶ X) (iV : V ⟶ Y)
    [IsOpenImmersion iU] [IsOpenImmersion iV] (H : IsPullback g iU iV f)
    (W : V.Opens) (r : Γ(V,W)) :
    X.ringCatSheaf.obj.map
        (eqToHom (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W)).op
        (f.app (iV ''ᵁ W) ((iV.appIso W).inv r)) =
      (iU.appIso (g ⁻¹ᵁ W)).inv (g.app W r) := by
  let h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W
  have hf := openImmersionComposite_app iU f (iV ''ᵁ W) (g ⁻¹ᵁ W) h
  have hs : (iU ≫ f).appLE (iV ''ᵁ W) (g ⁻¹ᵁ W)
      (by rw [← H.w, Scheme.Hom.comp_preimage]; exact
        g.preimage_mono (iV.preimage_image_eq W).symm.le) =
    (iV.appIso W).hom ≫ g.app W := by
    have he := Scheme.Hom.appLE_comp_appLE g iV (iV ''ᵁ W) W (g ⁻¹ᵁ W)
      (iV.preimage_image_eq W).symm.le le_rfl
    have hmap := (congrArg (fun a => a ≫ g.app W) (iV.appIso_hom' W)).trans
      ((congrArg (fun a => iV.appLE (iV ''ᵁ W) W (iV.preimage_image_eq W).symm.le ≫ a)
        (g.app_eq_appLE (U := W))).trans he)
    have hc₁ : g ⁻¹ᵁ W ≤ (g ≫ iV) ⁻¹ᵁ (iV ''ᵁ W) := by
      rw [Scheme.Hom.comp_preimage]
      exact g.preimage_mono (iV.preimage_image_eq W).symm.le
    have hc₂ : g ⁻¹ᵁ W ≤ (iU ≫ f) ⁻¹ᵁ (iV ''ᵁ W) := by
      rw [← H.w]
      exact hc₁
    have heq := composite_appLE_congr (g ≫ iV) (iU ≫ f) H.w
      (iV ''ᵁ W) (g ⁻¹ᵁ W) hc₁ hc₂
    exact (hmap.trans heq).symm
  have hv := ConcreteCategory.congr_hom (hf.symm.trans hs) ((iV.appIso W).inv r)
  have hin := Iso.inv_hom_id_apply (iV.appIso W) r
  have hvalue : (iU.appIso (g ⁻¹ᵁ W)).hom
      (X.ringCatSheaf.obj.map (eqToHom h).op (f.app (iV ''ᵁ W) ((iV.appIso W).inv r))) =
      g.app W r :=
    hv.trans (congrArg (g.app W).hom hin)
  have ho := congrArg (fun a => (iU.appIso (g ⁻¹ᵁ W)).inv.hom a) hvalue
  exact (Iso.hom_inv_id_apply (iU.appIso (g ⁻¹ᵁ W)) _).symm.trans ho

/-- Transport along the opposite equality of opens carries the scalar mapped by `g` back to the
scalar mapped by `f` over the image open. -/
theorem openImmersionBaseChange_scalar_inverse {X Y U V : Scheme.{u}}
    (f : X ⟶ Y) (g : U ⟶ V) (iU : U ⟶ X) (iV : V ⟶ Y)
    [IsOpenImmersion iU] [IsOpenImmersion iV] (H : IsPullback g iU iV f)
    (W : V.Opens) (r : Γ(V,W)) :
    X.ringCatSheaf.obj.map
        (eqToHom (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W).symm).op
        ((iU.appIso (g ⁻¹ᵁ W)).inv (g.app W r)) =
      f.app (iV ''ᵁ W) ((iV.appIso W).inv r) := by
  let h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W
  let E := X.ringCatSheaf.obj.mapIso (eqToIso h).op
  have hs := openImmersionBaseChange_scalar f g iU iV H W r
  have hi := congrArg (fun a : X.ringCatSheaf.obj.obj (Opposite.op (iU ''ᵁ (g ⁻¹ᵁ W))) =>
    E.inv.hom a) hs.symm
  exact hi.trans (Iso.hom_inv_id_apply E _)

end AlgebraicGeometry
