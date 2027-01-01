/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict

/-! Section-ring maps of composites with an open immersion. -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace AlgebraicGeometry

/-- Equal scheme morphisms have equal restricted section-ring maps. -/
theorem composite_appLE_congr {X Y : Scheme.{u}} (f g : X ⟶ Y) (h : f = g)
    (V : Y.Opens) (U : X.Opens) (hf : U ≤ f ⁻¹ᵁ V) (hg : U ≤ g ⁻¹ᵁ V) :
    f.appLE V U hf = g.appLE V U hg := by
  cases h
  rfl

/-- For an open immersion `i` with `i ''ᵁ W = V`, its section-ring map from `V` to `W` is
transport along this equality followed by the section isomorphism of `i`. -/
theorem openImmersion_appIso_transport {X U : Scheme.{u}} (i : U ⟶ X) [IsOpenImmersion i]
    (W : U.Opens) (V : X.Opens) (h : i ''ᵁ W = V) :
    i.appLE V W (by rw [← h, i.preimage_image_eq]) =
      X.presheaf.map (eqToHom h).op ≫ (i.appIso W).hom := by
  subst V
  exact (i.appIso_hom' W).symm.trans
    ((congrArg (fun a => a ≫ (i.appIso W).hom) (X.presheaf.map_id _)).trans
      (Category.id_comp _)).symm

/-- For an open immersion `i` with `i ''ᵁ W = f ⁻¹ᵁ V`, the section-ring map of `i ≫ f` from `V`
to `W` is the section map of `f`, followed by transport along this equality and the section
isomorphism of `i`. -/
theorem openImmersionComposite_app {X Y U : Scheme.{u}} (i : U ⟶ X) [IsOpenImmersion i]
    (f : X ⟶ Y) (V : Y.Opens) (W : U.Opens) (h : i ''ᵁ W = f ⁻¹ᵁ V) :
    (i ≫ f).appLE V W (by
      rw [Scheme.Hom.comp_preimage, ← h, i.preimage_image_eq]) =
      f.app V ≫ X.presheaf.map (eqToHom h).op ≫ (i.appIso W).hom := by
  exact (Scheme.Hom.comp_appLE i f V W _).trans
    ((congrArg (fun a => f.app V ≫ a) (openImmersion_appIso_transport i W _ h)).trans
      (Category.assoc _ _ _).symm)

end AlgebraicGeometry
