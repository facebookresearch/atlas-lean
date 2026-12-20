/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Comonad comparisons induced by squares of left adjoints

Let `adj₁ : L₁ ⊣ R₁` and `adj₂ : L₂ ⊣ R₂` be adjunctions with `L₁ : A ⥤ B` and `L₂ : C ⥤ D`,
and let `α : G ⋙ L₂ ≅ L₁ ⋙ H` be a natural isomorphism for functors `G : A ⥤ C` and
`H : B ⥤ D`. Write `T₁ = R₁ ⋙ L₁` and `T₂ = R₂ ⋙ L₂` for the functors of the comonads
`adj₁.toComonad` and `adj₂.toComonad`, and `β = mateEquiv adj₁ adj₂ α.hom : R₁ ⋙ G ⟶ H ⋙ R₂`
for the right mate of `α.hom`.

`Adjunction.comonadComparison adj₁ adj₂ α : T₁ ⋙ H ⟶ H ⋙ T₂` has components
`α.inv.app (R₁.obj X) ≫ L₂.map (β.app X) : H (L₁ (R₁ X)) ⟶ L₂ (R₂ (H X))`. Writing `λ` for it,
`ε₁, ε₂` for the counits and `δ₁, δ₂` for the comultiplications of the two comonads:

* `comonadComparison_counit`: `λ_X ≫ ε₂_{H X} = H.map (ε₁_X)`;
* `comonadComparison_comultiplication`:
  `λ_X ≫ δ₂_{H X} = H.map (δ₁_X) ≫ λ_{T₁ X} ≫ T₂.map (λ_X)`;
* `comonadComparison_id_app`: for one adjunction and the identity square `Iso.refl L₁`, every
  component of the comparison is an identity morphism.

The four categories have independent object and morphism universes.
-/

@[expose] public section

namespace CategoryTheory.Adjunction

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
variable [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
variable {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
variable (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
variable {G : A ⥤ C} {H : B ⥤ D}

/-- For adjunctions `adj₁ : L₁ ⊣ R₁`, `adj₂ : L₂ ⊣ R₂` and a natural isomorphism
`α : G ⋙ L₂ ≅ L₁ ⋙ H`, the natural transformation
`(adj₁.toComonad : B ⥤ B) ⋙ H ⟶ H ⋙ (adj₂.toComonad : D ⥤ D)` whose component at `X : B` is
`α.inv.app (R₁.obj X) ≫ L₂.map ((mateEquiv adj₁ adj₂ α.hom).app X)`, a map
`H (L₁ (R₁ X)) ⟶ L₂ (R₂ (H X))`. -/
@[simps]
def comonadComparison (α : G ⋙ L₂ ≅ L₁ ⋙ H) :
    (adj₁.toComonad : B ⥤ B) ⋙ H ⟶ H ⋙ (adj₂.toComonad : D ⥤ D) where
  app X := α.inv.app (R₁.obj X) ≫ L₂.map ((mateEquiv adj₁ adj₂ α.hom).app X)
  naturality X Y f := by
    have hα : H.map (L₁.map (R₁.map f)) ≫ α.inv.app (R₁.obj Y) =
        α.inv.app (R₁.obj X) ≫ L₂.map (G.map (R₁.map f)) :=
      α.inv.naturality (R₁.map f)
    have hβ : G.map (R₁.map f) ≫ (mateEquiv adj₁ adj₂ α.hom).app Y =
        (mateEquiv adj₁ adj₂ α.hom).app X ≫ R₂.map (H.map f) :=
      (mateEquiv adj₁ adj₂ α.hom).naturality f
    change H.map (L₁.map (R₁.map f)) ≫
        (α.inv.app (R₁.obj Y) ≫ L₂.map ((mateEquiv adj₁ adj₂ α.hom).app Y)) =
      (α.inv.app (R₁.obj X) ≫ L₂.map ((mateEquiv adj₁ adj₂ α.hom).app X)) ≫
        L₂.map (R₂.map (H.map f))
    rw [← Category.assoc, hα, Category.assoc, ← L₂.map_comp, hβ, L₂.map_comp,
      Category.assoc]

/-- For `α : G ⋙ L₂ ≅ L₁ ⋙ H`, the comparison respects the counits of the two comonads:
`(comonadComparison adj₁ adj₂ α).app X ≫ adj₂.toComonad.ε.app (H.obj X) =
H.map (adj₁.toComonad.ε.app X)` for every `X : B`. -/
@[reassoc]
theorem comonadComparison_counit (α : G ⋙ L₂ ≅ L₁ ⋙ H) (X : B) :
    (comonadComparison adj₁ adj₂ α).app X ≫ adj₂.toComonad.ε.app (H.obj X) =
      H.map (adj₁.toComonad.ε.app X) := by
  change (α.inv.app (R₁.obj X) ≫ L₂.map ((mateEquiv adj₁ adj₂ α.hom).app X)) ≫
      adj₂.counit.app (H.obj X) = H.map (adj₁.counit.app X)
  rw [Category.assoc, mateEquiv_counit adj₁ adj₂ α.hom X, ← Category.assoc,
    Iso.inv_hom_id_app, Category.id_comp]

/-- For `α : G ⋙ L₂ ≅ L₁ ⋙ H`, the comparison respects the comultiplications of the two
comonads: writing `λ = comonadComparison adj₁ adj₂ α`, `T₁ = adj₁.toComonad` and
`T₂ = adj₂.toComonad`, for every `X : B`,
`λ.app X ≫ T₂.δ.app (H.obj X) = H.map (T₁.δ.app X) ≫ λ.app (T₁.obj X) ≫ T₂.map (λ.app X)`. -/
@[reassoc]
theorem comonadComparison_comultiplication (α : G ⋙ L₂ ≅ L₁ ⋙ H) (X : B) :
    (comonadComparison adj₁ adj₂ α).app X ≫ adj₂.toComonad.δ.app (H.obj X) =
      H.map (adj₁.toComonad.δ.app X) ≫
        (comonadComparison adj₁ adj₂ α).app (adj₁.toComonad.obj X) ≫
          adj₂.toComonad.map ((comonadComparison adj₁ adj₂ α).app X) := by
  -- The unit of `adj₂` at `G (R₁ X)` factors through the mate and the inverse square.
  have hunit : adj₂.unit.app (G.obj (R₁.obj X)) =
      G.map (adj₁.unit.app (R₁.obj X)) ≫ (mateEquiv adj₁ adj₂ α.hom).app (L₁.obj (R₁.obj X)) ≫
        R₂.map (α.inv.app (R₁.obj X)) := by
    rw [← Category.assoc, unit_mateEquiv adj₁ adj₂ α.hom (R₁.obj X), Category.assoc,
      ← R₂.map_comp]
    simp
  have hunitNatural : (mateEquiv adj₁ adj₂ α.hom).app X ≫ adj₂.unit.app (R₂.obj (H.obj X)) =
      adj₂.unit.app (G.obj (R₁.obj X)) ≫ R₂.map (L₂.map ((mateEquiv adj₁ adj₂ α.hom).app X)) :=
    (adj₂.unit_naturality ((mateEquiv adj₁ adj₂ α.hom).app X)).symm
  have hαNatural : α.inv.app (R₁.obj X) ≫ L₂.map (G.map (adj₁.unit.app (R₁.obj X))) =
      H.map (L₁.map (adj₁.unit.app (R₁.obj X))) ≫
        α.inv.app (R₁.obj (L₁.obj (R₁.obj X))) :=
    (α.inv.naturality (adj₁.unit.app (R₁.obj X))).symm
  change (α.inv.app (R₁.obj X) ≫ L₂.map ((mateEquiv adj₁ adj₂ α.hom).app X)) ≫
      L₂.map (adj₂.unit.app (R₂.obj (H.obj X))) =
    H.map (L₁.map (adj₁.unit.app (R₁.obj X))) ≫
      (α.inv.app (R₁.obj (L₁.obj (R₁.obj X))) ≫
        L₂.map ((mateEquiv adj₁ adj₂ α.hom).app (L₁.obj (R₁.obj X)))) ≫
      L₂.map (R₂.map (α.inv.app (R₁.obj X) ≫ L₂.map ((mateEquiv adj₁ adj₂ α.hom).app X)))
  rw [Category.assoc, ← L₂.map_comp, hunitNatural, hunit]
  simp only [L₂.map_comp, R₂.map_comp, Category.assoc]
  rw [reassoc_of% hαNatural]

/-- For one adjunction `adj₁ : L₁ ⊣ R₁`, `G = 𝟭 A`, `H = 𝟭 B` and the identity square
`Iso.refl L₁ : 𝟭 A ⋙ L₁ ≅ L₁ ⋙ 𝟭 B`, every component of `comonadComparison adj₁ adj₁ (Iso.refl L₁)`
is the identity `𝟙 (L₁.obj (R₁.obj X))`. -/
@[simp]
theorem comonadComparison_id_app (X : B) :
    (comonadComparison (G := 𝟭 A) (H := 𝟭 B) adj₁ adj₁ (Iso.refl L₁)).app X =
      𝟙 (L₁.obj (R₁.obj X)) := by
  simp only [comonadComparison_app, Iso.refl_inv, NatTrans.id_app, mateEquiv_apply,
    NatTrans.comp_app, Functor.rightUnitor_inv_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, Iso.refl_hom, Functor.id_obj, Functor.comp_obj, Functor.id_map,
    Functor.comp_map, Category.id_comp, Category.comp_id, Functor.map_id, right_triangle_components]
  exact Category.id_comp _

end CategoryTheory.Adjunction
