/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.CopointedEndofunctor
public import MathlibExt.CategoryTheory.Monad.MixedDistributiveLaw

/-!
# Mixed distributive laws for invertibly copointed endofunctors

Let `D` be an invertibly copointed endofunctor of a category `C`, with counit isomorphism
`e = D.counitIso : D ≅ 𝟭 C`. For every endofunctor `F` of `C`, the interchange
`F e_X ≫ e⁻¹_{F X} : F (D X) ⟶ D (F X)` is a natural isomorphism, with inverse
`e_{F X} ≫ F e⁻¹_X`. The comonad `D.toComonad` has counit `e` and comultiplication with components
`e⁻¹_{D X} : D X ⟶ D (D X)`, and for every monad `T` on `C` the interchange of `T` is a mixed
distributive law of `T` over `D.toComonad`.
-/

@[expose] public section

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

namespace InvertiblyCopointedEndofunctor

/-- For an invertibly copointed endofunctor `D` with counit isomorphism `e = D.counitIso` and an
endofunctor `F`, the natural isomorphism `D ⋙ F ≅ F ⋙ D` whose component at `X` is
`F e_X ≫ e⁻¹_{F X} : F (D X) ⟶ D (F X)`, with inverse `e_{F X} ≫ F e⁻¹_X`. -/
def interchangeIso (D : InvertiblyCopointedEndofunctor C) (F : C ⥤ C) :
    D.toFunctor ⋙ F ≅ F ⋙ D.toFunctor :=
  NatIso.ofComponents (fun X ↦
    let eX : D.toFunctor.obj X ≅ X := D.counitIso.app X
    let eFX : D.toFunctor.obj (F.obj X) ≅ F.obj X := D.counitIso.app (F.obj X)
    F.mapIso eX ≪≫ eFX.symm) (by
    intro X Y f
    change F.map (D.toFunctor.map f) ≫
        (F.map (D.counitIso.hom.app Y) ≫ D.counitIso.inv.app (F.obj Y)) =
      (F.map (D.counitIso.hom.app X) ≫ D.counitIso.inv.app (F.obj X)) ≫
        D.toFunctor.map (F.map f)
    have h : D.toFunctor.map f ≫ D.counitIso.hom.app Y =
        D.counitIso.hom.app X ≫ f := D.counitIso.hom.naturality f
    have hi : F.map f ≫ D.counitIso.inv.app (F.obj Y) =
        D.counitIso.inv.app (F.obj X) ≫ D.toFunctor.map (F.map f) :=
      D.counitIso.inv.naturality (F.map f)
    rw [← Category.assoc, ← F.map_comp, h, F.map_comp, Category.assoc,
      hi, ← Category.assoc])

/-- The component of `D.interchangeIso F` at `X` is `F e_X ≫ e⁻¹_{F X}`, where
`e = D.counitIso`. -/
@[simp]
theorem interchangeIso_hom_app (D : InvertiblyCopointedEndofunctor C) (F : C ⥤ C) (X : C) :
    (D.interchangeIso F).hom.app X =
      F.map (D.counitIso.hom.app X) ≫ D.counitIso.inv.app (F.obj X) :=
  rfl

/-- The inverse of the component of `D.interchangeIso F` at `X` is `e_{F X} ≫ F e⁻¹_X`, where
`e = D.counitIso`. -/
@[simp]
theorem interchangeIso_inv_app (D : InvertiblyCopointedEndofunctor C) (F : C ⥤ C) (X : C) :
    (D.interchangeIso F).inv.app X =
      D.counitIso.hom.app (F.obj X) ≫ F.map (D.counitIso.inv.app X) :=
  rfl

/-- For an invertibly copointed endofunctor `D` with counit isomorphism `e = D.counitIso` and a
monad `T`, the mixed distributive law of `T` over `D.toComonad` whose natural transformation is
`(D.interchangeIso T.toFunctor).hom`, with components `T e_X ≫ e⁻¹_{T X} : T (D X) ⟶ D (T X)`. -/
def mixedDistributiveLaw (D : InvertiblyCopointedEndofunctor C) (T : Monad C) :
    MixedDistributiveLaw T D.toComonad where
  toNatTrans := (D.interchangeIso T.toFunctor).hom
  app_η X := by
    dsimp only [interchangeIso_hom_app, toComonad, Functor.comp_obj, Functor.id_obj]
    apply (cancel_mono (D.counitIso.hom.app (T.obj X))).1
    simp only [Category.assoc, Iso.inv_hom_id_app, Functor.id_obj, Category.comp_id]
    simpa only [Functor.id_obj, Functor.id_map] using
      (T.η.naturality (D.counitIso.hom.app X)).symm.trans
        (D.counitIso.hom.naturality (T.η.app X)).symm
  app_μ X := by
    dsimp only [interchangeIso_hom_app, toComonad, Functor.comp_obj, Functor.id_obj]
    simp only [Functor.map_comp, Category.assoc]
    have hcancel : T.map (D.counitIso.inv.app (T.obj X)) ≫
        T.map (D.counitIso.hom.app (T.obj X)) = 𝟙 (T.obj (T.obj X)) := by
      let e : D.toFunctor.obj (T.obj X) ≅ T.obj X := D.counitIso.app (T.obj X)
      exact (T.toFunctor.mapIso e).inv_hom_id
    have hinv : T.μ.app X ≫ D.counitIso.inv.app (T.obj X) =
        D.counitIso.inv.app (T.obj (T.obj X)) ≫ D.toFunctor.map (T.μ.app X) :=
      D.counitIso.inv.naturality (T.μ.app X)
    slice_rhs 2 3 => exact hcancel
    simp only [Category.id_comp]
    rw [← hinv, T.mu_naturality_assoc]
  app_ε X := by
    dsimp only [interchangeIso_hom_app, toComonad, Functor.comp_obj, Functor.id_obj]
    simp only [Category.assoc, Iso.inv_hom_id_app, Functor.id_obj, Category.comp_id]
  app_δ X := by
    dsimp only [interchangeIso_hom_app, toComonad, comultiplication, Functor.comp_obj,
      Functor.id_obj]
    simp only [Functor.map_comp, Category.assoc]
    have hcancel : T.map (D.counitIso.inv.app (D.toFunctor.obj X)) ≫
        T.map (D.counitIso.hom.app (D.toFunctor.obj X)) =
          𝟙 (T.obj (D.toFunctor.obj X)) := by
      let e : D.toFunctor.obj (D.toFunctor.obj X) ≅ D.toFunctor.obj X :=
        D.counitIso.app (D.toFunctor.obj X)
      exact (T.toFunctor.mapIso e).inv_hom_id
    have hi : T.map (D.counitIso.hom.app X) ≫ D.counitIso.inv.app (T.obj X) =
        D.counitIso.inv.app (T.obj (D.toFunctor.obj X)) ≫
          D.toFunctor.map (T.map (D.counitIso.hom.app X)) :=
      D.counitIso.inv.naturality (T.map (D.counitIso.hom.app X))
    slice_rhs 1 2 => exact hcancel
    simp only [Category.id_comp, ← Category.assoc]
    rw [← hi]
    simp only [Category.assoc]
    simpa only [Functor.id_obj, Functor.id_map, Category.assoc] using
      congrArg (fun f ↦ T.map (D.counitIso.hom.app X) ≫ f)
        (D.counitIso.inv.naturality (D.counitIso.inv.app (T.obj X)))

/-- The component of `D.mixedDistributiveLaw T` at `X` is `T e_X ≫ e⁻¹_{T X}`, where
`e = D.counitIso`. -/
@[simp]
theorem mixedDistributiveLaw_app (D : InvertiblyCopointedEndofunctor C) (T : Monad C) (X : C) :
    (D.mixedDistributiveLaw T).app X =
      T.map (D.counitIso.hom.app X) ≫ D.counitIso.inv.app (T.obj X) :=
  rfl

/-- The components `T e_X ≫ e⁻¹_{T X}` of `D.mixedDistributiveLaw T` are isomorphisms. -/
instance mixedDistributiveLaw_app_isIso (D : InvertiblyCopointedEndofunctor C) (T : Monad C)
    (X : C) : IsIso ((D.mixedDistributiveLaw T).app X) :=
  inferInstanceAs (IsIso ((D.interchangeIso T.toFunctor).hom.app X))

end InvertiblyCopointedEndofunctor

end CategoryTheory
