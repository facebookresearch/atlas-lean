/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.RightDerivedCoefficientIsoAgreement

/-!
# Original coefficient squares in ordinary computing charts

A square of original coefficient transformations, whose horizontal maps are
original natural isomorphisms, gives the same square through the existing
coefficient complex charts and the ordinary derived coefficient charts.

The original square is the input. Its derived hom and inverse squares are
conclusions, using native coefficient functoriality and actual chart agreement.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

universe uC vC uD vD uι

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G H K : C ⥤ D} [F.Additive] [G.Additive] [H.Additive] [K.Additive]

/-- An original coefficient square is the same square of actual complex-chart homs. -/
@[reassoc]
theorem coefficientComplexIso_original_square_hom
    (e : F ≅ G) (e' : H ≅ K) (α : F ⟶ H) (β : G ⟶ K)
    (comm : e.hom ≫ β = α ≫ e'.hom)
    {ι : Type uι} {c : ComplexShape ι} (M : HomologicalComplex C c) :
    (coefficientComplexIso e M).hom ≫ (β.mapHomologicalComplex c).app M =
      (α.mapHomologicalComplex c).app M ≫ (coefficientComplexIso e' M).hom := by
  ext i
  change e.hom.app (M.X i) ≫ β.app (M.X i) =
    α.app (M.X i) ≫ e'.hom.app (M.X i)
  exact congrArg (fun γ => γ.app (M.X i)) comm

/-- The original square also determines the inverse coefficient-complex square. -/
@[reassoc]
theorem coefficientComplexIso_original_square_inv
    (e : F ≅ G) (e' : H ≅ K) (α : F ⟶ H) (β : G ⟶ K)
    (comm : e.hom ≫ β = α ≫ e'.hom)
    {ι : Type uι} {c : ComplexShape ι} (M : HomologicalComplex C c) :
    (coefficientComplexIso e M).inv ≫ (α.mapHomologicalComplex c).app M =
      (β.mapHomologicalComplex c).app M ≫ (coefficientComplexIso e' M).inv := by
  have hs := coefficientComplexIso_original_square_hom e e' α β comm M
  apply (cancel_epi (coefficientComplexIso e M).hom).mp
  calc
    _ = (α.mapHomologicalComplex c).app M := by
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    _ = ((α.mapHomologicalComplex c).app M ≫ (coefficientComplexIso e' M).hom) ≫
        (coefficientComplexIso e' M).inv := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = ((coefficientComplexIso e M).hom ≫ (β.mapHomologicalComplex c).app M) ≫
        (coefficientComplexIso e' M).inv :=
      congrArg (fun f => f ≫ (coefficientComplexIso e' M).inv) hs.symm
    _ = _ := Category.assoc _ _ _

/-- Native coefficient functoriality computes the original square through ordinary charts. -/
@[reassoc]
theorem rightDerivedCoefficientIso_original_square_hom
    (e : F ≅ G) (e' : H ≅ K) (α : F ⟶ H) (β : G ⟶ K)
    (comm : e.hom ≫ β = α ≫ e'.hom)
    {X : C} (I J : InjectiveResolution X) (p : ℕ) :
    (rightDerivedCoefficientIso e I p).hom ≫ (β.rightDerived p).app X =
      (α.rightDerived p).app X ≫ (rightDerivedCoefficientIso e' J p).hom := by
  rw [rightDerivedCoefficientIso_hom_eq_rightDerived_app,
    rightDerivedCoefficientIso_hom_eq_rightDerived_app]
  have h := congrArg (fun γ : F ⟶ K => γ.rightDerived p) comm
  have hX := congrArg (fun γ => γ.app X) h
  simpa only [NatTrans.rightDerived_comp, NatTrans.comp_app] using hX

/-- The inverse ordinary coefficient charts read back the same original square. -/
@[reassoc]
theorem rightDerivedCoefficientIso_original_square_inv
    (e : F ≅ G) (e' : H ≅ K) (α : F ⟶ H) (β : G ⟶ K)
    (comm : e.hom ≫ β = α ≫ e'.hom)
    {X : C} (I J : InjectiveResolution X) (p : ℕ) :
    (rightDerivedCoefficientIso e I p).inv ≫ (α.rightDerived p).app X =
      (β.rightDerived p).app X ≫ (rightDerivedCoefficientIso e' J p).inv := by
  have hs := rightDerivedCoefficientIso_original_square_hom e e' α β comm I J p
  apply (cancel_epi (rightDerivedCoefficientIso e I p).hom).mp
  calc
    _ = (α.rightDerived p).app X := by
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    _ = ((α.rightDerived p).app X ≫ (rightDerivedCoefficientIso e' J p).hom) ≫
        (rightDerivedCoefficientIso e' J p).inv := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = ((rightDerivedCoefficientIso e I p).hom ≫ (β.rightDerived p).app X) ≫
        (rightDerivedCoefficientIso e' J p).inv :=
      congrArg (fun f => f ≫ (rightDerivedCoefficientIso e' J p).inv) hs.symm
    _ = _ := Category.assoc _ _ _

/-- The original object map and original coefficient square give one ordinary chart path. -/
@[reassoc]
theorem rightDerivedCoefficientIso_original_square_map
    (e : F ≅ G) (e' : H ≅ K) (α : F ⟶ H) (β : G ⟶ K)
    (comm : e.hom ≫ β = α ≫ e'.hom)
    {X Y : C} (f : X ⟶ Y) (I J : InjectiveResolution Y) (p : ℕ) :
    (F.rightDerived p).map f ≫ (rightDerivedCoefficientIso e I p).hom ≫
        (β.rightDerived p).app Y =
      (α.rightDerived p).app X ≫ (H.rightDerived p).map f ≫
        (rightDerivedCoefficientIso e' J p).hom := by
  have hs := rightDerivedCoefficientIso_original_square_hom e e' α β comm I J p
  calc
    _ = (F.rightDerived p).map f ≫
        ((α.rightDerived p).app Y ≫ (rightDerivedCoefficientIso e' J p).hom) := by rw [hs]
    _ = ((F.rightDerived p).map f ≫ (α.rightDerived p).app Y) ≫
        (rightDerivedCoefficientIso e' J p).hom := (Category.assoc _ _ _).symm
    _ = ((α.rightDerived p).app X ≫ (H.rightDerived p).map f) ≫
        (rightDerivedCoefficientIso e' J p).hom :=
      congrArg (fun g => g ≫ (rightDerivedCoefficientIso e' J p).hom)
        ((α.rightDerived p).naturality f)
    _ = _ := Category.assoc _ _ _

/-- The coefficient-complex square remains the original square on homology. -/
@[reassoc]
theorem coefficientComplexIso_original_square_homology
    (e : F ≅ G) (e' : H ≅ K) (α : F ⟶ H) (β : G ⟶ K)
    (comm : e.hom ≫ β = α ≫ e'.hom)
    {ι : Type uι} {c : ComplexShape ι} (M : HomologicalComplex C c) (p : ι) :
    (HomologicalComplex.homologyFunctor D c p).map (coefficientComplexIso e M).hom ≫
        (HomologicalComplex.homologyFunctor D c p).map
          ((β.mapHomologicalComplex c).app M) =
      (HomologicalComplex.homologyFunctor D c p).map
          ((α.mapHomologicalComplex c).app M) ≫
        (HomologicalComplex.homologyFunctor D c p).map (coefficientComplexIso e' M).hom := by
  let T := HomologicalComplex.homologyFunctor D c p
  exact (T.map_comp _ _).symm.trans
    ((congrArg (fun f => T.map f)
      (coefficientComplexIso_original_square_hom e e' α β comm M)).trans (T.map_comp _ _))

end CategoryTheory.Functor
