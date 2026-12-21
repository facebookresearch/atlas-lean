/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerivedResolutionCoefficientCoherence

/-!
# Coefficient maps along injective-resolution chains

A coefficient transformation and a cochain lift between injective resolutions
have a common cochain map. Its composition law records the interchange between
coefficients and resolution lifts. The augmentation square gives the canonical
cycle-valued unit square, and hence its ordinary degree-zero homology square.

In every ordinary degree, two consecutive coefficient/lift operations are
computed by the composite of these actual cochain maps. No assertion that a
chosen complex computes the derived functor is an additional hypothesis.
-/

@[expose] public noncomputable section

namespace CategoryTheory.InjectiveResolution

open Limits

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The common cochain map obtained from coefficients and a resolution lift. -/
def coefficientCochainMap {X Y : C}
    (P : InjectiveResolution X) (Q : InjectiveResolution Y)
    (φ : P.cocomplex ⟶ Q.cocomplex) (α : F ⟶ G) :
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex ⟶
      (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj Q.cocomplex :=
  (α.mapHomologicalComplex (ComplexShape.up ℕ)).app P.cocomplex ≫
    (G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ

@[simp]
theorem coefficientCochainMap_f {X Y : C}
    (P : InjectiveResolution X) (Q : InjectiveResolution Y)
    (φ : P.cocomplex ⟶ Q.cocomplex) (α : F ⟶ G) (i : ℕ) :
    (coefficientCochainMap P Q φ α).f i =
      α.app (P.cocomplex.X i) ≫ G.map (φ.f i) := rfl

/-- The other order of coefficients and the lift has the same cochain map. -/
theorem coefficientCochainMap_eq_lift_coefficient {X Y : C}
    (P : InjectiveResolution X) (Q : InjectiveResolution Y)
    (φ : P.cocomplex ⟶ Q.cocomplex) (α : F ⟶ G) :
    coefficientCochainMap P Q φ α =
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ ≫
        (α.mapHomologicalComplex (ComplexShape.up ℕ)).app Q.cocomplex :=
  (coefficient_lift_square P Q φ α).symm

@[simp]
theorem coefficientCochainMap_id_lift {X : C}
    (P : InjectiveResolution X) (α : F ⟶ G) :
    coefficientCochainMap P P (𝟙 P.cocomplex) α =
      (α.mapHomologicalComplex (ComplexShape.up ℕ)).app P.cocomplex := by
  unfold coefficientCochainMap
  rw [Functor.map_id, Category.comp_id]

@[simp]
theorem coefficientCochainMap_id_coefficient {X Y : C}
    (P : InjectiveResolution X) (Q : InjectiveResolution Y)
    (φ : P.cocomplex ⟶ Q.cocomplex) :
    coefficientCochainMap P Q φ (𝟙 F) =
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ := by
  ext i
  change (𝟙 (F.obj (P.cocomplex.X i))) ≫ F.map (φ.f i) = F.map (φ.f i)
  exact Category.id_comp _

@[simp]
theorem coefficientCochainMap_zero {X Y : C}
    (P : InjectiveResolution X) (Q : InjectiveResolution Y)
    (φ : P.cocomplex ⟶ Q.cocomplex) :
    coefficientCochainMap P Q φ (0 : F ⟶ G) = 0 := by
  ext i
  change (0 : F.obj (P.cocomplex.X i) ⟶ G.obj (P.cocomplex.X i)) ≫
      G.map (φ.f i) = 0
  simp

/-- Addition of coefficient maps is visible before passing to homology. -/
theorem coefficientCochainMap_add {X Y : C}
    (P : InjectiveResolution X) (Q : InjectiveResolution Y)
    (φ : P.cocomplex ⟶ Q.cocomplex) (α β : F ⟶ G) :
    coefficientCochainMap P Q φ (α + β) =
      coefficientCochainMap P Q φ α + coefficientCochainMap P Q φ β := by
  ext i
  change (α.app (P.cocomplex.X i) + β.app (P.cocomplex.X i)) ≫ G.map (φ.f i) =
    α.app (P.cocomplex.X i) ≫ G.map (φ.f i) +
      β.app (P.cocomplex.X i) ≫ G.map (φ.f i)
  exact Preadditive.add_comp _ _ _

/-- Consecutive coefficient/lift operations obey the interchange law. -/
theorem coefficientCochainMap_comp {X Y Z : C}
    (P : InjectiveResolution X) (Q : InjectiveResolution Y)
    (R : InjectiveResolution Z)
    (φ : P.cocomplex ⟶ Q.cocomplex) (ψ : Q.cocomplex ⟶ R.cocomplex)
    {H : C ⥤ D} [H.Additive] (α : F ⟶ G) (β : G ⟶ H) :
    coefficientCochainMap P R (φ ≫ ψ) (α ≫ β) =
      coefficientCochainMap P Q φ α ≫ coefficientCochainMap Q R ψ β := by
  let aP := (α.mapHomologicalComplex (ComplexShape.up ℕ)).app P.cocomplex
  let bP := (β.mapHomologicalComplex (ComplexShape.up ℕ)).app P.cocomplex
  let bQ := (β.mapHomologicalComplex (ComplexShape.up ℕ)).app Q.cocomplex
  let gφ := (G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ
  let hφ := (H.mapHomologicalComplex (ComplexShape.up ℕ)).map φ
  let hψ := (H.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ
  have hcoef : ((α ≫ β).mapHomologicalComplex (ComplexShape.up ℕ)).app P.cocomplex =
      aP ≫ bP := by
    ext i
    rfl
  have hβ : gφ ≫ bQ = bP ≫ hφ :=
    (β.mapHomologicalComplex (ComplexShape.up ℕ)).naturality φ
  simp only [coefficientCochainMap]
  rw [hcoef, Functor.map_comp]
  change (aP ≫ bP) ≫ (hφ ≫ hψ) = (aP ≫ gφ) ≫ (bQ ≫ hψ)
  calc
    (aP ≫ bP) ≫ (hφ ≫ hψ) = aP ≫ ((bP ≫ hφ) ≫ hψ) := by
      simp only [Category.assoc]
    _ = aP ≫ ((gφ ≫ bQ) ≫ hψ) :=
      congrArg (fun t => aP ≫ (t ≫ hψ)) hβ.symm
    _ = (aP ≫ gφ) ≫ (bQ ≫ hψ) := by
      simp only [Category.assoc]

/-- Applying an additive target functor retains the actual coefficient/lift map. -/
theorem coefficientCochainMap_postcompose {X Y : C}
    (P : InjectiveResolution X) (Q : InjectiveResolution Y)
    (φ : P.cocomplex ⟶ Q.cocomplex) (α : F ⟶ G)
    {E : Type uE} [Category.{vE} E] [Abelian E]
    (T : D ⥤ E) [T.Additive] :
    (T.mapHomologicalComplex (ComplexShape.up ℕ)).map
        (coefficientCochainMap P Q φ α) =
      coefficientCochainMap P Q φ (Functor.whiskerRight α T) := by
  ext i
  change T.map (α.app (P.cocomplex.X i) ≫ G.map (φ.f i)) =
    T.map (α.app (P.cocomplex.X i)) ≫ T.map (G.map (φ.f i))
  exact T.map_comp _ _

/-- The augmentation square determines the joint coefficient/lift cycle unit. -/
@[reassoc]
theorem coefficientCochainMap_unit_cycles {X Y : C} (f : X ⟶ Y)
    (P : InjectiveResolution X) (Q : InjectiveResolution Y)
    (φ : P.cocomplex ⟶ Q.cocomplex)
    (comm : P.ι.f 0 ≫ φ.f 0 = f ≫ Q.ι.f 0) (α : F ⟶ G) :
    α.app X ≫ G.map f ≫ Q.toRightDerivedZero' G =
      P.toRightDerivedZero' F ≫
        HomologicalComplex.cyclesMap (coefficientCochainMap P Q φ α) 0 := by
  let KF := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex
  let KG := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj Q.cocomplex
  let a := coefficientCochainMap P Q φ α
  have hP : P.toRightDerivedZero' F ≫ KF.iCycles 0 = F.map (P.ι.f 0) :=
    P.toRightDerivedZero'_comp_iCycles F
  have hQ : Q.toRightDerivedZero' G ≫ KG.iCycles 0 = G.map (Q.ι.f 0) :=
    Q.toRightDerivedZero'_comp_iCycles G
  have hα : F.map (P.ι.f 0) ≫ α.app (P.cocomplex.X 0) =
      α.app X ≫ G.map (P.ι.f 0) := α.naturality (P.ι.f 0)
  have hcycles : HomologicalComplex.cyclesMap a 0 ≫ KG.iCycles 0 =
      KF.iCycles 0 ≫ a.f 0 := HomologicalComplex.cyclesMap_i a 0
  apply (cancel_mono (KG.iCycles 0)).mp
  change (α.app X ≫ G.map f ≫ Q.toRightDerivedZero' G) ≫ KG.iCycles 0 =
    (P.toRightDerivedZero' F ≫ HomologicalComplex.cyclesMap a 0) ≫ KG.iCycles 0
  calc
    (α.app X ≫ G.map f ≫ Q.toRightDerivedZero' G) ≫ KG.iCycles 0 =
        α.app X ≫ G.map f ≫ (Q.toRightDerivedZero' G ≫ KG.iCycles 0) := by
      simp only [Category.assoc]
    _ = α.app X ≫ G.map f ≫ G.map (Q.ι.f 0) := by rw [hQ]
    _ = α.app X ≫ G.map (f ≫ Q.ι.f 0) := by rw [G.map_comp]
    _ = α.app X ≫ G.map (P.ι.f 0 ≫ φ.f 0) := by rw [comm]
    _ = α.app X ≫ G.map (P.ι.f 0) ≫ G.map (φ.f 0) := by rw [G.map_comp]
    _ = (α.app X ≫ G.map (P.ι.f 0)) ≫ G.map (φ.f 0) :=
      (Category.assoc _ _ _).symm
    _ = (F.map (P.ι.f 0) ≫ α.app (P.cocomplex.X 0)) ≫ G.map (φ.f 0) :=
      congrArg (fun t => t ≫ G.map (φ.f 0)) hα.symm
    _ = ((P.toRightDerivedZero' F ≫ KF.iCycles 0) ≫
        α.app (P.cocomplex.X 0)) ≫ G.map (φ.f 0) := by rw [hP]
    _ = P.toRightDerivedZero' F ≫ (KF.iCycles 0 ≫ a.f 0) := by
      change ((P.toRightDerivedZero' F ≫ KF.iCycles 0) ≫
        α.app (P.cocomplex.X 0)) ≫ G.map (φ.f 0) =
          P.toRightDerivedZero' F ≫
            (KF.iCycles 0 ≫ (α.app (P.cocomplex.X 0) ≫ G.map (φ.f 0)))
      simp only [Category.assoc]
    _ = P.toRightDerivedZero' F ≫
        (HomologicalComplex.cyclesMap a 0 ≫ KG.iCycles 0) := by rw [hcycles]
    _ = (P.toRightDerivedZero' F ≫ HomologicalComplex.cyclesMap a 0) ≫ KG.iCycles 0 :=
      (Category.assoc _ _ _).symm

/-- Passing the joint unit square to homology introduces no model-agreement premise. -/
@[reassoc]
theorem coefficientCochainMap_unit_homology {X Y : C} (f : X ⟶ Y)
    (P : InjectiveResolution X) (Q : InjectiveResolution Y)
    (φ : P.cocomplex ⟶ Q.cocomplex)
    (comm : P.ι.f 0 ≫ φ.f 0 = f ≫ Q.ι.f 0) (α : F ⟶ G) :
    α.app X ≫ G.map f ≫ Q.toRightDerivedZero' G ≫
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj Q.cocomplex).homologyπ 0 =
      P.toRightDerivedZero' F ≫
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex).homologyπ 0 ≫
          (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0).map
            (coefficientCochainMap P Q φ α) := by
  let KG := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj Q.cocomplex
  let a := coefficientCochainMap P Q φ α
  have hunit := coefficientCochainMap_unit_cycles f P Q φ comm α
  have hπ := (HomologicalComplex.homologyπ_naturality a 0).symm
  calc
    _ = (α.app X ≫ G.map f ≫ Q.toRightDerivedZero' G) ≫ KG.homologyπ 0 := by
      simp only [Category.assoc]
    _ = (P.toRightDerivedZero' F ≫ HomologicalComplex.cyclesMap a 0) ≫
        KG.homologyπ 0 := congrArg (fun t => t ≫ KG.homologyπ 0) hunit
    _ = P.toRightDerivedZero' F ≫
        (HomologicalComplex.cyclesMap a 0 ≫ KG.homologyπ 0) := Category.assoc _ _ _
    _ = _ := by rw [hπ]

variable [HasInjectiveResolutions C]

/-- The joint cochain unit square computes the canonical ordinary unit itself. -/
@[reassoc]
theorem coefficientCochainMap_canonical_unit_model {X Y : C} (f : X ⟶ Y)
    (P : InjectiveResolution X) (Q : InjectiveResolution Y)
    (φ : P.cocomplex ⟶ Q.cocomplex)
    (comm : P.ι.f 0 ≫ φ.f 0 = f ≫ Q.ι.f 0) (α : F ⟶ G) :
    α.app X ≫ G.map f ≫ G.toRightDerivedZero.app Y ≫
        (Q.isoRightDerivedObj G 0).hom =
      F.toRightDerivedZero.app X ≫ (P.isoRightDerivedObj F 0).hom ≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0).map
          (coefficientCochainMap P Q φ α) := by
  have hP := P.toRightDerivedZero_app_comp_model_hom F
  have hQ := Q.toRightDerivedZero_app_comp_model_hom G
  calc
    _ = α.app X ≫ G.map f ≫
        (Q.toRightDerivedZero' G ≫
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj Q.cocomplex).homologyπ 0) := by
      rw [hQ]
    _ = P.toRightDerivedZero' F ≫
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex).homologyπ 0 ≫
          (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0).map
            (coefficientCochainMap P Q φ α) :=
      coefficientCochainMap_unit_homology f P Q φ comm α
    _ = _ := by
      simpa only [Category.assoc] using
        (congrArg (fun t => t ≫
          (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0).map
            (coefficientCochainMap P Q φ α)) hP.symm)

/-- Two consecutive coefficient/lift operations have their actual composite model. -/
@[reassoc]
theorem rightDerived_two_step_coefficient_model {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : InjectiveResolution X) (Q : InjectiveResolution Y) (R : InjectiveResolution Z)
    (φ : P.cocomplex ⟶ Q.cocomplex) (ψ : Q.cocomplex ⟶ R.cocomplex)
    (commφ : P.ι.f 0 ≫ φ.f 0 = f ≫ Q.ι.f 0)
    (commψ : Q.ι.f 0 ≫ ψ.f 0 = g ≫ R.ι.f 0)
    {H : C ⥤ D} [H.Additive] (α : F ⟶ G) (β : G ⟶ H) (n : ℕ) :
    ((F.rightDerived n).map f ≫ (α.rightDerived n).app Y) ≫
        ((G.rightDerived n).map g ≫ (β.rightDerived n).app Z) ≫
          (R.isoRightDerivedObj H n).hom =
      (P.isoRightDerivedObj F n).hom ≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map
          (coefficientCochainMap P Q φ α ≫ coefficientCochainMap Q R ψ β) := by
  let T := HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n
  let eF := P.isoRightDerivedObj F n
  let eG := Q.isoRightDerivedObj G n
  let eH := R.isoRightDerivedObj H n
  let a₁ := (F.rightDerived n).map f ≫ (α.rightDerived n).app Y
  let a₂ := (G.rightDerived n).map g ≫ (β.rightDerived n).app Z
  let m₁ := coefficientCochainMap P Q φ α
  let m₂ := coefficientCochainMap Q R ψ β
  have h₁ : a₁ ≫ eG.hom = eF.hom ≫ T.map m₁ := by
    simpa only [a₁, eF, eG, T, m₁, coefficientCochainMap, Category.assoc] using
      (rightDerived_map_coefficient_comp_model_hom f P Q φ commφ α n)
  have h₂ : a₂ ≫ eH.hom = eG.hom ≫ T.map m₂ := by
    simpa only [a₂, eG, eH, T, m₂, coefficientCochainMap, Category.assoc] using
      (rightDerived_map_coefficient_comp_model_hom g Q R ψ commψ β n)
  change a₁ ≫ a₂ ≫ eH.hom = eF.hom ≫ T.map (m₁ ≫ m₂)
  calc
    a₁ ≫ a₂ ≫ eH.hom = a₁ ≫ (eG.hom ≫ T.map m₂) := by rw [h₂]
    _ = (a₁ ≫ eG.hom) ≫ T.map m₂ := (Category.assoc _ _ _).symm
    _ = (eF.hom ≫ T.map m₁) ≫ T.map m₂ := by rw [h₁]
    _ = eF.hom ≫ (T.map m₁ ≫ T.map m₂) := Category.assoc _ _ _
    _ = eF.hom ≫ T.map (m₁ ≫ m₂) := by rw [T.map_comp]

/-- The two-step model can be read as one coefficient transformation and one lift. -/
@[reassoc]
theorem rightDerived_two_step_coefficient_composite {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : InjectiveResolution X) (Q : InjectiveResolution Y) (R : InjectiveResolution Z)
    (φ : P.cocomplex ⟶ Q.cocomplex) (ψ : Q.cocomplex ⟶ R.cocomplex)
    (commφ : P.ι.f 0 ≫ φ.f 0 = f ≫ Q.ι.f 0)
    (commψ : Q.ι.f 0 ≫ ψ.f 0 = g ≫ R.ι.f 0)
    {H : C ⥤ D} [H.Additive] (α : F ⟶ G) (β : G ⟶ H) (n : ℕ) :
    ((F.rightDerived n).map f ≫ (α.rightDerived n).app Y) ≫
        ((G.rightDerived n).map g ≫ (β.rightDerived n).app Z) ≫
          (R.isoRightDerivedObj H n).hom =
      (P.isoRightDerivedObj F n).hom ≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map
          (coefficientCochainMap P R (φ ≫ ψ) (α ≫ β)) := by
  rw [coefficientCochainMap_comp P Q R φ ψ α β]
  exact rightDerived_two_step_coefficient_model f g P Q R φ ψ commφ commψ α β n

end CategoryTheory.InjectiveResolution
