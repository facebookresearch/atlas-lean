/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.Opposite
public import MathlibExt.Algebra.Homology.DerivedCategory.MinusOppositeEquivalence
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.FullSubcategory
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Opposite bounded-below construction of left derived functors

For abelian `C,D`, additive `F : C ⥤ D`, and enough projectives in `C`, taking
opposites of `F.op.rightDerivedFunctorPlus` gives a left derived functor on
`(DerivedCategory.Plus Cᵒᵖ)ᵒᵖ`. This is the dual construction used by the public
bounded-above left derived functor in `LeftDerivedMinus`.

The counit is `Q ⋙ LF ⟶ mapComplex F ⋙ Q`. A bounded-above complex of
projectives reflects to a bounded-below complex of injectives, so its counit is invertible.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uC vC uD vD

namespace DerivedCategory.BoundedAboveDual

section MapComplex

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- For `F : C ⥤ D` preserving zero morphisms between categories with zero morphisms,
termwise application of `F.op` followed by passage to the opposite category. Additive `F`
between abelian categories is a special case. -/
def mapComplex : (CochainComplex.Plus Cᵒᵖ)ᵒᵖ ⥤ (CochainComplex.Plus Dᵒᵖ)ᵒᵖ :=
  haveI : F.op.PreservesZeroMorphisms := ⟨fun X Y => Quiver.Hom.unop_inj (by simp)⟩
  F.op.mapCochainComplexPlus.op

end MapComplex

variable (C : Type uC) [Category.{vC} C] [Abelian C] [HasDerivedCategory Cᵒᵖ]

/-- For abelian `C` with a chosen derived category of `Cᵒᵖ`, opposite bounded-below localization. -/
def Q : (CochainComplex.Plus Cᵒᵖ)ᵒᵖ ⥤ (DerivedCategory.Plus Cᵒᵖ)ᵒᵖ :=
  (DerivedCategory.Plus.Q (C := Cᵒᵖ)).op

instance localization : (Q C).IsLocalization (CochainComplex.Plus.quasiIso Cᵒᵖ).op := by
  dsimp only [Q]
  infer_instance

variable {C} {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory Dᵒᵖ] (F : C ⥤ D) [F.Additive]

variable [EnoughProjectives C]

/-- For additive `F : C ⥤ D` between abelian categories with enough projectives in `C`,
and chosen derived categories of `Cᵒᵖ,Dᵒᵖ`, the opposite of the bounded-below right derived
functor of `F.op`. -/
def leftDerived : (DerivedCategory.Plus Cᵒᵖ)ᵒᵖ ⥤ (DerivedCategory.Plus Dᵒᵖ)ᵒᵖ :=
  F.op.rightDerivedFunctorPlus.op

/-- For additive `F : C ⥤ D` between abelian categories with enough projectives in `C`,
and chosen derived categories of `Cᵒᵖ,Dᵒᵖ`, the opposite of the unit of
`F.op.rightDerivedFunctorPlus` is a counit for `leftDerived F`. -/
def counit : Q C ⋙ leftDerived F ⟶ mapComplex F ⋙ Q D :=
  NatTrans.op F.op.rightDerivedFunctorPlusUnit

instance leftDerived_isLeftDerived :
    (leftDerived F).IsLeftDerivedFunctor (counit F)
      (CochainComplex.Plus.quasiIso Cᵒᵖ).op := by
  let L := DerivedCategory.Plus.Q (C := Cᵒᵖ)
  let G := F.op.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q (C := Dᵒᵖ)
  let RF := F.op.rightDerivedFunctorPlus
  let U : G ⟶ L ⋙ RF := F.op.rightDerivedFunctorPlusUnit
  let α : L.op ⋙ RF.op ⟶ G.op := (Functor.opComp L RF).inv ≫ NatTrans.op U
  change Functor.IsLeftDerivedFunctor (L := L.op) (F := G.op) RF.op
    (counit F) (CochainComplex.Plus.quasiIso Cᵒᵖ).op
  have hα : α = counit F := by
    apply NatTrans.ext
    funext K
    change 𝟙 _ ≫ (counit F).app K = (counit F).app K
    exact Category.id_comp _
  rw [← hα]
  exact Functor.isLeftDerivedFunctor_op_of_isRightDerived (L := L) (F := G)
    RF U (CochainComplex.Plus.quasiIso Cᵒᵖ)

/-- For additive `F : C ⥤ D` between abelian categories with enough projectives in `C`,
and chosen derived categories of `Cᵒᵖ,Dᵒᵖ`, a bounded-above complex of projective terms
has an invertible dual counit. -/
theorem counit_isIso_of_projective (K : CochainComplex.Minus C)
    [∀ n : ℤ, Projective (K.obj.X n)] :
    IsIso ((counit F).app ((CochainComplex.minusOppositePlusEquivalence C).functor.obj K)) := by
  let P := unop ((CochainComplex.minusOppositePlusEquivalence C).functor.obj K)
  let hInjective : ∀ n : ℤ, Injective (P.obj.X n) := fun n => by
    change Injective (op (K.obj.X (-n)))
    infer_instance
  let J : CochainComplex (InjectiveObject Cᵒᵖ) ℤ :=
    HomologicalComplex.liftObjectProperty (isInjective Cᵒᵖ) P.obj hInjective
  obtain ⟨n, hn⟩ := P.property
  have hJ : J.IsStrictlyGE n := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff J (InjectiveObject.ι Cᵒᵖ)]
    change P.obj.IsStrictlyGE n
    exact hn
  let JP : CochainComplex.Plus (InjectiveObject Cᵒᵖ) := ⟨J, n, hJ⟩
  let I := (InjectiveObject.ι Cᵒᵖ).mapCochainComplexPlus.obj JP
  let e : I ≅ P := ObjectProperty.isoMk (CochainComplex.plus Cᵒᵖ) (Iso.refl _)
  let A := F.op.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q (C := Dᵒᵖ)
  let B := DerivedCategory.Plus.Q (C := Cᵒᵖ) ⋙ F.op.rightDerivedFunctorPlus
  let U : A ⟶ B := F.op.rightDerivedFunctorPlusUnit
  have hI : IsIso (U.app I) := by
    dsimp only [U, I]
    infer_instance
  have hP : U.app P = A.map e.inv ≫ U.app I ≫ B.map e.hom := by
    rw [← U.naturality e.hom, ← A.map_comp_assoc, e.inv_hom_id, A.map_id, Category.id_comp]
  have hUnit : IsIso (U.app P) := by
    rw [hP]
    infer_instance
  change IsIso ((U.app P).op)
  infer_instance

end DerivedCategory.BoundedAboveDual

end
