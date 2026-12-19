/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRowModelMaps
public import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Functorial models and splitting-choice comparisons

Split-cycle rows at each object of a diagram give a functor of canonical zero-differential
models. Natural transformations give model transformations. The model choices compare by natural
isomorphisms satisfying identity, symmetry and cocycle laws. After quotienting by homotopy, the
original diagram is naturally isomorphic to the model diagram.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w uA vA

namespace HomologicalComplex.SplitCycleRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}

section Choice

variable {K : HomologicalComplex C c} {eR eS eT : ι ≃ ι}
  (R : SplitCycleRows K eR) (S : SplitCycleRows K eS) (T : SplitCycleRows K eT)

/-- Two splitting choices on one complex give isomorphic zero-differential model complexes.

Source: derived here. -/
def modelChoiceIso :
    ((zeroDifferentialFunctor c).obj R.H) ≅ ((zeroDifferentialFunctor c).obj S.H) where
  hom := R.modelMap S (𝟙 K)
  inv := S.modelMap R (𝟙 K)
  hom_inv_id := by
    calc
      R.modelMap S (𝟙 K) ≫ S.modelMap R (𝟙 K) =
          R.modelMap R (𝟙 K ≫ 𝟙 K) := (R.modelMap_comp S R _ _).symm
      _ = 𝟙 _ := by rw [Category.id_comp, R.modelMap_id]
  inv_hom_id := by
    calc
      S.modelMap R (𝟙 K) ≫ R.modelMap S (𝟙 K) =
          S.modelMap S (𝟙 K ≫ 𝟙 K) := (S.modelMap_comp R S _ _).symm
      _ = 𝟙 _ := by rw [Category.id_comp, S.modelMap_id]

/-- The forward choice comparison is the first section followed by the second projection.

Source: derived here. -/
lemma modelChoiceIso_hom :
    (R.modelChoiceIso S).hom = R.homologySection ≫ S.homologyProjection := by
  change (R.homologySection ≫ 𝟙 K) ≫ S.homologyProjection = _
  rw [Category.comp_id]

/-- The inverse choice comparison is the second section followed by the first projection.

Source: derived here. -/
lemma modelChoiceIso_inv :
    (R.modelChoiceIso S).inv = S.homologySection ≫ R.homologyProjection := by
  change (S.homologySection ≫ 𝟙 K) ≫ R.homologyProjection = _
  rw [Category.comp_id]

/-- Comparing one splitting choice with itself gives the identity isomorphism.

Source: derived here. -/
lemma modelChoiceIso_self :
    R.modelChoiceIso R = Iso.refl (((zeroDifferentialFunctor c).obj R.H)) := by
  apply Iso.ext
  exact R.modelMap_id

/-- Reversing the splitting choices gives the inverse comparison.

Source: derived here. -/
lemma modelChoiceIso_symm : (R.modelChoiceIso S).symm = S.modelChoiceIso R := rfl

/-- Choice comparisons satisfy the three-choice cocycle law.

Source: derived here. -/
lemma modelChoiceIso_trans :
    (R.modelChoiceIso S).trans (S.modelChoiceIso T) = R.modelChoiceIso T := by
  apply Iso.ext
  change R.modelMap S (𝟙 K) ≫ S.modelMap T (𝟙 K) = R.modelMap T (𝟙 K)
  rw [← R.modelMap_comp S T, Category.id_comp]

end Choice

section Diagram

variable {A : Type uA} [Category.{vA} A]
  (J : A ⥤ HomologicalComplex C c)
  (e : ∀ X : A, ι ≃ ι) (R : ∀ X : A, SplitCycleRows (J.obj X) (e X))

/-- A diagram with split-cycle rows gives a functor of canonical zero-differential model complexes.

Source: derived here. -/
def modelFunctor : A ⥤ HomologicalComplex C c where
  obj X := ((zeroDifferentialFunctor c).obj (R X).H)
  map {X Y} f := (R X).modelMap (R Y) (J.map f)
  map_id X := by
    change (R X).modelMap (R X) (J.map (𝟙 X)) = _
    rw [J.map_id, (R X).modelMap_id]
  map_comp {X Y Z} f g := by
    change (R X).modelMap (R Z) (J.map (f ≫ g)) =
      (R X).modelMap (R Y) (J.map f) ≫ (R Y).modelMap (R Z) (J.map g)
    rw [J.map_comp, (R X).modelMap_comp (R Y) (R Z)]

/-- The model functor maps a diagram arrow by its split-row model readout.

Source: derived here. -/
lemma modelFunctor_map {X Y : A} (f : X ⟶ Y) :
    (modelFunctor J e R).map f = (R X).modelMap (R Y) (J.map f) := rfl

/-- An additive diagram has an additive model functor.

Source: derived here. -/
instance modelFunctor_additive [Preadditive A] [J.Additive] :
    (modelFunctor J e R).Additive where
  map_add {X Y} {f g} := by
    change (R X).modelMap (R Y) (J.map (f + g)) =
      (R X).modelMap (R Y) (J.map f) + (R X).modelMap (R Y) (J.map g)
    rw [J.map_add, modelMap_add]

variable {J}
  {J' J'' : A ⥤ HomologicalComplex C c}
  (e' : ∀ X : A, ι ≃ ι) (S : ∀ X : A, SplitCycleRows (J'.obj X) (e' X))
  (e'' : ∀ X : A, ι ≃ ι) (T : ∀ X : A, SplitCycleRows (J''.obj X) (e'' X))

/-- A natural transformation of diagrams gives a natural transformation of their model functors.

Source: derived here. -/
def modelNatTrans (α : J ⟶ J') : modelFunctor J e R ⟶ modelFunctor J' e' S where
  app X := (R X).modelMap (S X) (α.app X)
  naturality {X Y} f := by
    change (R X).modelMap (R Y) (J.map f) ≫ (R Y).modelMap (S Y) (α.app Y) =
      (R X).modelMap (S X) (α.app X) ≫ (S X).modelMap (S Y) (J'.map f)
    rw [← (R X).modelMap_comp (R Y) (S Y),
      ← (R X).modelMap_comp (S X) (S Y)]
    exact congrArg (fun a => (R X).modelMap (S Y) a) (α.naturality f)

/-- The component of a model transformation is the model readout of the given component map.

Source: derived here. -/
lemma modelNatTrans_app (α : J ⟶ J') (X : A) :
    (modelNatTrans e R e' S α).app X = (R X).modelMap (S X) (α.app X) := rfl

/-- The identity diagram transformation has identity model transformation.

Source: derived here. -/
lemma modelNatTrans_id :
    modelNatTrans e R e R (𝟙 J) = 𝟙 (modelFunctor J e R) := by
  apply NatTrans.ext
  funext X
  exact (R X).modelMap_id

/-- Model transformations preserve composition.

Source: derived here. -/
lemma modelNatTrans_comp (α : J ⟶ J') (β : J' ⟶ J'') :
    modelNatTrans e R e'' T (α ≫ β) =
      modelNatTrans e R e' S α ≫ modelNatTrans e' S e'' T β := by
  apply NatTrans.ext
  funext X
  exact (R X).modelMap_comp (S X) (T X) (α.app X) (β.app X)

/-- Model transformations are equal exactly when their components are pointwise homotopic.

Source: derived here. -/
lemma modelNatTrans_eq_iff_pointwise_homotopy (α β : J ⟶ J') :
    modelNatTrans e R e' S α = modelNatTrans e R e' S β ↔
      ∀ X : A, Nonempty (Homotopy (α.app X) (β.app X)) := by
  constructor
  · intro h X
    exact ((R X).modelMap_eq_iff_nonempty_homotopy (S X) _ _).mp
      (congrArg (fun a => a.app X) h)
  · intro h
    apply NatTrans.ext
    funext X
    exact ((R X).modelMap_eq_iff_nonempty_homotopy (S X) _ _).mpr (h X)

end Diagram

section QuotientDiagram

variable {A : Type uA} [Category.{vA} A]
  (J : A ⥤ HomologicalComplex C c)
  (e : ∀ X : A, ι ≃ ι) (R : ∀ X : A, SplitCycleRows (J.obj X) (e X))

/-- After the homotopy-category quotient, the diagram is naturally isomorphic to its model functor.

Source: derived here. -/
def quotientModelNatIso :
    J ⋙ HomotopyCategory.quotient C c ≅
      modelFunctor J e R ⋙ HomotopyCategory.quotient C c :=
  NatIso.ofComponents (fun X => HomotopyCategory.isoOfHomotopyEquiv (R X).homotopyEquiv)
    (by
      intro X Y f
      let Q := HomotopyCategory.quotient C c
      change Q.map (J.map f) ≫ Q.map (R Y).homologyProjection =
        Q.map (R X).homologyProjection ≫ Q.map ((R X).modelMap (R Y) (J.map f))
      rw [← Q.map_comp, ← Q.map_comp]
      exact HomotopyCategory.eq_of_homotopy _ _
        ((R X).projectionModelMapHomotopy (R Y) (J.map f)))

/-- The forward quotient comparison component is the quotient image of the homology projection.

Source: derived here. -/
lemma quotientModelNatIso_hom_app (X : A) :
    (quotientModelNatIso J e R).hom.app X =
      (HomotopyCategory.quotient C c).map (R X).homologyProjection := rfl

/-- The inverse quotient comparison component is the quotient image of the homology section.

Source: derived here. -/
lemma quotientModelNatIso_inv_app (X : A) :
    (quotientModelNatIso J e R).inv.app X =
      (HomotopyCategory.quotient C c).map (R X).homologySection := rfl

variable (e' : ∀ X : A, ι ≃ ι) (S : ∀ X : A, SplitCycleRows (J.obj X) (e' X))

/-- Two row families on one diagram give a natural isomorphism of model functors.

Source: derived here. -/
def modelChoiceNatIso : modelFunctor J e R ≅ modelFunctor J e' S :=
  NatIso.ofComponents (fun X => (R X).modelChoiceIso (S X)) (by
    intro X Y f
    change (R X).modelMap (R Y) (J.map f) ≫ (R Y).modelMap (S Y) (𝟙 (J.obj Y)) =
      (R X).modelMap (S X) (𝟙 (J.obj X)) ≫ (S X).modelMap (S Y) (J.map f)
    rw [← (R X).modelMap_comp (R Y) (S Y),
      ← (R X).modelMap_comp (S X) (S Y), Category.comp_id, Category.id_comp])

/-- The choice comparison component is the model readout of the identity at that diagram object.

Source: derived here. -/
lemma modelChoiceNatIso_hom_app (X : A) :
    (modelChoiceNatIso J e R e' S).hom.app X = ((R X).modelChoiceIso (S X)).hom := rfl

/-- The self-comparison of a row family is the identity natural isomorphism.

Source: derived here. -/
lemma modelChoiceNatIso_self :
    modelChoiceNatIso J e R e R = Iso.refl (modelFunctor J e R) := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  exact (R X).modelMap_id

/-- Reversing row-family choices gives the inverse natural comparison.

Source: derived here. -/
lemma modelChoiceNatIso_symm :
    (modelChoiceNatIso J e R e' S).symm = modelChoiceNatIso J e' S e R := by
  apply Iso.ext
  ext X
  rfl

variable (e'' : ∀ X : A, ι ≃ ι) (T : ∀ X : A, SplitCycleRows (J.obj X) (e'' X))

/-- Row-family choice comparisons satisfy the cocycle law.

Source: derived here. -/
lemma modelChoiceNatIso_trans :
    (modelChoiceNatIso J e R e' S).trans (modelChoiceNatIso J e' S e'' T) =
      modelChoiceNatIso J e R e'' T := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  change (R X).modelMap (S X) (𝟙 (J.obj X)) ≫
    (S X).modelMap (T X) (𝟙 (J.obj X)) = (R X).modelMap (T X) (𝟙 (J.obj X))
  rw [← (R X).modelMap_comp (S X) (T X), Category.id_comp]

/-- The quotient projection and a row-family choice comparison compose to the direct quotient
projection.

Source: derived here. -/
lemma quotientModelNatIso_choice :
    (quotientModelNatIso J e R).hom ≫
        Functor.whiskerRight (modelChoiceNatIso J e R e' S).hom
          (HomotopyCategory.quotient C c) = (quotientModelNatIso J e' S).hom := by
  ext X
  let Q := HomotopyCategory.quotient C c
  change Q.map (R X).homologyProjection ≫
    Q.map ((R X).modelMap (S X) (𝟙 (J.obj X))) = Q.map (S X).homologyProjection
  rw [← Q.map_comp]
  let h := ((R X).projectionModelMapHomotopy (S X) (𝟙 (J.obj X))).symm
  exact HomotopyCategory.eq_of_homotopy _ _
    (h.trans (Homotopy.ofEq (by rw [Category.id_comp])))

end QuotientDiagram

end HomologicalComplex.SplitCycleRows
