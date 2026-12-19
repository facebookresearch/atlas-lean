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
# Functorial actual split-row models and their homotopy-category comparison

A diagram with supplied actual split rows has a strict zero-differential
model functor. Its projection is natural in the native homotopy category,
using the proved original homotopies. Different supplied splittings give
actual model isomorphisms with composition and choice naturality. The
original diagram and its maps are retained throughout.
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

/-- For two actual split rows R,S of the same original K, their actual
zero-differential models are isomorphic. The forward and inverse maps are
the model readouts of id_K in the two orders. Both inverse identities are
earned from modelMap composition and its identity law. -/
def modelChoiceIso : zeroDifferentialModel R.H c ≅ zeroDifferentialModel S.H c where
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

/-- For actual rows R,S of K, the forward choice map is precisely R's
original section followed by S's original projection. This formula retains
the supplied splittings and has no expected choice isomorphism as input. -/
lemma modelChoiceIso_hom :
    (R.modelChoiceIso S).hom = R.homologySection ≫ S.homologyProjection := by
  change (R.homologySection ≫ 𝟙 K) ≫ S.homologyProjection = _
  rw [Category.comp_id]

/-- For actual rows R,S of K, the inverse choice map uses S's original
section and R's original projection, with the order reversed. -/
lemma modelChoiceIso_inv :
    (R.modelChoiceIso S).inv = S.homologySection ≫ R.homologyProjection := by
  change (S.homologySection ≫ 𝟙 K) ≫ R.homologyProjection = _
  rw [Category.comp_id]

/-- Comparing a supplied split row R of K to itself gives the actual
identity of its model. This follows from the stored section-projection law. -/
lemma modelChoiceIso_self : R.modelChoiceIso R = Iso.refl (zeroDifferentialModel R.H c) := by
  apply Iso.ext
  exact R.modelMap_id

/-- For actual rows R,S of K, reversing the choice comparison reverses
the two original model-map formulas. -/
lemma modelChoiceIso_symm : (R.modelChoiceIso S).symm = S.modelChoiceIso R := rfl

/-- For three actual split rows R,S,T of the same K, comparison through S
equals the direct comparison R→T. The intermediate original projector is
removed by the proved modelMap composition law, not by a coherence premise. -/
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

/-- Let J be an actual diagram of complexes in an abelian C, with actual
split rows R_X and index permutations e_X for each object X of A. Its model
functor has objects zeroDifferentialModel(R_X.H) and maps the original J(f)
through the supplied sections and projections. Composition is proved. -/
def modelFunctor : A ⥤ HomologicalComplex C c where
  obj X := zeroDifferentialModel (R X).H c
  map {X Y} f := (R X).modelMap (R Y) (J.map f)
  map_id X := by
    change (R X).modelMap (R X) (J.map (𝟙 X)) = _
    rw [J.map_id, (R X).modelMap_id]
  map_comp {X Y Z} f g := by
    change (R X).modelMap (R Z) (J.map (f ≫ g)) =
      (R X).modelMap (R Y) (J.map f) ≫ (R Y).modelMap (R Z) (J.map g)
    rw [J.map_comp, (R X).modelMap_comp (R Y) (R Z)]

/-- For the actual diagram J,R and f : X ⟶ Y in A, the model functor
uses exactly the original chain map J(f) and the supplied model readout. -/
lemma modelFunctor_map {X Y : A} (f : X ⟶ Y) :
    (modelFunctor J e R).map f = (R X).modelMap (R Y) (J.map f) := rfl

/-- If the original parameter category A is preadditive and J is additive,
the actual model functor is additive. The new maps are the native additive
readouts of the original maps, so no additive-outcome hypothesis is supplied. -/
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

/-- For an arbitrary actual natural transformation α : J ⟶ J', the two
supplied row families R,S give a natural transformation of their strict
model functors. Its component is the original α_X read by R_X and S_X;
naturality follows from α's original square and modelMap composition. -/
def modelNatTrans (α : J ⟶ J') : modelFunctor J e R ⟶ modelFunctor J' e' S where
  app X := (R X).modelMap (S X) (α.app X)
  naturality {X Y} f := by
    change (R X).modelMap (R Y) (J.map f) ≫ (R Y).modelMap (S Y) (α.app Y) =
      (R X).modelMap (S X) (α.app X) ≫ (S X).modelMap (S Y) (J'.map f)
    rw [← (R X).modelMap_comp (R Y) (S Y),
      ← (R X).modelMap_comp (S X) (S Y)]
    exact congrArg (fun a => (R X).modelMap (S Y) a) (α.naturality f)

/-- For an actual α : J ⟶ J' and object X, the model transformation's
component is precisely the supplied split-row readout of α_X. -/
lemma modelNatTrans_app (α : J ⟶ J') (X : A) :
    (modelNatTrans e R e' S α).app X = (R X).modelMap (S X) (α.app X) := rfl

/-- The identity transformation of an actual diagram J reads as the
identity transformation of its supplied model functor. -/
lemma modelNatTrans_id :
    modelNatTrans e R e R (𝟙 J) = 𝟙 (modelFunctor J e R) := by
  apply NatTrans.ext
  funext X
  exact (R X).modelMap_id

/-- For actual transformations α : J ⟶ J' and β : J' ⟶ J'', and supplied
row families R,S,T, the model transformation of α≫β is the composite of
the two actual model transformations. No invertibility of α or β is used. -/
lemma modelNatTrans_comp (α : J ⟶ J') (β : J' ⟶ J'') :
    modelNatTrans e R e'' T (α ≫ β) =
      modelNatTrans e R e' S α ≫ modelNatTrans e' S e'' T β := by
  apply NatTrans.ext
  funext X
  exact (R X).modelMap_comp (S X) (T X) (α.app X) (β.app X)

/-- For actual transformations α,β : J ⟶ J', equality of their model
transformations is equivalent to a native homotopy between α_X and β_X
at every original object X. This is pointwise homotopy, without asserting
a stronger homotopy structure on the whole diagram. -/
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

/-- For the actual diagram J with supplied split rows R, the original
diagram and its strict model functor are naturally isomorphic after the
native homotopy-category quotient. Each component is the native image of
R_X's constructed HomotopyEquiv. Its square is earned by the actual
projection homotopy, rather than supplied as a premise. -/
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

/-- At object X of the actual diagram J, the quotient comparison's hom
is the native quotient of the original split homology projection of R_X. -/
lemma quotientModelNatIso_hom_app (X : A) :
    (quotientModelNatIso J e R).hom.app X =
      (HomotopyCategory.quotient C c).map (R X).homologyProjection := rfl

/-- At the same original X, the inverse quotient comparison is the native
quotient of the supplied split homology section. -/
lemma quotientModelNatIso_inv_app (X : A) :
    (quotientModelNatIso J e R).inv.app X =
      (HomotopyCategory.quotient C c).map (R X).homologySection := rfl

variable (e' : ∀ X : A, ι ≃ ι) (S : ∀ X : A, SplitCycleRows (J.obj X) (e' X))

/-- Two supplied actual row families R,S on the same J give an actual
natural isomorphism of their strict model functors. Its pointwise choice
map uses the original identity of J(X); naturality is proved using strict
modelMap composition on the original J(f). -/
def modelChoiceNatIso : modelFunctor J e R ≅ modelFunctor J e' S :=
  NatIso.ofComponents (fun X => (R X).modelChoiceIso (S X)) (by
    intro X Y f
    change (R X).modelMap (R Y) (J.map f) ≫ (R Y).modelMap (S Y) (𝟙 (J.obj Y)) =
      (R X).modelMap (S X) (𝟙 (J.obj X)) ≫ (S X).modelMap (S Y) (J.map f)
    rw [← (R X).modelMap_comp (R Y) (S Y),
      ← (R X).modelMap_comp (S X) (S Y), Category.comp_id, Category.id_comp])

/-- The choice comparison at an original object X of J uses exactly the
two given pointwise split rows. No fresh choice of a splitting is made. -/
lemma modelChoiceNatIso_hom_app (X : A) :
    (modelChoiceNatIso J e R e' S).hom.app X = ((R X).modelChoiceIso (S X)).hom := rfl

/-- For an actual diagram J and its supplied row family R, comparing the
family with itself is the actual identity natural isomorphism of its
strict model functor. This uses the pointwise modelMap identity law. -/
lemma modelChoiceNatIso_self :
    modelChoiceNatIso J e R e R = Iso.refl (modelFunctor J e R) := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  exact (R X).modelMap_id

/-- For two supplied actual row families R,S on J, reversing the choice
comparison swaps the original pointwise model maps, so it equals the
comparison from S back to R. -/
lemma modelChoiceNatIso_symm :
    (modelChoiceNatIso J e R e' S).symm = modelChoiceNatIso J e' S e R := by
  apply Iso.ext
  ext X
  rfl

variable (e'' : ∀ X : A, ι ≃ ι) (T : ∀ X : A, SplitCycleRows (J.obj X) (e'' X))

/-- For three actual row families R,S,T on the same original diagram J,
comparison through S equals direct comparison from R to T. This is an
equality of natural isomorphisms earned from the original pointwise maps. -/
lemma modelChoiceNatIso_trans :
    (modelChoiceNatIso J e R e' S).trans (modelChoiceNatIso J e' S e'' T) =
      modelChoiceNatIso J e R e'' T := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  change (R X).modelMap (S X) (𝟙 (J.obj X)) ≫
    (S X).modelMap (T X) (𝟙 (J.obj X)) = (R X).modelMap (T X) (𝟙 (J.obj X))
  rw [← (R X).modelMap_comp (S X) (T X), Category.id_comp]

/-- For actual J and supplied row families R,S, the original quotient
projection through R followed by the actual choice map equals the direct
quotient projection through S. The original projection homotopy earns
this compatibility; no naturality or choice square is a premise. -/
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
