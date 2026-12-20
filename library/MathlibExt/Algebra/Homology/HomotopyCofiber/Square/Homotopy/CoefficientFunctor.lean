/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Transformations

/-!
# Coefficient functors on original filled-arrow diagrams

The native map of homotopies gives the coefficient functor on filled arrows.
An original coefficient transformation is natural in this category because
it is natural on the degree-changing correction as well as on both maps.
The native comparison of actual cofibers then gives the coefficient natural
isomorphism for every specified diagram of filled arrows.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD w uI vI

namespace HomologicalComplex.CofiberSquare.HomotopyArrow

open CategoryTheory homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]

/-- The original native coefficient maps form the functor on filled arrows. -/
def coefficientFunctor (F : C ⥤ D) [F.Additive] : HomotopyArrow C c ⥤ HomotopyArrow D c where
  obj X := of ((F.mapHomologicalComplex c).map X.hom)
  map s := s.mapCoefficients F
  map_id := by
    intro X
    exact HomotopySquare.mapCoefficients_id F
  map_comp := by
    intro X Y Z s t
    exact HomotopySquare.mapCoefficients_comp s t F

/-- The coefficient functor retains the native image of the original arrow map. -/
@[simp]
lemma coefficientFunctor_obj_hom (F : C ⥤ D) [F.Additive] (X : HomotopyArrow C c) :
    ((coefficientFunctor F).obj X).hom = (F.mapHomologicalComplex c).map X.hom := rfl

/-- The coefficient functor retains the native image of the original filled square. -/
@[simp]
lemma coefficientFunctor_map (F : C ⥤ D) [F.Additive]
    {X Y : HomotopyArrow C c} (s : X ⟶ Y) :
    (coefficientFunctor F).map s = s.mapCoefficients F := rfl

variable {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

/-- An original coefficient transformation gives its native zero-filled square at each arrow. -/
def coefficientNatTrans (σ : F ⟶ G) : coefficientFunctor F ⟶ coefficientFunctor G where
  app X := HomotopySquare.ofComm
    ((NatTrans.mapHomologicalComplex σ c).app X.source)
    ((NatTrans.mapHomologicalComplex σ c).app X.target)
    ((NatTrans.mapHomologicalComplex σ c).naturality X.hom)
  naturality := by
    intro X Y s
    apply HomotopySquare.ext
    · change (F.mapHomologicalComplex c).map s.left ≫
          (NatTrans.mapHomologicalComplex σ c).app Y.source =
        (NatTrans.mapHomologicalComplex σ c).app X.source ≫
          (G.mapHomologicalComplex c).map s.left
      exact (NatTrans.mapHomologicalComplex σ c).naturality s.left
    · change (F.mapHomologicalComplex c).map s.right ≫
          (NatTrans.mapHomologicalComplex σ c).app Y.target =
        (NatTrans.mapHomologicalComplex σ c).app X.target ≫
          (G.mapHomologicalComplex c).map s.right
      exact (NatTrans.mapHomologicalComplex σ c).naturality s.right
    · intro i j
      simp only [coefficientFunctor, HomotopySquare.comp_hom,
        HomotopySquare.mapCoefficients_hom, HomotopySquare.ofComm_hom,
        comp_zero, zero_comp, add_zero, zero_add]
      exact σ.naturality (s.homotopy.hom i j)

/-- The coefficient-transformation component retains the native source-complex transformation. -/
@[simp]
lemma coefficientNatTrans_app_left (σ : F ⟶ G) (X : HomotopyArrow C c) :
    ((coefficientNatTrans σ).app X).left =
      (NatTrans.mapHomologicalComplex σ c).app X.source := rfl

/-- The coefficient-transformation component retains the native target-complex transformation. -/
@[simp]
lemma coefficientNatTrans_app_right (σ : F ⟶ G) (X : HomotopyArrow C c) :
    ((coefficientNatTrans σ).app X).right =
      (NatTrans.mapHomologicalComplex σ c).app X.target := rfl

/-- The original identity coefficient transformation retains the filled-arrow identity. -/
lemma coefficientNatTrans_id : coefficientNatTrans (𝟙 F) = 𝟙 (coefficientFunctor F) := by
  apply NatTrans.ext
  funext X
  apply HomotopySquare.ext
  · apply HomologicalComplex.hom_ext
    intro i
    rfl
  · apply HomologicalComplex.hom_ext
    intro i
    rfl
  · intro i j
    simp only [coefficientNatTrans, HomotopySquare.ofComm_hom, HomotopySquare.id_hom]

/-- The original composition of coefficient transformations retains filled-arrow composition. -/
lemma coefficientNatTrans_comp (σ : F ⟶ G) (τ : G ⟶ H) :
    coefficientNatTrans (σ ≫ τ) = coefficientNatTrans σ ≫ coefficientNatTrans τ := by
  apply NatTrans.ext
  funext X
  apply HomotopySquare.ext
  · apply HomologicalComplex.hom_ext
    intro i
    rfl
  · apply HomologicalComplex.hom_ext
    intro i
    rfl
  · intro i j
    simp only [coefficientNatTrans, HomotopySquare.comp_hom,
      HomotopySquare.ofComm_hom, zero_comp, comp_zero, add_zero]

attribute [local instance] CofiberSquare.mappedCofiberData

variable {I : Type uI} [Category.{vI} I] (J : I ⥤ HomotopyArrow C c)
  [∀ X, HasHomotopyCofiber (J.obj X).hom]

/-- The native actual-cofiber comparisons give the coefficient natural isomorphism of the diagram. -/
def coefficientNatIso (F : C ⥤ D) [F.Additive] :
    cofiberFunctor J ⋙ F.mapHomologicalComplex c ≅
      cofiberFunctor (J ⋙ coefficientFunctor F) :=
  NatIso.ofComponents (fun X => mapHomologicalComplexObjIso (J.obj X).hom F) (by
    intro X Y f
    exact HomotopySquare.map_coefficients (J.map f) F)

/-- The original native cofiber comparison is the component of the natural isomorphism. -/
lemma coefficientNatIso_hom_app (F : C ⥤ D) [F.Additive] (X : I) :
    (coefficientNatIso J F).hom.app X = (mapHomologicalComplexObjIso (J.obj X).hom F).hom := rfl

/-- The original inverse native cofiber comparison is retained at each object. -/
lemma coefficientNatIso_inv_app (F : C ⥤ D) [F.Additive] (X : I) :
    (coefficientNatIso J F).inv.app X = (mapHomologicalComplexObjIso (J.obj X).hom F).inv := rfl

/-- Every original diagram map retains its actual coefficient-comparison square. -/
lemma coefficientNatIso_naturality (F : C ⥤ D) [F.Additive] {X Y : I} (f : X ⟶ Y) :
    (F.mapHomologicalComplex c).map ((J.map f).map) ≫ (coefficientNatIso J F).hom.app Y =
      (coefficientNatIso J F).hom.app X ≫ ((J.map f).mapCoefficients F).map :=
  HomotopySquare.map_coefficients (J.map f) F

/-- The original mapped cofiber inclusion is retained by the diagram comparison. -/
lemma coefficientNatIso_inr (F : C ⥤ D) [F.Additive] (X : I) :
    (F.mapHomologicalComplex c).map (inr (J.obj X).hom) ≫
        (coefficientNatIso J F).hom.app X =
      inr ((J ⋙ coefficientFunctor F).obj X).hom :=
  inr_mapHomologicalComplexObjIso_hom (φ := (J.obj X).hom) F

end HomologicalComplex.CofiberSquare.HomotopyArrow
