/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Coefficients

/-!
# Natural transformations of cofiber coefficients

A natural transformation between additive coefficient functors gives an
actual square of mapped arrows. Its cofiber map commutes with the native
coefficient charts and with every original arrow square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD w

namespace HomologicalComplex.CofiberSquare

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D]
variable {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
variable {H J U : C ⥤ D} [H.Additive] [J.Additive] [U.Additive]
variable (σ : H ⟶ J)
variable {K L K' L' : HomologicalComplex C c}
variable (φ : K ⟶ L) (ψ : K' ⟶ L')
variable [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]

attribute [local instance] mappedCofiberData

/-- The native mapped natural transformation gives the square of coefficient arrows. -/
def coefficientSquare :
    Arrow.mk ((H.mapHomologicalComplex c).map φ) ⟶
      Arrow.mk ((J.mapHomologicalComplex c).map φ) :=
  ((Functor.mapArrowFunctor (HomologicalComplex C c) (HomologicalComplex D c)).map
    (NatTrans.mapHomologicalComplex σ c)).app (Arrow.mk φ)

/-- The source endpoint is the native component on the original source complex. -/
@[simp] theorem coefficientSquare_left :
    (coefficientSquare σ φ).left = (NatTrans.mapHomologicalComplex σ c).app K := rfl

/-- The target endpoint is the native component on the original target complex. -/
@[simp] theorem coefficientSquare_right :
    (coefficientSquare σ φ).right = (NatTrans.mapHomologicalComplex σ c).app L := rfl

/-- The coefficient square induces its all-shape cofiber map. -/
def transformationMap : mappedCofiber H φ ⟶ mappedCofiber J φ :=
  mapSquare ((H.mapHomologicalComplex c).map φ)
    ((J.mapHomologicalComplex c).map φ) (coefficientSquare σ φ)

/-- The shifted source coordinate retains the coefficient transformation component. -/
@[reassoc] theorem mappedInlX_transformationMap (i j : ι) (hji : c.Rel j i) :
    mappedInlX H φ i j hji ≫ (transformationMap σ φ).f j =
      σ.app (K.X i) ≫ mappedInlX J φ i j hji :=
  inlX_mapSquare ((H.mapHomologicalComplex c).map φ)
    ((J.mapHomologicalComplex c).map φ) (coefficientSquare σ φ) i j hji

/-- The target coordinate retains that same native transformation. -/
@[reassoc] theorem mappedInrX_transformationMap (j : ι) :
    mappedInrX H φ j ≫ (transformationMap σ φ).f j =
      σ.app (L.X j) ≫ mappedInrX J φ j :=
  inrX_mapSquare ((H.mapHomologicalComplex c).map φ)
    ((J.mapHomologicalComplex c).map φ) (coefficientSquare σ φ) j

/-- Coefficient transformations commute with the native coefficient charts. -/
@[reassoc] theorem coefficient_transformation :
    (NatTrans.mapHomologicalComplex σ c).app (homotopyCofiber φ) ≫
        (coefficientIso J φ).hom =
      (coefficientIso H φ).hom ≫ transformationMap σ φ := by
  apply homotopyCofiber.mappedCofiber_hom_ext (H := H) (φ := φ)
  · intro i j hji
    change H.map (homotopyCofiber.inlX φ i j hji) ≫
        σ.app ((homotopyCofiber φ).X j) ≫ (coefficientIso J φ).hom.f j =
      H.map (homotopyCofiber.inlX φ i j hji) ≫
        (coefficientIso H φ).hom.f j ≫ (transformationMap σ φ).f j
    calc
      _ = (H.map (homotopyCofiber.inlX φ i j hji) ≫
          σ.app ((homotopyCofiber φ).X j)) ≫ (coefficientIso J φ).hom.f j :=
        (Category.assoc _ _ _).symm
      _ = (σ.app (K.X i) ≫ J.map (homotopyCofiber.inlX φ i j hji)) ≫
          (coefficientIso J φ).hom.f j :=
        congrArg (fun z => z ≫ (coefficientIso J φ).hom.f j)
          (σ.naturality (homotopyCofiber.inlX φ i j hji))
      _ = σ.app (K.X i) ≫ mappedInlX J φ i j hji := by
        rw [Category.assoc, coefficientIso_inlX]
      _ = mappedInlX H φ i j hji ≫ (transformationMap σ φ).f j :=
        (mappedInlX_transformationMap σ φ i j hji).symm
      _ = (H.map (homotopyCofiber.inlX φ i j hji) ≫
          (coefficientIso H φ).hom.f j) ≫ (transformationMap σ φ).f j :=
        congrArg (fun z => z ≫ (transformationMap σ φ).f j)
          (coefficientIso_inlX φ H i j hji).symm
      _ = _ := Category.assoc _ _ _
  · intro j
    change H.map (homotopyCofiber.inrX φ j) ≫
        σ.app ((homotopyCofiber φ).X j) ≫ (coefficientIso J φ).hom.f j =
      H.map (homotopyCofiber.inrX φ j) ≫
        (coefficientIso H φ).hom.f j ≫ (transformationMap σ φ).f j
    calc
      _ = (H.map (homotopyCofiber.inrX φ j) ≫
          σ.app ((homotopyCofiber φ).X j)) ≫ (coefficientIso J φ).hom.f j :=
        (Category.assoc _ _ _).symm
      _ = (σ.app (L.X j) ≫ J.map (homotopyCofiber.inrX φ j)) ≫
          (coefficientIso J φ).hom.f j :=
        congrArg (fun z => z ≫ (coefficientIso J φ).hom.f j)
          (σ.naturality (homotopyCofiber.inrX φ j))
      _ = σ.app (L.X j) ≫ mappedInrX J φ j := by
        rw [Category.assoc, coefficientIso_inrX]
      _ = mappedInrX H φ j ≫ (transformationMap σ φ).f j :=
        (mappedInrX_transformationMap σ φ j).symm
      _ = (H.map (homotopyCofiber.inrX φ j) ≫
          (coefficientIso H φ).hom.f j) ≫ (transformationMap σ φ).f j :=
        congrArg (fun z => z ≫ (transformationMap σ φ).f j)
          (coefficientIso_inrX φ H j).symm
      _ = _ := Category.assoc _ _ _

/-- The coefficient transformation is natural in every original arrow square. -/
@[reassoc] theorem transformationMap_naturality (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    mappedSquare H φ ψ a ≫ transformationMap σ ψ =
      transformationMap σ φ ≫ mappedSquare J φ ψ a := by
  unfold mappedSquare transformationMap
  rw [← mapSquare_comp, ← mapSquare_comp]
  congr 1
  apply Arrow.hom_ext
  · change (H.mapHomologicalComplex c).map a.left ≫
        (NatTrans.mapHomologicalComplex σ c).app K' =
      (NatTrans.mapHomologicalComplex σ c).app K ≫
        (J.mapHomologicalComplex c).map a.left
    exact (NatTrans.mapHomologicalComplex σ c).naturality a.left
  · change (H.mapHomologicalComplex c).map a.right ≫
        (NatTrans.mapHomologicalComplex σ c).app L' =
      (NatTrans.mapHomologicalComplex σ c).app L ≫
        (J.mapHomologicalComplex c).map a.right
    exact (NatTrans.mapHomologicalComplex σ c).naturality a.right

/-- Identity coefficient transformations give identity arrow squares. -/
@[simp] theorem coefficientSquare_id :
    coefficientSquare (𝟙 H) φ = 𝟙 (Arrow.mk ((H.mapHomologicalComplex c).map φ)) := by
  apply Arrow.hom_ext
  · change (NatTrans.mapHomologicalComplex (𝟙 H) c).app K = 𝟙 _
    rw [NatTrans.mapHomologicalComplex_id]
    rfl
  · change (NatTrans.mapHomologicalComplex (𝟙 H) c).app L = 𝟙 _
    rw [NatTrans.mapHomologicalComplex_id]
    rfl

/-- Composition of coefficient transformations gives composition of their squares. -/
@[simp] theorem coefficientSquare_comp (τ : J ⟶ U) :
    coefficientSquare (σ ≫ τ) φ = coefficientSquare σ φ ≫ coefficientSquare τ φ := by
  apply Arrow.hom_ext
  · change (NatTrans.mapHomologicalComplex (σ ≫ τ) c).app K =
      (NatTrans.mapHomologicalComplex σ c).app K ≫
        (NatTrans.mapHomologicalComplex τ c).app K
    rw [NatTrans.mapHomologicalComplex_comp]
    rfl
  · change (NatTrans.mapHomologicalComplex (σ ≫ τ) c).app L =
      (NatTrans.mapHomologicalComplex σ c).app L ≫
        (NatTrans.mapHomologicalComplex τ c).app L
    rw [NatTrans.mapHomologicalComplex_comp]
    rfl

/-- Identity coefficient transformations give identity cofiber maps. -/
@[simp] theorem transformationMap_id : transformationMap (𝟙 H) φ = 𝟙 _ := by
  unfold transformationMap
  rw [coefficientSquare_id, mapSquare_id]

/-- Composition is retained by the actual coefficient-transformation cofiber maps. -/
@[reassoc] theorem transformationMap_comp (τ : J ⟶ U) :
    transformationMap (σ ≫ τ) φ = transformationMap σ φ ≫ transformationMap τ φ := by
  unfold transformationMap
  rw [coefficientSquare_comp, mapSquare_comp]

/-- The inverse coefficient charts retain the same transformation characteristic. -/
@[reassoc] theorem coefficient_transformation_inv :
    transformationMap σ φ ≫ (coefficientIso J φ).inv =
      (coefficientIso H φ).inv ≫
        (NatTrans.mapHomologicalComplex σ c).app (homotopyCofiber φ) := by
  apply (cancel_epi (coefficientIso H φ).hom).1
  rw [← Category.assoc, ← coefficient_transformation σ φ, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- Addition of coefficient transformations is retained by their native arrow squares. -/
@[simp] theorem coefficientSquare_add (τ : H ⟶ J) :
    coefficientSquare (σ + τ) φ = coefficientSquare σ φ + coefficientSquare τ φ := by
  apply Arrow.hom_ext
  · ext i
    rfl
  · ext i
    rfl

/-- The zero coefficient transformation gives the zero arrow square. -/
@[simp] theorem coefficientSquare_zero :
    coefficientSquare (0 : H ⟶ J) φ = 0 := by
  apply Arrow.hom_ext
  · ext i
    rfl
  · ext i
    rfl

/-- Addition of coefficient transformations is retained by the cofiber maps. -/
@[reassoc] theorem transformationMap_add (τ : H ⟶ J) :
    transformationMap (σ + τ) φ = transformationMap σ φ + transformationMap τ φ := by
  unfold transformationMap
  rw [coefficientSquare_add, mapSquare_add]

/-- The zero coefficient transformation gives the zero cofiber map. -/
@[simp] theorem transformationMap_zero : transformationMap (0 : H ⟶ J) φ = 0 := by
  unfold transformationMap
  rw [coefficientSquare_zero, mapSquare_zero]

/-- The fixed-arrow coefficient-transformation map is additive. -/
def transformationMapAddHom :
    (H ⟶ J) →+ (mappedCofiber H φ ⟶ mappedCofiber J φ) where
  toFun τ := transformationMap τ φ
  map_zero' := transformationMap_zero (H := H) (J := J) φ
  map_add' a b := transformationMap_add a φ b

/-- Integer coefficients of natural transformations retain their original value. -/
@[reassoc] theorem transformationMap_zsmul (n : ℤ) :
    transformationMap (n • σ) φ = n • transformationMap σ φ := by
  exact map_zsmul (transformationMapAddHom (H := H) (J := J) φ) _ _

end HomologicalComplex.CofiberSquare
