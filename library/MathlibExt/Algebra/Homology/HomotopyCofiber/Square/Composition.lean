/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Functor

/-!
# Identity and composition of cofiber coefficients

Native identity and composition isomorphisms for mapped complexes identify
the coefficient arrows. Their all-shape square maps retain the canonical
cofiber comparison, including its source and target coordinates.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD uE vE w

namespace HomologicalComplex.CofiberSquare

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
variable {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
variable {K L : HomologicalComplex C c} (φ : K ⟶ L) [HasHomotopyCofiber φ]

attribute [local instance] mappedCofiberData

/-- The native identity comparison of mapped complexes. -/
def identityComplexIso :
    (𝟭 C).mapHomologicalComplex c ≅ 𝟭 (HomologicalComplex C c) :=
  Functor.mapHomologicalComplexIdIso c

/-- Identity coefficients have the original arrow as their canonical target. -/
def identityArrowIso : Arrow.mk (((𝟭 C).mapHomologicalComplex c).map φ) ≅ Arrow.mk φ :=
  Arrow.isoMk ((identityComplexIso (C := C) (c := c)).app K)
    ((identityComplexIso (C := C) (c := c)).app L)
    ((identityComplexIso (C := C) (c := c)).hom.naturality φ).symm

/-- The identity arrow comparison gives its actual native cofiber map. -/
def identityMap : mappedCofiber (𝟭 C) φ ⟶ homotopyCofiber φ :=
  mapSquare (((𝟭 C).mapHomologicalComplex c).map φ) φ (identityArrowIso φ).hom

/-- The identity coefficient chart retains the native identity-complex comparison. -/
theorem coefficient_identity :
    (coefficientIso (𝟭 C) φ).hom ≫ identityMap φ =
      (identityComplexIso (C := C) (c := c)).hom.app (homotopyCofiber φ) := by
  apply homotopyCofiber.mappedCofiber_hom_ext (H := 𝟭 C) (φ := φ)
  · intro i j hji
    change (𝟭 C).map (homotopyCofiber.inlX φ i j hji) ≫
        (coefficientIso (𝟭 C) φ).hom.f j ≫ (identityMap φ).f j = _
    rw [← Category.assoc, coefficientIso_inlX]
    dsimp only [identityMap]
    rw [inlX_mapSquare]
    change (𝟙 (K.X i)) ≫ homotopyCofiber.inlX φ i j hji =
      homotopyCofiber.inlX φ i j hji ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  · intro j
    change (𝟭 C).map (homotopyCofiber.inrX φ j) ≫
        (coefficientIso (𝟭 C) φ).hom.f j ≫ (identityMap φ).f j = _
    rw [← Category.assoc, coefficientIso_inrX]
    dsimp only [identityMap]
    rw [inrX_mapSquare]
    change (𝟙 (L.X j)) ≫ homotopyCofiber.inrX φ j =
      homotopyCofiber.inrX φ j ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
variable {E : Type uE} [Category.{vE} E] [Preadditive E]
variable (H : C ⥤ D) [H.Additive] (J : D ⥤ E) [J.Additive]

/-- The actual native complex comparison for two successive coefficient functors. -/
def compositionComplexIso :
    H.mapHomologicalComplex c ⋙ J.mapHomologicalComplex c ≅
      (H ⋙ J).mapHomologicalComplex c :=
  Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ J)) c

/-- The native composition comparison has identity components on the mapped objects. -/
@[simp] theorem compositionComplexIso_hom_f (M : HomologicalComplex C c) (j : ι) :
    ((compositionComplexIso H J).hom.app M).f j =
      𝟙 (J.obj (H.obj (M.X j))) := rfl

/-- Its inverse has the same identity component. -/
@[simp] theorem compositionComplexIso_inv_f (M : HomologicalComplex C c) (j : ι) :
    ((compositionComplexIso H J).inv.app M).f j =
      𝟙 (J.obj (H.obj (M.X j))) := rfl

/-- The composition comparison gives the actual isomorphism of coefficient arrows. -/
def compositionArrowIso :
    Arrow.mk ((J.mapHomologicalComplex c).map ((H.mapHomologicalComplex c).map φ)) ≅
      Arrow.mk (((H ⋙ J).mapHomologicalComplex c).map φ) :=
  Arrow.isoMk ((compositionComplexIso H J).app K) ((compositionComplexIso H J).app L)
    ((compositionComplexIso H J).hom.naturality φ).symm

/-- The native cofiber after two successive additive coefficient functors. -/
abbrev twiceMappedCofiber : HomologicalComplex E c :=
  mappedCofiber J ((H.mapHomologicalComplex c).map φ)

/-- The actual composition-arrow square compares the two native mapped cofibers. -/
def compositionMap : twiceMappedCofiber φ H J ⟶ mappedCofiber (H ⋙ J) φ :=
  mapSquare ((J.mapHomologicalComplex c).map ((H.mapHomologicalComplex c).map φ))
    (((H ⋙ J).mapHomologicalComplex c).map φ) (compositionArrowIso φ H J).hom

/-- The two native coefficient charts give their successive comparison map. -/
def twiceCoefficientMap :
    (J.mapHomologicalComplex c).obj ((H.mapHomologicalComplex c).obj (homotopyCofiber φ)) ⟶
      twiceMappedCofiber φ H J :=
  (J.mapHomologicalComplex c).map (coefficientIso H φ).hom ≫
    (coefficientIso J ((H.mapHomologicalComplex c).map φ)).hom

/-- Successive coefficient charts commute with the actual composition-arrow comparison. -/
theorem coefficient_composition :
    twiceCoefficientMap φ H J ≫ compositionMap φ H J =
      (compositionComplexIso H J).hom.app (homotopyCofiber φ) ≫
        (coefficientIso (H ⋙ J) φ).hom := by
  apply (cancel_epi ((compositionComplexIso H J).inv.app (homotopyCofiber φ))).1
  apply homotopyCofiber.mappedCofiber_hom_ext (H := H ⋙ J) (φ := φ)
  · intro i j hji
    change J.map (H.map (homotopyCofiber.inlX φ i j hji)) ≫
        (𝟙 _ ≫ ((J.map ((coefficientIso H φ).hom.f j) ≫
          (coefficientIso J ((H.mapHomologicalComplex c).map φ)).hom.f j) ≫
            (compositionMap φ H J).f j)) =
      J.map (H.map (homotopyCofiber.inlX φ i j hji)) ≫
        (𝟙 _ ≫ (𝟙 _ ≫ (coefficientIso (H ⋙ J) φ).hom.f j))
    simp only [Category.id_comp, Category.assoc]
    calc
      _ = J.map (H.map (homotopyCofiber.inlX φ i j hji) ≫
          (coefficientIso H φ).hom.f j) ≫
          (coefficientIso J ((H.mapHomologicalComplex c).map φ)).hom.f j ≫
          (compositionMap φ H J).f j := by simp only [J.map_comp, Category.assoc]
      _ = J.map (mappedInlX H φ i j hji) ≫
          (coefficientIso J ((H.mapHomologicalComplex c).map φ)).hom.f j ≫
          (compositionMap φ H J).f j :=
        congrArg (fun z => J.map z ≫
          (coefficientIso J ((H.mapHomologicalComplex c).map φ)).hom.f j ≫
          (compositionMap φ H J).f j) (coefficientIso_inlX φ H i j hji)
      _ = mappedInlX J ((H.mapHomologicalComplex c).map φ) i j hji ≫
          (compositionMap φ H J).f j := by rw [coefficientIso_inlX]
      _ = mappedInlX (H ⋙ J) φ i j hji := by
        dsimp only [compositionMap]
        rw [inlX_mapSquare]
        change (𝟙 (J.obj (H.obj (K.X i)))) ≫ mappedInlX (H ⋙ J) φ i j hji = _
        exact Category.id_comp _
      _ = _ := (coefficientIso_inlX φ (H ⋙ J) i j hji).symm
  · intro j
    change J.map (H.map (homotopyCofiber.inrX φ j)) ≫
        (𝟙 _ ≫ ((J.map ((coefficientIso H φ).hom.f j) ≫
          (coefficientIso J ((H.mapHomologicalComplex c).map φ)).hom.f j) ≫
            (compositionMap φ H J).f j)) =
      J.map (H.map (homotopyCofiber.inrX φ j)) ≫
        (𝟙 _ ≫ (𝟙 _ ≫ (coefficientIso (H ⋙ J) φ).hom.f j))
    simp only [Category.id_comp, Category.assoc]
    calc
      _ = J.map (H.map (homotopyCofiber.inrX φ j) ≫ (coefficientIso H φ).hom.f j) ≫
          (coefficientIso J ((H.mapHomologicalComplex c).map φ)).hom.f j ≫
          (compositionMap φ H J).f j := by simp only [J.map_comp, Category.assoc]
      _ = J.map (mappedInrX H φ j) ≫
          (coefficientIso J ((H.mapHomologicalComplex c).map φ)).hom.f j ≫
          (compositionMap φ H J).f j :=
        congrArg (fun z => J.map z ≫
          (coefficientIso J ((H.mapHomologicalComplex c).map φ)).hom.f j ≫
          (compositionMap φ H J).f j) (coefficientIso_inrX φ H j)
      _ = mappedInrX J ((H.mapHomologicalComplex c).map φ) j ≫
          (compositionMap φ H J).f j := by rw [coefficientIso_inrX]
      _ = mappedInrX (H ⋙ J) φ j := by
        dsimp only [compositionMap]
        rw [inrX_mapSquare]
        change (𝟙 (J.obj (H.obj (L.X j)))) ≫ mappedInrX (H ⋙ J) φ j = _
        exact Category.id_comp _
      _ = _ := (coefficientIso_inrX φ (H ⋙ J) j).symm

end HomologicalComplex.CofiberSquare
