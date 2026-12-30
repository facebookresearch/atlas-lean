/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The actual homotopy limit of an inverse cochain-complex tower

For A : ℕᵒᵖ ⥤ CochainComplex C ℤ, use the existing sequential product
and signed difference D_A. The homotopy limit is the native mapping cone
of D_A shifted by -1. Strict tower morphisms give actual maps of these
complexes through the native cone map of their difference squares.
The product-difference engine is reused without a derived-limit claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [hasBiproducts : HasBinaryBiproducts C]
  [HasCountableProducts (CochainComplex C ℤ)]

/-- Package the existing difference as an actual arrow of cochain complexes. -/
def sequentialDifferenceArrow (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    Arrow (CochainComplex C ℤ) := Arrow.mk (sequentialDifference A)

/-- A strict tower map induces its actual commuting difference square. -/
def sequentialDifferenceArrowMap {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : A ⟶ B) :
    sequentialDifferenceArrow A ⟶ sequentialDifferenceArrow B :=
  Arrow.homMk (sequentialProductMap α) (sequentialProductMap α)
    (sequentialDifference_naturality α)

/-- The cone of the actual standard difference, before shifting. -/
def sequentialHomotopyLimitCone (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) : CochainComplex C ℤ :=
  mappingCone (sequentialDifference A)

/-- The actual holim object: cone(D_A)[-1]. -/
def sequentialHomotopyLimit (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) : CochainComplex C ℤ :=
  (CochainComplex.shiftFunctor C (-1)).obj (sequentialHomotopyLimitCone A)

/-- The native cone map of a strict tower morphism. -/
def sequentialHomotopyLimitConeMap {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : A ⟶ B) :
    sequentialHomotopyLimitCone A ⟶ sequentialHomotopyLimitCone B :=
  homotopyCofiber.mapArrowHom (sequentialDifference A) (sequentialDifference B)
    (fun j => ⟨j - 1, by
      change j - 1 + 1 = j
      omega⟩) (sequentialDifferenceArrowMap α)

/-- The corresponding actual map of shifted-cone homotopy limits. -/
def sequentialHomotopyLimitMap {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : A ⟶ B) :
    sequentialHomotopyLimit A ⟶ sequentialHomotopyLimit B :=
  (CochainComplex.shiftFunctor C (-1)).map (sequentialHomotopyLimitConeMap α)

-- Keep the legacy biproduct instance argument in both arrow-map laws.
set_option linter.unusedSectionVars false in
include hasBiproducts in
@[simp]
theorem sequentialDifferenceArrowMap_id (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    sequentialDifferenceArrowMap (𝟙 A) = 𝟙 (sequentialDifferenceArrow A) := by
  apply Arrow.hom_ext
  · change sequentialProductMap (𝟙 A) = 𝟙 (sequentialProduct A)
    exact sequentialProductMap_id A
  · change sequentialProductMap (𝟙 A) = 𝟙 (sequentialProduct A)
    exact sequentialProductMap_id A

set_option linter.unusedSectionVars false in
include hasBiproducts in
@[reassoc]
theorem sequentialDifferenceArrowMap_comp {A B E : ℕᵒᵖ ⥤ CochainComplex C ℤ}
    (α : A ⟶ B) (β : B ⟶ E) :
    sequentialDifferenceArrowMap (α ≫ β) =
      sequentialDifferenceArrowMap α ≫ sequentialDifferenceArrowMap β := by
  apply Arrow.hom_ext
  · change sequentialProductMap (α ≫ β) = sequentialProductMap α ≫ sequentialProductMap β
    exact (sequentialProductMap_comp α β).symm
  · change sequentialProductMap (α ≫ β) = sequentialProductMap α ≫ sequentialProductMap β
    exact (sequentialProductMap_comp α β).symm

@[simp]
theorem sequentialHomotopyLimitConeMap_id (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    sequentialHomotopyLimitConeMap (𝟙 A) = 𝟙 (sequentialHomotopyLimitCone A) := by
  let H : ∀ j : ℤ, ∃ i, (ComplexShape.up ℤ).Rel i j := fun j => ⟨j - 1, by
    change j - 1 + 1 = j
    omega⟩
  let a : Arrow.mk (sequentialDifference A) ⟶ Arrow.mk (sequentialDifference A) :=
    sequentialDifferenceArrowMap (𝟙 A)
  let map := homotopyCofiber.mapArrowHom (sequentialDifference A) (sequentialDifference A) H
  have h : a = 𝟙 (Arrow.mk (sequentialDifference A)) := sequentialDifferenceArrowMap_id A
  change map a = 𝟙 (homotopyCofiber (sequentialDifference A))
  exact (congrArg map h).trans (homotopyCofiber.mapArrowHom_id (sequentialDifference A) H)

@[reassoc]
theorem sequentialHomotopyLimitConeMap_comp {A B E : ℕᵒᵖ ⥤ CochainComplex C ℤ}
    (α : A ⟶ B) (β : B ⟶ E) :
    sequentialHomotopyLimitConeMap (α ≫ β) =
      sequentialHomotopyLimitConeMap α ≫ sequentialHomotopyLimitConeMap β := by
  let H : ∀ j : ℤ, ∃ i, (ComplexShape.up ℤ).Rel i j := fun j => ⟨j - 1, by
    change j - 1 + 1 = j
    omega⟩
  let a : Arrow.mk (sequentialDifference A) ⟶ Arrow.mk (sequentialDifference B) :=
    sequentialDifferenceArrowMap α
  let b : Arrow.mk (sequentialDifference B) ⟶ Arrow.mk (sequentialDifference E) :=
    sequentialDifferenceArrowMap β
  let ab : Arrow.mk (sequentialDifference A) ⟶ Arrow.mk (sequentialDifference E) :=
    sequentialDifferenceArrowMap (α ≫ β)
  let map := homotopyCofiber.mapArrowHom (sequentialDifference A) (sequentialDifference E) H
  have h : ab = a ≫ b := sequentialDifferenceArrowMap_comp α β
  change map ab =
    homotopyCofiber.mapArrowHom (sequentialDifference A) (sequentialDifference B) H a ≫
      homotopyCofiber.mapArrowHom (sequentialDifference B) (sequentialDifference E) H b
  exact (congrArg map h).trans (homotopyCofiber.mapArrowHom_comp
    (sequentialDifference A) (sequentialDifference B) (sequentialDifference E) H a b)

@[simp]
theorem sequentialHomotopyLimitMap_id (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    sequentialHomotopyLimitMap (𝟙 A) = 𝟙 (sequentialHomotopyLimit A) := by
  let F : CochainComplex C ℤ ⥤ CochainComplex C ℤ := CochainComplex.shiftFunctor C (-1)
  change F.map (sequentialHomotopyLimitConeMap (𝟙 A)) =
    𝟙 (F.obj (sequentialHomotopyLimitCone A))
  have h : F.map (sequentialHomotopyLimitConeMap (𝟙 A)) =
      F.map (𝟙 (sequentialHomotopyLimitCone A)) :=
    congrArg (fun f : sequentialHomotopyLimitCone A ⟶ sequentialHomotopyLimitCone A =>
      F.map f) (sequentialHomotopyLimitConeMap_id A)
  exact h.trans (F.map_id (sequentialHomotopyLimitCone A))

@[reassoc]
theorem sequentialHomotopyLimitMap_comp {A B E : ℕᵒᵖ ⥤ CochainComplex C ℤ}
    (α : A ⟶ B) (β : B ⟶ E) :
    sequentialHomotopyLimitMap (α ≫ β) =
      sequentialHomotopyLimitMap α ≫ sequentialHomotopyLimitMap β := by
  let F : CochainComplex C ℤ ⥤ CochainComplex C ℤ := CochainComplex.shiftFunctor C (-1)
  change F.map (sequentialHomotopyLimitConeMap (α ≫ β)) =
    F.map (sequentialHomotopyLimitConeMap α) ≫ F.map (sequentialHomotopyLimitConeMap β)
  have h : F.map (sequentialHomotopyLimitConeMap (α ≫ β)) =
      F.map (sequentialHomotopyLimitConeMap α ≫ sequentialHomotopyLimitConeMap β) :=
    congrArg (fun f : sequentialHomotopyLimitCone A ⟶ sequentialHomotopyLimitCone E =>
      F.map f) (sequentialHomotopyLimitConeMap_comp α β)
  exact h.trans (F.map_comp (sequentialHomotopyLimitConeMap α)
    (sequentialHomotopyLimitConeMap β))

/-- The actual holim construction is functorial on strict inverse towers. -/
def sequentialHomotopyLimitFunctor :
    (ℕᵒᵖ ⥤ CochainComplex C ℤ) ⥤ CochainComplex C ℤ where
  obj := sequentialHomotopyLimit
  map := sequentialHomotopyLimitMap
  map_id := sequentialHomotopyLimitMap_id
  map_comp := sequentialHomotopyLimitMap_comp

/-- The first native cone projection in degree i after shifting by -1. -/
def sequentialHomotopyLimitFirst (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    (sequentialHomotopyLimit A).X i ⟶ (sequentialProduct A).X i :=
  homotopyCofiber.fstX (sequentialDifference A) (i - 1) i (by change i - 1 + 1 = i; omega)

/-- The second native cone projection has the actual shifted degree i-1. -/
def sequentialHomotopyLimitSecond (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    (sequentialHomotopyLimit A).X i ⟶ (sequentialProduct A).X (i - 1) :=
  homotopyCofiber.sndX (sequentialDifference A) (i - 1)

/-- The actual shifted-cone degree is the biproduct of the adjacent product degrees. -/
def sequentialHomotopyLimitXIso (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    (sequentialHomotopyLimit A).X i ≅
      (sequentialProduct A).X i ⊞ (sequentialProduct A).X (i - 1) :=
  (sequentialHomotopyLimitCone A).shiftFunctorObjXIso (-1) i (i - 1) (by omega) ≪≫
    homotopyCofiber.XIsoBiprod (sequentialDifference A) (i - 1) i (by
      change i - 1 + 1 = i; omega)

/-- The differential retains the native shift sign; it is not a copied two-term model. -/
theorem sequentialHomotopyLimit_d (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) :
    (sequentialHomotopyLimit A).d i j =
      -((sequentialHomotopyLimitCone A).d (i - 1) (j - 1)) := by
  let K : CochainComplex C ℤ := sequentialHomotopyLimitCone A
  let d : K.X (i - 1) ⟶ K.X (j - 1) := K.d (i - 1) (j - 1)
  let sign : ℤˣ := (-1 : ℤ).negOnePow
  change sign • d = -d
  have hsign : (sign : ℤ) = -1 := by decide
  exact (Units.smul_def sign d).trans
    ((congrArg (fun r : ℤ => r • d) hsign).trans (neg_one_smul ℤ d))

/-- A homotopy limit has the actual native differential square-zero proof. -/
theorem sequentialHomotopyLimit_d_square (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    (sequentialHomotopyLimit A).d i (i + 1) ≫
      (sequentialHomotopyLimit A).d (i + 1) (i + 2) = 0 :=
  (sequentialHomotopyLimit A).d_comp_d i (i + 1) (i + 2)

end CochainComplex
