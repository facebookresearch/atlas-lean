/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.CoefficientChart
public import MathlibExt.Algebra.Homology.AugmentedRows.AugmentationNaturality

/-!
# Naturality of coefficient degree charts

A natural transformation between additive functors induces a square
between the mapped total augmentations and hence a map of their
cofibers. Both cofiber summands and the signed degree charts commute
with this map. The transformation need not be invertible, monic or epic.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  (P : ChainComplex (ChainComplex C ℤ) ℕ) (A : ChainComplex C ℤ)
  (ε : P.X 0 ⟶ A) (hε : P.d 1 0 ≫ ε = 0)
  [(originalBicomplex P).HasTotal (ComplexShape.down ℤ)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal P).X (n - 1)) (A.X n)]
  {H K L : C ⥤ D} [H.Additive] [K.Additive] [L.Additive]

/-- A natural coefficient map gives a square of mapped total augmentations. -/
def coefficientArrowMap (θ : H ⟶ K) :
    Arrow.mk (mappedAugmentation P A ε hε H) ⟶
      Arrow.mk (mappedAugmentation P A ε hε K) :=
  Arrow.homMk ((θ.mapHomologicalComplex (ComplexShape.down ℤ)).app (originalTotal P))
    ((θ.mapHomologicalComplex (ComplexShape.down ℤ)).app A)
    ((θ.mapHomologicalComplex (ComplexShape.down ℤ)).naturality
      (totalAugmentation P A ε hε)).symm

/-- The map on mapped cofibers is induced by the coefficient naturality square. -/
def coefficientCofiberMap (θ : H ⟶ K) :
    mappedCofiber P A ε hε H ⟶ mappedCofiber P A ε hε K :=
  HomologicalComplex.homotopyCofiber.mapArrowHom
    (mappedAugmentation P A ε hε H) (mappedAugmentation P A ε hε K)
    downInt_predecessor (coefficientArrowMap P A ε hε θ)

/-- Coefficient maps act on the first summand in the preceding unaugmented degree. -/
@[reassoc]
theorem inl_coefficientCofiberMap (θ : H ⟶ K) (n : ℤ) :
    HomologicalComplex.homotopyCofiber.inlX (mappedAugmentation P A ε hε H)
        (n - 1) n (by change (n - 1) + 1 = n; omega) ≫
      (coefficientCofiberMap P A ε hε θ).f n =
        θ.app ((originalTotal P).X (n - 1)) ≫
          HomologicalComplex.homotopyCofiber.inlX (mappedAugmentation P A ε hε K)
            (n - 1) n (by change (n - 1) + 1 = n; omega) := by
  simp [coefficientCofiberMap, coefficientArrowMap,
    HomologicalComplex.homotopyCofiber.mapArrowHom,
    HomologicalComplex.homotopyCofiber.desc_f _ _ _ _ _
      (show (ComplexShape.down ℤ).Rel n (n - 1) by change (n - 1) + 1 = n; omega),
    HomologicalComplex.homotopyCofiber.inrCompHomotopy_hom _ _ _ _
      (show (ComplexShape.down ℤ).Rel n (n - 1) by change (n - 1) + 1 = n; omega)]
  let component : H.obj ((originalTotal P).X (n - 1)) ⟶
      HomologicalComplex.homotopyCofiber.X (mappedAugmentation P A ε hε K) n :=
    θ.app ((originalTotal P).X (n - 1)) ≫
      HomologicalComplex.homotopyCofiber.inlX (mappedAugmentation P A ε hε K)
        (n - 1) n (by change (n - 1) + 1 = n; omega)
  change 0 + (component + 0) = component
  simp only [zero_add, add_zero]

/-- Coefficient maps act on the second summand in the target degree. -/
@[reassoc]
theorem inr_coefficientCofiberMap (θ : H ⟶ K) (n : ℤ) :
    HomologicalComplex.homotopyCofiber.inrX (mappedAugmentation P A ε hε H) n ≫
        (coefficientCofiberMap P A ε hε θ).f n =
      θ.app (A.X n) ≫
        HomologicalComplex.homotopyCofiber.inrX (mappedAugmentation P A ε hε K) n := by
  simp [coefficientCofiberMap, coefficientArrowMap,
    HomologicalComplex.homotopyCofiber.mapArrowHom]

/-- The cofiber comparison commutes with arbitrary additive coefficient transformations. -/
@[reassoc]
theorem cofiberComparison_naturality (θ : H ⟶ K) (n : ℤ) :
    θ.app ((totalCofiber P A ε hε).X n) ≫
        (HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjXIso
          (totalAugmentation P A ε hε) K n).hom =
      (HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjXIso
        (totalAugmentation P A ε hε) H n).hom ≫
          (coefficientCofiberMap P A ε hε θ).f n := by
  apply (cancel_epi
    (HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjXIso
      (totalAugmentation P A ε hε) H n).inv).1
  rw [Iso.inv_hom_id_assoc]
  let augmentation := totalAugmentation P A ε hε
  let sourceChart : H.obj (HomologicalComplex.homotopyCofiber.X augmentation n) ≅
      HomologicalComplex.homotopyCofiber.X (mappedAugmentation P A ε hε H) n :=
    HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjXIso augmentation H n
  let targetChart : K.obj (HomologicalComplex.homotopyCofiber.X augmentation n) ≅
      HomologicalComplex.homotopyCofiber.X (mappedAugmentation P A ε hε K) n :=
    HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjXIso augmentation K n
  have related : (ComplexShape.down ℤ).Rel n (n - 1) := by
    change (n - 1) + 1 = n
    omega
  apply HomologicalComplex.homotopyCofiber.ext_from_X
    (mappedAugmentation P A ε hε H) (n - 1) n related
  · let inclusion : (originalTotal P).X (n - 1) ⟶
        HomologicalComplex.homotopyCofiber.X augmentation n :=
      HomologicalComplex.homotopyCofiber.inlX augmentation (n - 1) n related
    let sourceInclusion := HomologicalComplex.homotopyCofiber.inlX
      (mappedAugmentation P A ε hε H) (n - 1) n related
    let targetInclusion := HomologicalComplex.homotopyCofiber.inlX
      (mappedAugmentation P A ε hε K) (n - 1) n related
    have sourceInverse : sourceInclusion ≫ sourceChart.inv = H.map inclusion :=
      HomologicalComplex.homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv
        augmentation H (n - 1) n related
    have targetInverse : targetInclusion ≫ targetChart.inv = K.map inclusion :=
      HomologicalComplex.homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv
        augmentation K (n - 1) n related
    have targetForward : K.map inclusion ≫ targetChart.hom = targetInclusion := by
      calc
        _ = (targetInclusion ≫ targetChart.inv) ≫ targetChart.hom :=
          congrArg (fun f => f ≫ targetChart.hom) targetInverse.symm
        _ = _ := by rw [Category.assoc, targetChart.inv_hom_id, Category.comp_id]
    change sourceInclusion ≫ sourceChart.inv ≫
        θ.app (HomologicalComplex.homotopyCofiber.X augmentation n) ≫ targetChart.hom =
      sourceInclusion ≫ (coefficientCofiberMap P A ε hε θ).f n
    calc
      _ = (sourceInclusion ≫ sourceChart.inv) ≫
          (θ.app (HomologicalComplex.homotopyCofiber.X augmentation n) ≫ targetChart.hom) :=
        (Category.assoc _ _ _).symm
      _ = H.map inclusion ≫
          θ.app (HomologicalComplex.homotopyCofiber.X augmentation n) ≫ targetChart.hom :=
        congrArg (fun f => f ≫
          θ.app (HomologicalComplex.homotopyCofiber.X augmentation n) ≫ targetChart.hom) sourceInverse
      _ = θ.app ((originalTotal P).X (n - 1)) ≫ K.map inclusion ≫ targetChart.hom :=
        θ.naturality_assoc inclusion targetChart.hom
      _ = θ.app ((originalTotal P).X (n - 1)) ≫ targetInclusion :=
        congrArg (fun f => θ.app ((originalTotal P).X (n - 1)) ≫ f) targetForward
      _ = _ := (inl_coefficientCofiberMap P A ε hε θ n).symm
  · let inclusion : A.X n ⟶ HomologicalComplex.homotopyCofiber.X augmentation n :=
      HomologicalComplex.homotopyCofiber.inrX augmentation n
    let sourceInclusion := HomologicalComplex.homotopyCofiber.inrX
      (mappedAugmentation P A ε hε H) n
    let targetInclusion := HomologicalComplex.homotopyCofiber.inrX
      (mappedAugmentation P A ε hε K) n
    have sourceInverse : sourceInclusion ≫ sourceChart.inv = H.map inclusion :=
      HomologicalComplex.homotopyCofiber.inrX_mapHomologicalComplexObjXIso_inv augmentation H n
    have targetForward : K.map inclusion ≫ targetChart.hom = targetInclusion :=
      HomologicalComplex.homotopyCofiber.map_inrX_mapHomologicalComplexObjXIso_hom augmentation K n
    change sourceInclusion ≫ sourceChart.inv ≫
        θ.app (HomologicalComplex.homotopyCofiber.X augmentation n) ≫ targetChart.hom =
      sourceInclusion ≫ (coefficientCofiberMap P A ε hε θ).f n
    calc
      _ = (sourceInclusion ≫ sourceChart.inv) ≫
          (θ.app (HomologicalComplex.homotopyCofiber.X augmentation n) ≫ targetChart.hom) :=
        (Category.assoc _ _ _).symm
      _ = H.map inclusion ≫
          θ.app (HomologicalComplex.homotopyCofiber.X augmentation n) ≫ targetChart.hom :=
        congrArg (fun f => f ≫
          θ.app (HomologicalComplex.homotopyCofiber.X augmentation n) ≫ targetChart.hom) sourceInverse
      _ = θ.app (A.X n) ≫ K.map inclusion ≫ targetChart.hom :=
        θ.naturality_assoc inclusion targetChart.hom
      _ = θ.app (A.X n) ≫ targetInclusion :=
        congrArg (fun f => θ.app (A.X n) ≫ f) targetForward
      _ = _ := (inr_coefficientCofiberMap P A ε hε θ n).symm

/-- The signed coefficient degree charts commute with arbitrary coefficient transformations. -/
@[reassoc]
theorem coefficientDegreeIso_naturality (θ : H ⟶ K) (n : ℤ) :
    θ.app ((augmentedTotal P A ε hε).X n) ≫
        (coefficientDegreeIso P A ε hε K n).hom =
      (coefficientDegreeIso P A ε hε H n).hom ≫
        (coefficientCofiberMap P A ε hε θ).f n := by
  rw [coefficientDegreeIso_hom, coefficientDegreeIso_hom, ← Category.assoc,
    ← θ.naturality (toCofiber P A ε hε n), Category.assoc,
    cofiberComparison_naturality, ← Category.assoc]

/-- The inverse signed coefficient charts commute with the same transformations. -/
@[reassoc]
theorem coefficientDegreeIso_inv_naturality (θ : H ⟶ K) (n : ℤ) :
    (coefficientCofiberMap P A ε hε θ).f n ≫
        (coefficientDegreeIso P A ε hε K n).inv =
      (coefficientDegreeIso P A ε hε H n).inv ≫
        θ.app ((augmentedTotal P A ε hε).X n) := by
  apply (cancel_epi (coefficientDegreeIso P A ε hε H n).hom).1
  rw [← coefficientDegreeIso_naturality_assoc]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- Identity coefficient transformations induce identity squares. -/
@[simp]
theorem coefficientArrowMap_id :
    coefficientArrowMap P A ε hε (𝟙 H) =
      𝟙 (Arrow.mk (mappedAugmentation P A ε hε H)) := by
  apply Arrow.hom_ext <;> rfl

/-- Composition of coefficient transformations induces composition of their squares. -/
theorem coefficientArrowMap_comp (θ : H ⟶ K) (κ : K ⟶ L) :
    coefficientArrowMap P A ε hε (θ ≫ κ) =
      coefficientArrowMap P A ε hε θ ≫ coefficientArrowMap P A ε hε κ := by
  apply Arrow.hom_ext <;> rfl

/-- Identity coefficient transformations induce identity cofiber maps. -/
@[simp]
theorem coefficientCofiberMap_id :
    coefficientCofiberMap P A ε hε (𝟙 H) = 𝟙 (mappedCofiber P A ε hε H) := by
  rw [coefficientCofiberMap, coefficientArrowMap_id,
    HomologicalComplex.homotopyCofiber.mapArrowHom_id]

/-- Coefficient cofiber maps compose in the natural-transformation order. -/
theorem coefficientCofiberMap_comp (θ : H ⟶ K) (κ : K ⟶ L) :
    coefficientCofiberMap P A ε hε (θ ≫ κ) =
      coefficientCofiberMap P A ε hε θ ≫ coefficientCofiberMap P A ε hε κ := by
  rw [coefficientCofiberMap, coefficientArrowMap_comp,
    HomologicalComplex.homotopyCofiber.mapArrowHom_comp]
  rfl

end HomologicalComplex₂.NatRowAugmentation
