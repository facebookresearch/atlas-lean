/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomologyNaturality
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Original cofiber homology classes under coefficients

The local homology isomorphism reads a coefficient image of an original class as
a class in the mapped cofiber. The additive class map uses the functor's existing
mapAddHom and composition with the inverse isomorphism. Its equality and zero
criteria depend on the actual functor image; a faithful functor reflects them.
Precomposition in the original source and original arrow squares preserve these
readouts without any fullness assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace HomologicalComplex.CofiberCoefficients

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (H : C ⥤ D) [H.Additive]
  {A B : ChainComplex C ℤ} (φ : A ⟶ B) (i : ℤ)
  [H.PreservesLeftHomologyOf ((homotopyCofiber φ).sc i)] (P : C)

/-- The original class map is the native functor Hom map followed by the homology chart inverse. -/
def classReadout : (P ⟶ (homotopyCofiber φ).homology i) →+
    (H.obj P ⟶ (homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map φ)).homology i) :=
  (Preadditive.rightComp (H.obj P) (homologyCoefficientIso H φ i).inv).comp
    (H.mapAddHom : (P ⟶ (homotopyCofiber φ).homology i) →+ _)

/-- The readout retains the actual coefficient image of each original class. -/
theorem classReadout_apply (x : P ⟶ (homotopyCofiber φ).homology i) :
    classReadout H φ i P x = H.map x ≫ (homologyCoefficientIso H φ i).inv := by
  rfl

/-- Applying the forward chart recovers the coefficient image of the original class. -/
@[reassoc]
theorem classReadout_hom (x : P ⟶ (homotopyCofiber φ).homology i) :
    classReadout H φ i P x ≫ (homologyCoefficientIso H φ i).hom = H.map x := by
  rw [classReadout_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Readouts are equal exactly when the actual coefficient images are equal. -/
theorem classReadout_eq_iff (x y : P ⟶ (homotopyCofiber φ).homology i) :
    classReadout H φ i P x = classReadout H φ i P y ↔ H.map x = H.map y := by
  simp only [classReadout_apply, cancel_mono]

/-- A readout is zero exactly when the coefficient functor kills the original class. -/
theorem classReadout_zero_iff (x : P ⟶ (homotopyCofiber φ).homology i) :
    classReadout H φ i P x = 0 ↔ H.map x = 0 := by
  simpa only [map_zero, H.map_zero] using classReadout_eq_iff H φ i P x 0

/-- Faithfulness reflects equality of the original homology classes through the readout. -/
theorem classReadout_injective [H.Faithful] : Function.Injective (classReadout H φ i P) := by
  intro x y h
  exact H.map_injective ((classReadout_eq_iff H φ i P x y).1 h)

/-- Faithfulness detects the zero original class through the same local readout. -/
theorem classReadout_zero_iff_of_faithful [H.Faithful]
    (x : P ⟶ (homotopyCofiber φ).homology i) :
    classReadout H φ i P x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact classReadout_injective H φ i P (h.trans (map_zero _).symm)
  · rintro rfl
    exact map_zero _

/-- An original source map precomposes the readout by its actual coefficient image. -/
theorem classReadout_precomp {Q : C} (u : Q ⟶ P)
    (x : P ⟶ (homotopyCofiber φ).homology i) :
    classReadout H φ i Q (u ≫ x) = H.map u ≫ classReadout H φ i P x := by
  rw [classReadout_apply, H.map_comp, classReadout_apply, Category.assoc]

variable {A' B' : ChainComplex C ℤ} (ψ : A' ⟶ B')
  [H.PreservesLeftHomologyOf ((homotopyCofiber ψ).sc i)]

/-- The inverse local homology chart is natural in the original arrow square. -/
@[reassoc]
theorem homologyCoefficientIso_inv_arrow_naturality (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    H.map (homologyMap (homotopyCofiber.mapArrowHom φ ψ
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a) i) ≫
      (homologyCoefficientIso H ψ i).inv =
    (homologyCoefficientIso H φ i).inv ≫
      homologyMap (homotopyCofiber.mapArrowHom
        ((H.mapHomologicalComplex (.down ℤ)).map φ)
        ((H.mapHomologicalComplex (.down ℤ)).map ψ)
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)
        ((H.mapHomologicalComplex (.down ℤ)).mapArrow.map a)) i := by
  apply (cancel_mono (homologyCoefficientIso H ψ i).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [homologyCoefficientIso_arrow_naturality]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Original arrow-square transport commutes with the local class readout. -/
theorem classReadout_arrow_naturality (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (x : P ⟶ (homotopyCofiber φ).homology i) :
    classReadout H ψ i P (x ≫ homologyMap (homotopyCofiber.mapArrowHom φ ψ
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a) i) =
    classReadout H φ i P x ≫ homologyMap (homotopyCofiber.mapArrowHom
      ((H.mapHomologicalComplex (.down ℤ)).map φ)
      ((H.mapHomologicalComplex (.down ℤ)).map ψ)
      (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)
      ((H.mapHomologicalComplex (.down ℤ)).mapArrow.map a)) i := by
  rw [classReadout_apply, H.map_comp, Category.assoc,
    homologyCoefficientIso_inv_arrow_naturality, ← Category.assoc, classReadout_apply]

end HomologicalComplex.CofiberCoefficients
