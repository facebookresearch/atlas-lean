/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Octahedral.HomologyFaces
public import MathlibExtTest.Algebra.Homology.CofiberCompositionIntegerMatrixOrder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Three integral matrix maps with different cofiber class orders

The original upper and lower maps are reused from the integral
composition control. A third scalar-three map makes the correctly
ordered composite three times the second-coordinate projection and
the reversed composite three times the first-coordinate projection.
The target first unit has an infinite integer readout in the correct
cofiber. In the reversed cofiber, three times that class is zero.
These are original chain maps and native cofiber class maps.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.CofiberOctahedralThreeMatrixOrders

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.CofiberComposition HomologicalComplex.CofiberOctahedral
open CofiberCompositionIntegerMatrixOrder

/-- The third original chain map is scalar three on the pair complex. -/
def γ : K ⟶ K := (3 : ℤ) • 𝟙 K

/-- The third scalar retains every original map by integer-linearity of composition. -/
theorem scalar_three_comp (f : K ⟶ K) : γ ≫ f = (3 : ℤ) • f := by
  simp only [γ, Preadditive.zsmul_comp, Category.id_comp]

/-- The correctly ordered triple is killed by the first-coordinate detector. -/
theorem triple_detector_zero : ((α ≫ β) ≫ γ) ≫ detectorMap = 0 := by
  simp only [γ, Preadditive.comp_zsmul, Category.comp_id,
    Preadditive.zsmul_comp, composition_detector_zero, smul_zero]

/-- The correctly ordered triple cofiber has its original integer detector. -/
def tripleDetector : homotopyCofiber ((α ≫ β) ≫ γ) ⟶ L :=
  homotopyCofiber.desc _ detectorMap (Homotopy.ofEq triple_detector_zero)

/-- The original target first unit is a class in the correctly ordered triple cofiber. -/
def tripleUnit : L ⟶ homotopyCofiber ((α ≫ β) ≫ γ) :=
  unitMap ≫ homotopyCofiber.inr ((α ≫ β) ≫ γ)

/-- Its native detector reads the full integer identity. -/
theorem tripleUnit_detector : tripleUnit ≫ tripleDetector = 𝟙 L := by
  unfold tripleUnit tripleDetector
  rw [Category.assoc, homotopyCofiber.inr_desc, unit_detector]

/-- The correctly ordered triple has a nonzero original homology class. -/
theorem tripleUnit_homology_nonzero : homologyMap tripleUnit 0 ≠ 0 := by
  intro h
  have he : homologyMap tripleUnit 0 ≫ homologyMap tripleDetector 0 = 𝟙 (L.homology 0) := by
    rw [← homologyMap_comp, tripleUnit_detector, homologyMap_id]
  rw [h, Limits.zero_comp] at he
  exact integer_homology_identity_nonzero he.symm

/-- The reversed original triple multiplies the first unit by three. -/
theorem unit_reversed_triple : unitMap ≫ ((γ ≫ β) ≫ α) = (3 : ℤ) • unitMap := by
  rw [γ, Preadditive.zsmul_comp, Category.id_comp, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, ← Category.assoc, unit_reverse]

/-- The same target unit defines the reversed-triple cofiber class. -/
def reversedUnit : L ⟶ homotopyCofiber ((γ ≫ β) ≫ α) :=
  unitMap ≫ homotopyCofiber.inr ((γ ≫ β) ≫ α)

/-- Three times the reversed unit is a boundary by the original cofiber nullhomotopy. -/
def reversedTripleNullHomotopy : Homotopy ((3 : ℤ) • reversedUnit) 0 :=
  (Homotopy.ofEq (by
    unfold reversedUnit
    rw [← Category.assoc, unit_reversed_triple, Preadditive.zsmul_comp])).trans
      (((homotopyCofiber.inrCompHomotopy ((γ ≫ β) ≫ α)
        (fun j => ⟨j+1, by simp [ComplexShape.down_Rel]⟩)).compLeft unitMap).trans
          (Homotopy.ofEq (by simp)))

/-- The reversed original homology class is annihilated by three. -/
theorem reversedUnit_homology_three_zero : (3 : ℤ) • homologyMap reversedUnit 0 = 0 := by
  have h := reversedTripleNullHomotopy.homologyMap_eq (0 : ℤ)
  simpa only [homologyMap_zero, homologyMap_zsmul] using h

/-- The correctly ordered class cannot be annihilated by the same scalar three. -/
theorem tripleUnit_homology_three_nonzero : (3 : ℤ) • homologyMap tripleUnit 0 ≠ 0 := by
  intro h
  have he : homologyMap tripleUnit 0 ≫ homologyMap tripleDetector 0 = 𝟙 (L.homology 0) := by
    rw [← homologyMap_comp, tripleUnit_detector, homologyMap_id]
  have hs := congrArg (fun f => f ≫ homologyMap tripleDetector 0) h
  rw [Preadditive.zsmul_comp, he, Limits.zero_comp] at hs
  let e := CofiberIntegerTensorLocalLoss.sourceHomologyIso
  have hi : (3 : ℤ) • 𝟙 Z = 0 := by
    have h' := congrArg (fun f => e.inv ≫ f ≫ e.hom) hs
    simpa only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      Category.comp_id, Iso.inv_hom_id, Limits.comp_zero, Limits.zero_comp] using h'
  have hv := congrArg (fun f : Z ⟶ Z => f (1 : ℤ)) hi
  norm_num at hv

/-- The two original orders have different scalar annihilator behavior. -/
theorem ordered_class_annihilators :
    (3 : ℤ) • homologyMap tripleUnit 0 ≠ 0 ∧
      (3 : ℤ) • homologyMap reversedUnit 0 = 0 :=
  ⟨tripleUnit_homology_three_nonzero, reversedUnit_homology_three_zero⟩

/-- The cofiber associator retains the correctly ordered target unit. -/
theorem tripleUnit_associator : tripleUnit ≫ (associatorIso α β γ).hom =
    unitMap ≫ homotopyCofiber.inr (α ≫ (β ≫ γ)) := by
  unfold tripleUnit
  rw [Category.assoc, inr_associatorIso_hom]

end MathlibExtTest.CofiberOctahedralThreeMatrixOrders
