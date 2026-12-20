/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.ClassLifting
public import MathlibExtTest.Algebra.Homology.CofiberIntegerTensorLocalLoss
public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Noncommuting integral maps with different cofiber classes

The upper and lower coordinate maps on the integer pair compose to
the two different coordinate projections. The first unit gives a
nonzero degree-zero class in the cofiber of upper followed by lower:
the first-coordinate chain map descends through that cofiber and reads
the unit as one. In the reversed cofiber, the same target unit is a
boundary and its homology class is zero. The actual second composition
map retains the surviving class and its zero composition boundary.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.CofiberCompositionIntegerMatrixOrder

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.CofiberComposition

/-- The coefficient category is the category of integer modules. -/
abbrev C := CofiberIntegerTensorLocalLoss.C
/-- The detector target is the original rank-one integer module. -/
abbrev Z := CofiberIntegerTensorLocalLoss.Z
/-- The detector complex reuses the integer single complex. -/
abbrev L := CofiberIntegerTensorLocalLoss.K
/-- The original map domain is the integer pair. -/
abbrev M : C := ModuleCat.of ℤ (ℤ × ℤ)
/-- The pair lies in the degree-zero single complex. -/
abbrev K : ChainComplex C ℤ := (single C (.down ℤ) 0).obj M

/-- The upper matrix unit retains the second coordinate as the first. -/
def upperLinear : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (x.2, 0)
  map_add' x y := by apply Prod.ext <;> rfl
  map_smul' r x := by apply Prod.ext <;> simp

/-- The lower matrix unit retains the first coordinate as the second. -/
def lowerLinear : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (0, x.1)
  map_add' x y := by apply Prod.ext <;> rfl
  map_smul' r x := by apply Prod.ext <;> simp

/-- The original upper operator is the native integer-linear module map. -/
def upper : M ⟶ M := ModuleCat.ofHom upperLinear

/-- The original lower operator is the native integer-linear module map. -/
def lower : M ⟶ M := ModuleCat.ofHom lowerLinear

/-- The first coordinate is the native integer-linear projection. -/
def firstProjection : M ⟶ Z := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)

/-- The integer unit embeds as the first-coordinate vector. -/
def firstUnit : Z ⟶ M := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)

/-- Upper followed by lower is killed by the first-coordinate detector. -/
theorem upper_lower_projection_zero : (upper ≫ lower) ≫ firstProjection = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The first unit is fixed by lower followed by upper. -/
theorem firstUnit_lower_upper : firstUnit ≫ (lower ≫ upper) = firstUnit := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The original first-coordinate detector reads the embedded unit. -/
theorem firstUnit_projection : firstUnit ≫ firstProjection = 𝟙 Z := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The two original chain maps are induced by the native single-complex functor. -/
def α : K ⟶ K := (single C (.down ℤ) 0).map upper

/-- The second chain map is induced by the lower integer operator. -/
def β : K ⟶ K := (single C (.down ℤ) 0).map lower

/-- The original integer unit gives its chain map into the pair complex. -/
def unitMap : L ⟶ K := (single C (.down ℤ) 0).map firstUnit

/-- The original first-coordinate detector gives its chain map from the pair complex. -/
def detectorMap : K ⟶ L := (single C (.down ℤ) 0).map firstProjection

/-- The detector kills the actual correctly ordered composite chain map. -/
theorem composition_detector_zero : (α ≫ β) ≫ detectorMap = 0 := by
  simp only [α, β, detectorMap, ← Functor.map_comp,
    upper_lower_projection_zero, Functor.map_zero]

/-- The same unit is fixed by the reversed original chain composite. -/
theorem unit_reverse : unitMap ≫ (β ≫ α) = unitMap := by
  simp only [unitMap, α, β, ← Functor.map_comp, firstUnit_lower_upper]

/-- The original unit and detector compose to the integer complex identity. -/
theorem unit_detector : unitMap ≫ detectorMap = 𝟙 L := by
  simp only [unitMap, detectorMap, ← Functor.map_comp, firstUnit_projection, Functor.map_id]

/-- The actual correctly ordered cofiber admits the original first-coordinate detector. -/
def detector : homotopyCofiber (α ≫ β) ⟶ L :=
  homotopyCofiber.desc (α ≫ β) detectorMap (Homotopy.ofEq composition_detector_zero)

/-- The target unit defines the correctly ordered cofiber class. -/
def unitCofiber : L ⟶ homotopyCofiber (α ≫ β) := unitMap ≫ homotopyCofiber.inr (α ≫ β)

/-- The same target unit defines its class in the reversed cofiber. -/
def reverseUnitCofiber : L ⟶ homotopyCofiber (β ≫ α) :=
  unitMap ≫ homotopyCofiber.inr (β ≫ α)

/-- The correctly ordered cofiber detector reads the actual integer identity. -/
theorem unitCofiber_detector : unitCofiber ≫ detector = 𝟙 L := by
  unfold unitCofiber detector
  rw [Category.assoc, homotopyCofiber.inr_desc, unit_detector]

/-- The original integer degree-zero homology has a nonzero identity. -/
theorem integer_homology_identity_nonzero : (𝟙 (L.homology 0)) ≠ 0 := by
  intro h
  let e := CofiberIntegerTensorLocalLoss.sourceHomologyIso
  have hi : (𝟙 Z) = 0 := by
    calc
      _ = e.inv ≫ (𝟙 (L.homology 0)) ≫ e.hom := by simp
      _ = 0 := by rw [h, Limits.zero_comp, Limits.comp_zero]
  have hv := congrArg (fun f : Z ⟶ Z => f (1 : ℤ)) hi
  change (1 : ℤ) = 0 at hv
  omega

/-- The correctly ordered unit has a nonzero original homology class. -/
theorem unitCofiber_homology_nonzero : homologyMap unitCofiber 0 ≠ 0 := by
  intro h
  have he : homologyMap unitCofiber 0 ≫ homologyMap detector 0 = 𝟙 (L.homology 0) := by
    rw [← homologyMap_comp, unitCofiber_detector, homologyMap_id]
  rw [h, Limits.zero_comp] at he
  exact integer_homology_identity_nonzero he.symm

/-- The reversed unit is a boundary by the native cofiber nullhomotopy. -/
def reverseUnitNullHomotopy : Homotopy reverseUnitCofiber 0 :=
  (Homotopy.ofEq (by
    unfold reverseUnitCofiber
    rw [← Category.assoc, unit_reverse])).trans
      (((homotopyCofiber.inrCompHomotopy (β ≫ α)
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩)).compLeft unitMap).trans
          (Homotopy.ofEq (by simp)))

/-- The same target unit gives zero homology in the reversed cofiber. -/
theorem reverseUnitCofiber_homology_zero : homologyMap reverseUnitCofiber 0 = 0 := by
  simpa only [homologyMap_zero] using reverseUnitNullHomotopy.homologyMap_eq 0

/-- The two actual noncommuting orders have different class behavior. -/
theorem ordered_cofiber_class_readouts :
    homologyMap unitCofiber 0 ≠ 0 ∧ homologyMap reverseUnitCofiber 0 = 0 :=
  ⟨unitCofiber_homology_nonzero, reverseUnitCofiber_homology_zero⟩

/-- The original upper and lower chain maps do not commute. -/
theorem chain_compositions_noncommuting : α ≫ β ≠ β ≫ α := by
  intro h
  have hz := reverseUnitCofiber_homology_zero
  change homologyMap (unitMap ≫ homotopyCofiber.inr (β ≫ α)) 0 = 0 at hz
  rw [← h] at hz
  exact unitCofiber_homology_nonzero hz

/-- The second composition map retains this original target unit class. -/
theorem unitCofiber_second :
    unitCofiber ≫ second α β = unitMap ≫ homotopyCofiber.inr β := by
  unfold unitCofiber
  rw [Category.assoc, inr_second]

/-- The retained target class has its zero actual composition boundary. -/
theorem original_class_boundary_zero :
    homologyMap (unitMap ≫ homotopyCofiber.inr β) 0 ≫ boundary α β 0 = 0 := by
  rw [← unitCofiber_second, homologyMap_comp, Category.assoc,
    second_boundary_zero, Limits.comp_zero]

end MathlibExtTest.CofiberCompositionIntegerMatrixOrder
