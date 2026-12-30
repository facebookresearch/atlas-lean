/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Comon.Noncounital
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Tactic.Abel

/-!
# Reconstruction from a noncounital comonoid

For a coassociative noncounital coproduct on B, the specific biproduct 𝟙⊞B
has a group-like unit summand and B coproduct equal to the two primitive unit
insertions plus the given reduced coproduct. The projections give its counit
and reduction. Only this particular unit/B biproduct is required.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe u v

namespace CategoryTheory.ComonObj.Reconstruction

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C]

attribute [local instance] ComonObj.instTensorUnit

variable (B : Noncounital C) [HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier B)]

/-- The reconstructed carrier uses only the specified unit/B binary biproduct. -/
abbrev carrier : C := 𝟙_ C ⊞ Noncounital.carrier B

/-- The actual coaugmentation is the first biproduct inclusion. -/
abbrev coaug : 𝟙_ C ⟶ carrier B := biprod.inl

/-- The actual counit is the first biproduct projection. -/
abbrev counit : carrier B ⟶ 𝟙_ C := biprod.fst

/-- The noncounital carrier is the second biproduct summand. -/
abbrev inclusion : Noncounital.carrier B ⟶ carrier B := biprod.inr

/-- The projection onto the noncounital carrier is the second biproduct projection. -/
abbrev projection : carrier B ⟶ Noncounital.carrier B := biprod.snd

/-- The coaugmentation and counit form their actual native biproduct retraction. -/
@[reassoc (attr := simp)]
theorem coaug_counit : coaug B ≫ counit B = 𝟙 (𝟙_ C) := biprod.inl_fst

/-- The noncounital inclusion has zero counit. -/
@[reassoc (attr := simp)]
theorem inclusion_counit : inclusion B ≫ counit B = 0 := biprod.inr_fst

/-- The coaugmentation is killed by projection onto the noncounital summand. -/
@[reassoc (attr := simp)]
theorem coaug_projection : coaug B ≫ projection B = 0 := biprod.inl_snd

/-- The noncounital inclusion and projection form their actual retraction. -/
@[reassoc (attr := simp)]
theorem inclusion_projection : inclusion B ≫ projection B = 𝟙 (Noncounital.carrier B) :=
  biprod.inr_snd

/-- The unit summand has the group-like coproduct induced by its actual inclusion. -/
def unitComul : 𝟙_ C ⟶ carrier B ⊗ carrier B :=
  Δ[𝟙_ C] ≫ (coaug B ⊗ₘ coaug B)

/-- The noncounital summand has the two unit insertions plus its given reduced coproduct. -/
def summandComul : Noncounital.carrier B ⟶ carrier B ⊗ carrier B :=
  (λ_ (Noncounital.carrier B)).inv ≫ (coaug B ⊗ₘ inclusion B) +
    (ρ_ (Noncounital.carrier B)).inv ≫ (inclusion B ⊗ₘ coaug B) +
      Noncounital.comul B ≫ (inclusion B ⊗ₘ inclusion B)

/-- The reconstructed coproduct is native biproduct descent of the group-like
unit and the two primitive insertions plus the input reduced coproduct. -/
def comul : carrier B ⟶ carrier B ⊗ carrier B :=
  biprod.desc (unitComul B) (summandComul B)

/-- The actual reconstructed unit is group-like by the first descent equation. -/
@[reassoc (attr := simp)]
theorem coaug_comul : coaug B ≫ comul B = Δ[𝟙_ C] ≫ (coaug B ⊗ₘ coaug B) :=
  biprod.inl_desc _ _

/-- The actual second summand has the two unit insertions and its given reduced coproduct. -/
@[reassoc (attr := simp)]
theorem inclusion_comul : inclusion B ≫ comul B = summandComul B := biprod.inr_desc _ _

/-- The reconstructed coproduct satisfies the left counit equation, directly
from the native biproduct identities and original unit counit. -/
theorem counit_comul : comul B ≫ counit B ▷ carrier B = (λ_ (carrier B)).inv := by
  apply biprod.hom_ext'
  · have h : (coaug B ⊗ₘ coaug B) ≫ (counit B ⊗ₘ 𝟙 (carrier B)) =
        𝟙 (𝟙_ C) ⊗ₘ coaug B := by
      rw [tensorHom_comp_tensorHom, coaug_counit, Category.comp_id]
    rw [coaug_comul_assoc, ← tensorHom_id, h]
    exact ComonObj.counit_comul_hom (coaug B)
  · rw [inclusion_comul_assoc]
    simp only [summandComul, Preadditive.add_comp, Category.assoc]
    rw [← tensorHom_id]
    simp only [tensorHom_comp_tensorHom, coaug_counit, inclusion_counit,
      Category.comp_id, MonoidalPreadditive.zero_tensor, comp_zero, add_zero]
    rw [id_tensorHom]
    exact (leftUnitor_inv_naturality (inclusion B)).symm

/-- The reconstructed coproduct satisfies the right counit equation by the
same actual biproduct and unit laws. -/
theorem comul_counit : comul B ≫ carrier B ◁ counit B = (ρ_ (carrier B)).inv := by
  apply biprod.hom_ext'
  · have h : (coaug B ⊗ₘ coaug B) ≫ (𝟙 (carrier B) ⊗ₘ counit B) =
        coaug B ⊗ₘ 𝟙 (𝟙_ C) := by
      rw [tensorHom_comp_tensorHom, Category.comp_id, coaug_counit]
    rw [coaug_comul_assoc, ← id_tensorHom, h]
    exact ComonObj.comul_counit_hom (coaug B)
  · rw [inclusion_comul_assoc]
    simp only [summandComul, Preadditive.add_comp, Category.assoc]
    rw [← id_tensorHom]
    simp only [tensorHom_comp_tensorHom, coaug_counit, inclusion_counit,
      Category.comp_id, MonoidalPreadditive.tensor_zero, comp_zero,
      add_zero, zero_add]
    rw [tensorHom_id]
    exact (rightUnitor_inv_naturality (inclusion B)).symm

/-- Projection of both reconstructed tensor factors gives exactly the input
noncounital coproduct after the actual second projection. -/
@[reassoc]
theorem projection_comul : comul B ≫ (projection B ⊗ₘ projection B) =
    projection B ≫ Noncounital.comul B := by
  apply biprod.hom_ext'
  · have h : (coaug B ⊗ₘ coaug B) ≫ (projection B ⊗ₘ projection B) = 0 := by
      rw [tensorHom_comp_tensorHom, coaug_projection, MonoidalPreadditive.zero_tensor]
    rw [coaug_comul_assoc, h, comp_zero, coaug_projection_assoc, zero_comp]
  · rw [inclusion_comul_assoc]
    simp only [summandComul, Preadditive.add_comp, Category.assoc,
      tensorHom_comp_tensorHom, coaug_projection, inclusion_projection,
      MonoidalPreadditive.tensor_zero, comp_zero, add_zero, tensorHom_id, id_whiskerRight,
      Category.comp_id]
    rw [inclusion_projection_assoc, MonoidalPreadditive.zero_whiskerRight, comp_zero, zero_add]


@[reassoc]
private theorem unit_left (X : C) :
    (λ_ X).inv ≫ (𝟙_ C) ◁ (λ_ X).inv =
      (λ_ X).inv ≫ (λ_ (𝟙_ C)).inv ▷ X ≫ (α_ (𝟙_ C) (𝟙_ C) X).hom := by
  monoidal_coherence

@[reassoc]
private theorem unit_middle (X : C) :
    (λ_ X).inv ≫ (𝟙_ C) ◁ (ρ_ X).inv =
      (ρ_ X).inv ≫ (λ_ X).inv ▷ (𝟙_ C) ≫ (α_ (𝟙_ C) X (𝟙_ C)).hom := by
  monoidal_coherence

@[reassoc]
private theorem unit_right (X : C) :
    (ρ_ X).inv ≫ X ◁ (λ_ (𝟙_ C)).inv =
      (ρ_ X).inv ≫ (ρ_ X).inv ▷ (𝟙_ C) ≫ (α_ X (𝟙_ C) (𝟙_ C)).hom := by
  monoidal_coherence

@[reassoc]
private theorem bar_left (X : C) (d : X ⟶ X ⊗ X) :
    (λ_ X).inv ≫ (𝟙_ C) ◁ d =
      d ≫ (λ_ X).inv ▷ X ≫ (α_ (𝟙_ C) X X).hom := by
  simpa only [leftUnitor_tensor_inv, Category.assoc] using
    (leftUnitor_inv_naturality d).symm

@[reassoc]
private theorem bar_middle (X : C) (d : X ⟶ X ⊗ X) :
    d ≫ X ◁ (λ_ X).inv =
      d ≫ (ρ_ X).inv ▷ X ≫ (α_ X (𝟙_ C) X).hom := by
  simpa only [Category.assoc] using congrArg
    (fun f : X ⊗ X ⟶ X ⊗ ((𝟙_ C) ⊗ X) => d ≫ f)
    (triangle_assoc_comp_right_inv X X).symm

@[reassoc]
private theorem bar_right (X : C) (d : X ⟶ X ⊗ X) :
    d ≫ X ◁ (ρ_ X).inv =
      (ρ_ X).inv ≫ d ▷ (𝟙_ C) ≫ (α_ X X (𝟙_ C)).hom := by
  simpa only [Category.assoc, whiskerLeft_rightUnitor_inv] using congrArg
    (fun f : X ⟶ (X ⊗ X) ⊗ (𝟙_ C) => f ≫ (α_ X X (𝟙_ C)).hom)
    (rightUnitor_inv_naturality d)

@[reassoc]
private theorem bar_coassoc :
    Noncounital.comul B ≫ (Noncounital.carrier B) ◁ Noncounital.comul B =
      Noncounital.comul B ≫ Noncounital.comul B ▷ (Noncounital.carrier B) ≫
        (α_ (Noncounital.carrier B) (Noncounital.carrier B)
          (Noncounital.carrier B)).hom :=
  Noncounital.coassoc B

private theorem unit_coassoc :
    unitComul B ≫ carrier B ◁ comul B =
      unitComul B ≫ comul B ▷ carrier B ≫ (α_ (carrier B) (carrier B) (carrier B)).hom := by
  dsimp only [unitComul]
  simp only [Category.assoc, tensorHom_comp_whiskerLeft,
    tensorHom_comp_whiskerRight_assoc, coaug_comul]
  simp only [← whiskerLeft_comp_tensorHom, ← whiskerRight_comp_tensorHom,
    associator_naturality, Category.assoc]
  simpa only [Category.assoc] using congrArg
    (fun f : (𝟙_ C) ⟶ (𝟙_ C) ⊗ ((𝟙_ C) ⊗ (𝟙_ C)) =>
      f ≫ (coaug B ⊗ₘ (coaug B ⊗ₘ coaug B)))
    (ComonObj.comul_assoc (𝟙_ C))

/-- In a monoidal preadditive category C, the coproduct on 𝟙⊞B is coassociative
whenever B is a coassociative noncounital comonoid. The unit component uses the
canonical tensor-unit comonoid. On B, the two primitive insertions and reduced
coproduct give seven terms, with the reduced term governed by B.property.
Only the specified unit/B biproduct is required. -/
@[reassoc]
theorem comul_assoc :
    comul B ≫ carrier B ◁ comul B =
      comul B ≫ comul B ▷ carrier B ≫ (α_ (carrier B) (carrier B) (carrier B)).hom := by
  apply biprod.hom_ext'
  · rw [coaug_comul_assoc, coaug_comul_assoc]
    simpa only [unitComul, Category.assoc] using unit_coassoc B
  · rw [inclusion_comul_assoc, inclusion_comul_assoc]
    have hunit : Δ[𝟙_ C] = (λ_ (𝟙_ C)).inv := rfl
    simp only [summandComul, Preadditive.add_comp, Preadditive.comp_add,
      Category.assoc, tensorHom_comp_whiskerLeft, tensorHom_comp_whiskerRight_assoc,
      coaug_comul, inclusion_comul, MonoidalPreadditive.tensor_add,
      MonoidalPreadditive.add_tensor, hunit]
    simp only [← whiskerLeft_comp_tensorHom, ← whiskerRight_comp_tensorHom,
      associator_naturality, Category.assoc]
    simp only [← unit_left_assoc, ← unit_middle_assoc, ← unit_right_assoc,
      ← bar_left_assoc, ← bar_middle_assoc, ← bar_right_assoc, ← bar_coassoc_assoc]
    abel

/-- For a coassociative noncounital comonoid B in monoidal preadditive C,
the actual maps counit:B⁺→𝟙 and comul:B⁺→B⁺⊗B⁺ equip B⁺=𝟙⊞B
with the native ComonObj structure. Both counit laws and coassociativity
are proved from the existing biproduct maps and B's coproduct. -/
def comonObj : ComonObj (carrier B) where
  counit := counit B
  comul := comul B
  counit_comul := counit_comul B
  comul_counit := comul_counit B
  comul_assoc := comul_assoc B

/-- The native comonoid on 𝟙⊞B uses exactly the reconstructed ComonObj,
with the original noncounital carrier and only its unit/B biproduct. -/
def comonoid : Comon C where
  X := carrier B
  comon := comonObj B

/-- With the reconstructed native ComonObj on 𝟙⊞B, the first biproduct
inclusion from the standard tensor-unit comonoid is an actual comonoid map.
Its counit is the identity and its coproduct is group-like. -/
theorem coaugIsComonHom :
    letI : ComonObj (carrier B) := comonObj B
    IsComonHom (coaug B) := by
  letI : ComonObj (carrier B) := comonObj B
  exact ⟨coaug_counit B, coaug_comul B⟩

/-- The reconstructed coaugmented comonoid is the native Under object
𝟙→𝟙⊞B with arrow the first biproduct inclusion. Its target comonoid
uses the exact reconstructed counit and coproduct, with no ambient instance. -/
def coaugmented : Under (Comon.trivial C) :=
  Under.mk (Comon.Hom.mk' (M := Comon.trivial C) (N := comonoid B)
    (coaug B) (coaug_counit B) (coaug_comul B))

end CategoryTheory.ComonObj.Reconstruction
