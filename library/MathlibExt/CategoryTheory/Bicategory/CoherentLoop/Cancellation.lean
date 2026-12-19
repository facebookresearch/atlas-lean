/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.TrivializationBasic

/-!
# Coherence of the two chosen inverse caps of a loop equivalence

Both cancellation maps come from one specified adjoint equivalence. The two
overlapping reductions of a three-letter signed word agree by its actual two
triangle identities. A trivialization of the forward loop determines one of the
inverse loop; the compatibility with each original cap is then proved.

These are required local cancellation lemmas for coherent integer-loop actions
and their genuine fixed points. There is no assumed action, power or cancellation
law, and no restriction on the bicategory or its three universe levels.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.CoherentLoop

open CategoryTheory Category Bicategory
open IdentityLoop.UnitNormalization

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a : B}

/-- Cancel a forward loop followed by its chosen inverse, using the original unit. -/
def forwardInverseCap (e : a ≌ a) : e.hom ≫ e.inv ≅ 𝟙 a := e.unit.symm

/-- Cancel the inverse followed by the forward loop, using the original counit. -/
def inverseForwardCap (e : a ≌ a) : e.inv ≫ e.hom ≅ 𝟙 a := e.counit

/-- The two overlapping cancellations of the positive signed triple agree. -/
theorem positive_overlap (e : a ≌ a) :
    whiskerRightIso (forwardInverseCap e) e.hom ≪≫ λ_ e.hom =
      α_ e.hom e.inv e.hom ≪≫
        whiskerLeftIso e.hom (inverseForwardCap e) ≪≫ ρ_ e.hom := by
  apply Iso.ext
  have triangle : e.unit.hom ▷ e.hom ≫ (α_ e.hom e.inv e.hom).hom ≫
      e.hom ◁ e.counit.hom = (λ_ e.hom).hom ≫ (ρ_ e.hom).inv := by
    calc
      _ = leftZigzag e.unit.hom e.counit.hom := by bicategory
      _ = _ := e.left_triangle_hom
  apply (cancel_epi (e.unit.hom ▷ e.hom)).mp
  change e.unit.hom ▷ e.hom ≫ e.unit.inv ▷ e.hom ≫ (λ_ e.hom).hom =
    e.unit.hom ▷ e.hom ≫ (α_ e.hom e.inv e.hom).hom ≫
      e.hom ◁ e.counit.hom ≫ (ρ_ e.hom).hom
  rw [← Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
    id_whiskerRight, Category.id_comp]
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    congrArg (fun t => t ≫ (ρ_ e.hom).hom) triangle.symm

/-- The two overlapping cancellations of the negative signed triple agree. -/
theorem negative_overlap (e : a ≌ a) :
    whiskerRightIso (inverseForwardCap e) e.inv ≪≫ λ_ e.inv =
      α_ e.inv e.hom e.inv ≪≫
        whiskerLeftIso e.inv (forwardInverseCap e) ≪≫ ρ_ e.inv := by
  apply Iso.ext
  have triangle : e.inv ◁ e.unit.hom ≫ (α_ e.inv e.hom e.inv).inv ≫
      e.counit.hom ▷ e.inv = (ρ_ e.inv).hom ≫ (λ_ e.inv).inv := by
    calc
      _ = rightZigzag e.unit.hom e.counit.hom := by bicategory
      _ = _ := e.right_triangle_hom
  apply (cancel_epi (e.inv ◁ e.unit.hom ≫ (α_ e.inv e.hom e.inv).inv)).mp
  change (e.inv ◁ e.unit.hom ≫ (α_ e.inv e.hom e.inv).inv) ≫
      e.counit.hom ▷ e.inv ≫ (λ_ e.inv).hom =
    (e.inv ◁ e.unit.hom ≫ (α_ e.inv e.hom e.inv).inv) ≫
      (α_ e.inv e.hom e.inv).hom ≫ e.inv ◁ e.unit.inv ≫ (ρ_ e.inv).hom
  calc
    _ = (ρ_ e.inv).hom := by
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
        congrArg (fun t => t ≫ (λ_ e.inv).hom) triangle
    _ = _ := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
        Category.id_comp]

variable {f g : a ⟶ a}

/-- A loop trivialization makes composition with it injective on other trivializations. -/
theorem compositeTrivialization_injective (L : f ≅ 𝟙 a) {M N : g ≅ 𝟙 a}
    (h : compositeTrivialization L M = compositeTrivialization L N) : M = N := by
  apply Iso.ext
  have whiskered : f ◁ M.hom = f ◁ N.hom := by
    apply (cancel_mono ((ρ_ f).hom ≫ L.hom)).mp
    simpa only [compositeTrivialization_hom, Category.assoc] using congrArg Iso.hom h
  have identityWhiskered : (𝟙 a) ◁ M.hom = (𝟙 a) ◁ N.hom := by
    apply (cancel_epi (L.hom ▷ g)).mp
    rw [← whisker_exchange L.hom M.hom, ← whisker_exchange L.hom N.hom, whiskered]
  apply (cancel_epi (λ_ g).hom).mp
  rw [← leftUnitor_naturality M.hom, ← leftUnitor_naturality N.hom, identityWhiskered]

/-- Trivialize the inverse using the forward trivialization and the prescribed unit cap. -/
def inverseTrivialization (e : a ≌ a) (L : e.hom ≅ 𝟙 a) : e.inv ≅ 𝟙 a :=
  (λ_ e.inv).symm ≪≫ whiskerRightIso L.symm e.inv ≪≫ forwardInverseCap e

/-- This inverse trivialization retains the original forward-inverse cancellation map. -/
theorem inverseTrivialization_forward_cap (e : a ≌ a) (L : e.hom ≅ 𝟙 a) :
    compositeTrivialization L (inverseTrivialization e L) = forwardInverseCap e := by
  rw [compositeTrivialization_swapped]
  apply Iso.ext
  simp [inverseTrivialization, forwardInverseCap]

/-- Its opposite cap compatibility follows from the original positive overlap. -/
theorem inverseTrivialization_inverse_cap (e : a ≌ a) (L : e.hom ≅ 𝟙 a) :
    compositeTrivialization (inverseTrivialization e L) L = inverseForwardCap e := by
  apply compositeTrivialization_injective L
  have overlap := congrArg (fun t => t ≪≫ L) (positive_overlap e)
  have comparison :
      α_ e.hom e.inv e.hom ≪≫
          compositeTrivialization L (compositeTrivialization (inverseTrivialization e L) L) =
        α_ e.hom e.inv e.hom ≪≫ compositeTrivialization L (inverseForwardCap e) := by
    calc
      _ = compositeTrivialization
          (compositeTrivialization L (inverseTrivialization e L)) L :=
        (compositeTrivialization_assoc L (inverseTrivialization e L) L).symm
      _ = compositeTrivialization (forwardInverseCap e) L := by
        rw [inverseTrivialization_forward_cap]
      _ = whiskerRightIso (forwardInverseCap e) e.hom ≪≫ λ_ e.hom ≪≫ L :=
        compositeTrivialization_swapped (forwardInverseCap e) L
      _ = _ := by
        simpa only [Iso.trans_assoc, compositeTrivialization] using overlap
  apply Iso.ext
  exact (cancel_epi (α_ e.hom e.inv e.hom).hom).mp
    (by simpa only [Iso.trans_hom] using congrArg Iso.hom comparison)

end CategoryTheory.Bicategory.CoherentLoop
