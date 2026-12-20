/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.Basic

/-!
# The constructive nullhomotopy of the cofiber composite

The composite cofiber map of (α, β) need not be zero as a chain map.
Its nullhomotopy projects the target summand B_i of the source cofiber
and includes it as the shifted source summand of the cofiber of β in
degree i+1. The differential identity cancels the two copies of the
B differential and leaves the diagonal components α and β.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberComposition

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {A B E : ChainComplex C ℤ} (α : A ⟶ B) (β : B ⟶ E)

/-- The degree-one homotopy retains the target summand through its shifted inclusion. -/
def homotopyComponent (i j : ℤ) :
    (homotopyCofiber α).X i ⟶ (homotopyCofiber β).X j :=
  if hji : (ComplexShape.down ℤ).Rel j i then
    homotopyCofiber.sndX α i ≫ homotopyCofiber.inlX β i j hji
  else 0

/-- The homotopy vanishes outside adjacent degrees. -/
theorem homotopyComponent_zero (i j : ℤ)
    (hji : ¬ (ComplexShape.down ℤ).Rel j i) :
    homotopyComponent α β i j = 0 :=
  dite_eq_right hji

/-- In adjacent degrees the homotopy is the original target projection and inclusion. -/
theorem homotopyComponent_adjacent (i j : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i) :
    homotopyComponent α β i j =
      homotopyCofiber.sndX α i ≫ homotopyCofiber.inlX β i j hji :=
  dite_eq_left hji

/-- The homotopy kills the shifted source summand. -/
@[reassoc] theorem inlX_homotopyComponent (i j k : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i) :
    homotopyCofiber.inlX α i j hji ≫ homotopyComponent α β j k = 0 := by
  by_cases hkj : (ComplexShape.down ℤ).Rel k j
  · rw [homotopyComponent_adjacent _ _ _ _ hkj, ← Category.assoc,
      homotopyCofiber.inlX_sndX, Limits.zero_comp]
  · rw [homotopyComponent_zero _ _ _ _ hkj, Limits.comp_zero]

/-- The homotopy sends the target summand to its adjacent shifted inclusion. -/
@[reassoc] theorem inrX_homotopyComponent (i j : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i) :
    homotopyCofiber.inrX α i ≫ homotopyComponent α β i j =
      homotopyCofiber.inlX β i j hji := by
  rw [homotopyComponent_adjacent _ _ _ _ hji, ← Category.assoc,
    homotopyCofiber.inrX_sndX, Category.id_comp]

/-- The two differential terms give the diagonal map in every degree. -/
theorem homotopyComponent_differential (i : ℤ) :
    (composite α β).f i =
      (homotopyCofiber α).d i (i - 1) ≫ homotopyComponent α β (i - 1) i +
      homotopyComponent α β i (i + 1) ≫ (homotopyCofiber β).d (i + 1) i := by
  have hp : (ComplexShape.down ℤ).Rel i (i - 1) := by
    simp [ComplexShape.down_Rel]
  have hpp : (ComplexShape.down ℤ).Rel (i - 1) (i - 2) := by
    simp [ComplexShape.down_Rel]
  have hn : (ComplexShape.down ℤ).Rel (i + 1) i := by
    simp [ComplexShape.down_Rel]
  apply homotopyCofiber.ext_from_X α (i - 1) i hp
  · have hleft : homotopyCofiber.inlX α (i - 1) i hp ≫
        ((homotopyCofiber α).d i (i - 1) ≫ homotopyComponent α β (i - 1) i) =
        α.f (i - 1) ≫ homotopyCofiber.inlX β (i - 1) i hp := by
      rw [← Category.assoc, homotopyCofiber.inlX_d α i (i - 1) (i - 2) hp hpp,
        Preadditive.add_comp, Preadditive.neg_comp]
      simp only [Category.assoc, inlX_homotopyComponent,
        Limits.comp_zero, neg_zero, zero_add, inrX_homotopyComponent]
    have hright : homotopyCofiber.inlX α (i - 1) i hp ≫
        (homotopyComponent α β i (i + 1) ≫ (homotopyCofiber β).d (i + 1) i) = 0 := by
      rw [← Category.assoc, inlX_homotopyComponent, Limits.zero_comp]
    rw [Preadditive.comp_add, hleft, hright, add_zero, inlX_composite]
  · rw [inrX_composite, Preadditive.comp_add]
    rw [← Category.assoc, homotopyCofiber.inrX_d,
      Category.assoc, inrX_homotopyComponent α β (i - 1) i hp]
    rw [← Category.assoc, inrX_homotopyComponent α β i (i + 1) hn,
      homotopyCofiber.inlX_d β (i + 1) i (i - 1) hn hp]
    abel

/-- The diagonal cofiber map is nullhomotopic by the explicit target-summand homotopy. -/
def compositeNullHomotopy : Homotopy (composite α β) 0 where
  hom := homotopyComponent α β
  zero := homotopyComponent_zero α β
  comm i := by
    have hp : (ComplexShape.down ℤ).Rel i (i - 1) := by
      simp [ComplexShape.down_Rel]
    have hn : (ComplexShape.down ℤ).Rel (i + 1) i := by
      simp [ComplexShape.down_Rel]
    rw [dNext_eq _ hp, prevD_eq _ hn, HomologicalComplex.zero_f, add_zero]
    exact homotopyComponent_differential α β i

/-- The two successive cofiber maps have the same constructive nullhomotopy. -/
def firstSecondNullHomotopy : Homotopy (first α β ≫ second α β) 0 :=
  (Homotopy.ofEq (first_comp_second α β)).trans (compositeNullHomotopy α β)

/-- The homotopy retains its computed component in every adjacent degree. -/
theorem compositeNullHomotopy_hom (i j : ℤ) :
    (compositeNullHomotopy α β).hom i j = homotopyComponent α β i j := rfl

end HomologicalComplex.CofiberComposition
