/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Octahedral.Faces
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.NullHomotopy

/-!
# Equality of the two octahedral nullhomotopies

The outer three-map cofiber span has two specified nullhomotopies.
The first is pulled back from the pair (α≫β,γ); the second is pushed
forward from (α,β≫γ). Their component in adjacent degrees is the
original B projection followed by β and the shifted inclusion into
the cofiber of γ. These component formulas identify the two constructed
homotopies.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberOctahedral

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex.CofiberComposition

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {A B E K : ChainComplex C ℤ}
variable (α : A ⟶ B) (β : B ⟶ E) (γ : E ⟶ K)

/-- The outer span uses the actual two successive first maps and final second map. -/
def outerSpan : homotopyCofiber α ⟶ homotopyCofiber γ :=
  first α β ≫ (first (α ≫ β) γ ≫ second (α ≫ β) γ)

/-- The actual two faces identify the outer span with its other bracketing. -/
theorem outerSpan_right : outerSpan α β γ =
    (first α (β ≫ γ) ≫ second α (β ≫ γ)) ≫ second β γ := by
  unfold outerSpan
  calc
    _ = first α β ≫ first (α ≫ β) γ ≫
        ((associatorIso α β γ).hom ≫ second α (β ≫ γ) ≫ second β γ) := by
      rw [second_face]
    _ = (first α β ≫ first (α ≫ β) γ ≫ (associatorIso α β γ).hom) ≫
        (second α (β ≫ γ) ≫ second β γ) := by simp only [Category.assoc]
    _ = first α (β ≫ γ) ≫ second α (β ≫ γ) ≫ second β γ := by rw [first_face]
    _ = _ := by rw [Category.assoc]

/-- The first cofiber map retains the original β-value through its target projection. -/
@[reassoc] theorem first_sndX (i : ℤ) :
    (first α β).f i ≫ homotopyCofiber.sndX (α ≫ β) i =
      homotopyCofiber.sndX α i ≫ β.f i := by
  have hp : (ComplexShape.down ℤ).Rel i (i - 1) := by
    simp [ComplexShape.down_Rel]
  apply homotopyCofiber.ext_from_X α (i - 1) i hp
  · rw [← Category.assoc, inlX_first, homotopyCofiber.inlX_sndX,
      ← Category.assoc, homotopyCofiber.inlX_sndX, Limits.zero_comp]
  · rw [← Category.assoc, inrX_first, Category.assoc,
      homotopyCofiber.inrX_sndX, Category.comp_id,
      ← Category.assoc, homotopyCofiber.inrX_sndX, Category.id_comp]

/-- Pulling back the first pair's nullhomotopy gives the first outer nullhomotopy. -/
def leftNullHomotopy : Homotopy (outerSpan α β γ) 0 :=
  ((firstSecondNullHomotopy (α ≫ β) γ).compLeft (first α β)).trans
    (Homotopy.ofEq (by simp))

/-- Pushing forward the other pair's nullhomotopy gives the second outer nullhomotopy. -/
def rightNullHomotopy : Homotopy (outerSpan α β γ) 0 :=
  (Homotopy.ofEq (outerSpan_right α β γ)).trans
    (((firstSecondNullHomotopy α (β ≫ γ)).compRight (second β γ)).trans
      (Homotopy.ofEq (by simp)))

/-- The left construction has the original first-map homotopy component. -/
theorem leftNullHomotopy_hom (i j : ℤ) :
    (leftNullHomotopy α β γ).hom i j =
      (first α β).f i ≫ homotopyComponent (α ≫ β) γ i j := by
  simp [leftNullHomotopy, firstSecondNullHomotopy, compositeNullHomotopy]

/-- The right construction has the original last-map homotopy component. -/
theorem rightNullHomotopy_hom (i j : ℤ) :
    (rightNullHomotopy α β γ).hom i j =
      homotopyComponent α (β ≫ γ) i j ≫ (second β γ).f j := by
  simp [rightNullHomotopy, firstSecondNullHomotopy, compositeNullHomotopy]

/-- In adjacent degrees the left construction retains exactly the β-coordinate. -/
theorem leftNullHomotopy_adjacent (i j : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i) :
    (leftNullHomotopy α β γ).hom i j =
      homotopyCofiber.sndX α i ≫ β.f i ≫ homotopyCofiber.inlX γ i j hji := by
  rw [leftNullHomotopy_hom, homotopyComponent_adjacent,
    ← Category.assoc, first_sndX, Category.assoc]

/-- The same adjacent coordinate is retained by the right construction. -/
theorem rightNullHomotopy_adjacent (i j : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i) :
    (rightNullHomotopy α β γ).hom i j =
      homotopyCofiber.sndX α i ≫ β.f i ≫ homotopyCofiber.inlX γ i j hji := by
  rw [rightNullHomotopy_hom, homotopyComponent_adjacent,
    Category.assoc, inlX_second]

/-- Both constructed octahedral nullhomotopies are exactly equal. -/
theorem nullHomotopy_coherence : leftNullHomotopy α β γ = rightNullHomotopy α β γ := by
  ext i j
  by_cases hji : (ComplexShape.down ℤ).Rel j i
  · rw [leftNullHomotopy_adjacent _ _ _ _ _ hji,
      rightNullHomotopy_adjacent _ _ _ _ _ hji]
  · rw [leftNullHomotopy_hom, rightNullHomotopy_hom,
      homotopyComponent_zero _ _ _ _ hji, homotopyComponent_zero _ _ _ _ hji,
      Limits.comp_zero, Limits.zero_comp]

end HomologicalComplex.CofiberOctahedral
