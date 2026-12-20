/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Octahedral.HomologyFaces
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.ClassLifting

/-!
# Projective original-class lifts through the octahedral faces

A class from a projective original source whose outer composition
boundary vanishes lifts into the cofiber of the full triple. The actual
associator and second face then produce a class in the cofiber of β≫γ
with the same final readout. The face equality proves this readout;
no expected intermediate lift or square is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberOctahedral

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex.CofiberComposition

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B E K : ChainComplex C ℤ} (α : A ⟶ B) (β : B ⟶ E) (γ : E ⟶ K)
variable {P : C} [Projective P] (i : ℤ)

/-- The actual associator and second map produce the intermediate cofiber class. -/
def liftIntermediate (b : P ⟶ (homotopyCofiber γ).homology i)
    (hb : b ≫ boundary (α ≫ β) γ i = 0) :
    P ⟶ (homotopyCofiber (β ≫ γ)).homology i :=
  liftClass (α ≫ β) γ i b hb ≫ homologyMap (associatorIso α β γ).hom i ≫
    homologyMap (second α (β ≫ γ)) i

/-- The final octahedral face retains the same original target class. -/
@[reassoc] theorem liftIntermediate_second (b : P ⟶ (homotopyCofiber γ).homology i)
    (hb : b ≫ boundary (α ≫ β) γ i = 0) :
    liftIntermediate α β γ i b hb ≫ homologyMap (second β γ) i = b := by
  unfold liftIntermediate
  rw [Category.assoc, Category.assoc, second_homology_face, liftClass_second (α ≫ β) γ i b hb]

/-- The intermediate lift has its actual zero final-pair boundary. -/
theorem liftIntermediate_boundary_zero (b : P ⟶ (homotopyCofiber γ).homology i)
    (hb : b ≫ boundary (α ≫ β) γ i = 0) :
    b ≫ boundary β γ i = 0 := by
  rw [← liftIntermediate_second α β γ i b hb, Category.assoc,
    second_boundary_zero, Limits.comp_zero]

/-- The intermediate original class exists from the outer obstruction alone. -/
theorem original_intermediate_lift_exists (b : P ⟶ (homotopyCofiber γ).homology i)
    (hb : b ≫ boundary (α ≫ β) γ i = 0) :
    ∃ x : P ⟶ (homotopyCofiber (β ≫ γ)).homology i,
      x ≫ homologyMap (second β γ) i = b :=
  ⟨liftIntermediate α β γ i b hb, liftIntermediate_second α β γ i b hb⟩

/-- Precomposing the intermediate lift retains the same final octahedral value. -/
theorem liftIntermediate_precomp {Q : C} (u : Q ⟶ P)
    (b : P ⟶ (homotopyCofiber γ).homology i)
    (hb : b ≫ boundary (α ≫ β) γ i = 0) :
    (u ≫ liftIntermediate α β γ i b hb) ≫ homologyMap (second β γ) i = u ≫ b := by
  rw [Category.assoc, liftIntermediate_second]

end HomologicalComplex.CofiberOctahedral
