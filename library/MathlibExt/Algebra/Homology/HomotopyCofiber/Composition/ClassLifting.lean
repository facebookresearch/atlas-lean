/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.Exactness
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Projective-source lifting in the composition rows

For a fixed projective source P, a class in the cofiber of β lifts through
the second composition map exactly when its composition boundary is
zero. The lift is computed by the native factorization through the
kernel of this boundary and the epimorphic kernel lift of the exact
middle row. The two other local rows give the corresponding adjacent
lifting statements. Projectivity is local to P and is not assumed for
any cofiber or coefficient image.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberComposition

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B E : ChainComplex C ℤ} (α : A ⟶ B) (β : B ⟶ E)
variable {P : C} [Projective P]

/-- The actual second map lifts to the kernel of the composition boundary. -/
def kernelSecond (i : ℤ) :
    (homotopyCofiber (α ≫ β)).homology i ⟶ kernel (boundary α β i) :=
  kernel.lift (boundary α β i) (homologyMap (second α β) i) (second_boundary_zero α β i)

/-- The original second-map values are retained by the kernel inclusion. -/
@[reassoc] theorem kernelSecond_ι (i : ℤ) :
    kernelSecond α β i ≫ kernel.ι (boundary α β i) = homologyMap (second α β) i :=
  kernel.lift_ι _ _ _

/-- Exactness makes the actual second kernel lift epimorphic. -/
instance kernelSecond_epi (i : ℤ) : Epi (kernelSecond α β i) :=
  (middleRow_exact α β i).epi_kernelLift

/-- A class with zero boundary has its computed lift from the projective original source. -/
def liftClass (i : ℤ) (b : P ⟶ (homotopyCofiber β).homology i)
    (hb : b ≫ boundary α β i = 0) :
    P ⟶ (homotopyCofiber (α ≫ β)).homology i :=
  Projective.factorThru (kernel.lift (boundary α β i) b hb) (kernelSecond α β i)

/-- The computed lift has the exact original class value. -/
@[reassoc] theorem liftClass_second (i : ℤ)
    (b : P ⟶ (homotopyCofiber β).homology i) (hb : b ≫ boundary α β i = 0) :
    liftClass α β i b hb ≫ homologyMap (second α β) i = b := by
  unfold liftClass
  rw [← kernelSecond_ι, ← Category.assoc, Projective.factorThru_comp, kernel.lift_ι]

/-- Zero boundary is precisely the lifting obstruction for a projective original source. -/
theorem liftClass_iff (i : ℤ) (b : P ⟶ (homotopyCofiber β).homology i) :
    (∃ x : P ⟶ (homotopyCofiber (α ≫ β)).homology i,
      x ≫ homologyMap (second α β) i = b) ↔ b ≫ boundary α β i = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [Category.assoc, second_boundary_zero, Limits.comp_zero]
  · intro hb
    exact ⟨liftClass α β i b hb, liftClass_second α β i b hb⟩

/-- A class killed by the predecessor first map lifts through the boundary. -/
theorem lift_boundary_of_first_zero (i : ℤ)
    (b : P ⟶ (homotopyCofiber α).homology (i - 1))
    (hb : b ≫ homologyMap (first α β) (i - 1) = 0) :
    ∃ x : P ⟶ (homotopyCofiber β).homology i, x ≫ boundary α β i = b := by
  let k := kernel.lift (homologyMap (first α β) (i - 1))
    (boundary α β i) (boundary_first_zero α β i)
  letI : Epi k := (rightRow_exact α β i).epi_kernelLift
  let z := kernel.lift (homologyMap (first α β) (i - 1)) b hb
  refine ⟨Projective.factorThru z k, ?_⟩
  have hk : k ≫ kernel.ι (homologyMap (first α β) (i - 1)) = boundary α β i :=
    kernel.lift_ι _ _ _
  rw [← hk, ← Category.assoc, Projective.factorThru_comp, kernel.lift_ι]

/-- A predecessor class killed by the second map lifts through the first map. -/
theorem lift_first_of_second_zero (i : ℤ)
    (b : P ⟶ (homotopyCofiber (α ≫ β)).homology (i - 1))
    (hb : b ≫ homologyMap (second α β) (i - 1) = 0) :
    ∃ x : P ⟶ (homotopyCofiber α).homology (i - 1),
      x ≫ homologyMap (first α β) (i - 1) = b := by
  let k := kernel.lift (homologyMap (second α β) (i - 1))
    (homologyMap (first α β) (i - 1)) (first_second_homology_zero α β (i - 1))
  letI : Epi k := (leftRow_exact α β i).epi_kernelLift
  let z := kernel.lift (homologyMap (second α β) (i - 1)) b hb
  refine ⟨Projective.factorThru z k, ?_⟩
  have hk : k ≫ kernel.ι (homologyMap (second α β) (i - 1)) =
      homologyMap (first α β) (i - 1) := kernel.lift_ι _ _ _
  rw [← hk, ← Category.assoc, Projective.factorThru_comp, kernel.lift_ι]

/-- Precomposing a class lift retains the actual lifted value. -/
theorem liftClass_precomp {Q : C} (u : Q ⟶ P) (i : ℤ)
    (b : P ⟶ (homotopyCofiber β).homology i) (hb : b ≫ boundary α β i = 0) :
    (u ≫ liftClass α β i b hb) ≫ homologyMap (second α β) i = u ≫ b := by
  rw [Category.assoc, liftClass_second]

end HomologicalComplex.CofiberComposition
