/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Octahedral.HomotopyCoherence
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Homology faces of the constructed octahedron

Taking homology preserves the actual cofiber face identities and the
specified equality of outer nullhomotopies. Original classes have
the same direct and iterated first-face readout, while the outer span
acts by zero in every homology degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberOctahedral

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex.CofiberComposition

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B E K : ChainComplex C ℤ}
variable (α : A ⟶ B) (β : B ⟶ E) (γ : E ⟶ K) (i : ℤ)

/-- The original first face gives its exact homology equality. -/
@[reassoc] theorem first_homology_face :
    homologyMap (first α β) i ≫ homologyMap (first (α ≫ β) γ) i ≫
      homologyMap (associatorIso α β γ).hom i = homologyMap (first α (β ≫ γ)) i := by
  rw [← homologyMap_comp, ← homologyMap_comp, first_face]

/-- The original second face gives its exact homology equality. -/
@[reassoc] theorem second_homology_face :
    homologyMap (associatorIso α β γ).hom i ≫ homologyMap (second α (β ≫ γ)) i ≫
      homologyMap (second β γ) i = homologyMap (second (α ≫ β) γ) i := by
  rw [← homologyMap_comp, ← homologyMap_comp, second_face]

/-- The two central homology routes give the same actual cofiber square. -/
@[reassoc] theorem central_homology_face :
    homologyMap (first (α ≫ β) γ) i ≫ homologyMap (associatorIso α β γ).hom i ≫
      homologyMap (second α (β ≫ γ)) i =
    homologyMap (second α β) i ≫ homologyMap (first β γ) i := by
  rw [← homologyMap_comp, ← homologyMap_comp, ← homologyMap_comp, central_face]

/-- The actual outer three-map span acts by zero on homology. -/
theorem outerSpan_homology_zero : homologyMap (outerSpan α β γ) i = 0 := by
  simpa only [homologyMap_zero] using (leftNullHomotopy α β γ).homologyMap_eq i

/-- The iterated original first and final second maps have zero homology composition. -/
theorem first_first_second_homology_zero :
    homologyMap (first α β) i ≫ homologyMap (first (α ≫ β) γ) i ≫
      homologyMap (second (α ≫ β) γ) i = 0 := by
  rw [← homologyMap_comp, ← homologyMap_comp]
  exact outerSpan_homology_zero α β γ i

/-- Both actual nullhomotopy paths induce the same zero homology map. -/
theorem outer_homology_routes_zero :
    homologyMap (outerSpan α β γ) i = 0 ∧
      homologyMap ((first α (β ≫ γ) ≫ second α (β ≫ γ)) ≫ second β γ) i = 0 := by
  constructor
  · exact outerSpan_homology_zero α β γ i
  · rw [← outerSpan_right]
    exact outerSpan_homology_zero α β γ i

/-- An original class has identical direct and iterated first-face values. -/
theorem original_class_first_face {P : C} (x : P ⟶ (homotopyCofiber α).homology i) :
    x ≫ homologyMap (first α β) i ≫ homologyMap (first (α ≫ β) γ) i ≫
      homologyMap (associatorIso α β γ).hom i =
    x ≫ homologyMap (first α (β ≫ γ)) i := by
  rw [first_homology_face]

/-- The original class is killed by the actual outer first-first-second span. -/
theorem original_class_outer_span_zero {P : C}
    (x : P ⟶ (homotopyCofiber α).homology i) :
    x ≫ homologyMap (first α β) i ≫ homologyMap (first (α ≫ β) γ) i ≫
      homologyMap (second (α ≫ β) γ) i = 0 := by
  rw [first_first_second_homology_zero, Limits.comp_zero]

end HomologicalComplex.CofiberOctahedral
