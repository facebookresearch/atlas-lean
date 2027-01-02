/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.CommSq

/-!
# Data for a restriction followed by a coefficient map
-/

public section

namespace CategoryTheory.Functor

/-- Three objects of `E`, the arrows `restriction`, `coefficient` and `composite` between them, and
the equation `composite = restriction ≫ coefficient`. `CategoryTheory.Factorisation` is the same
equation for a given composite; here the composite is part of the data. -/
structure CoefficientRestrictionMaps (E : Type*) [Category* E] where
  source : E
  pulled : E
  target : E
  restriction : source ⟶ pulled
  coefficient : pulled ⟶ target
  composite : source ⟶ target
  composition : composite = restriction ≫ coefficient

namespace CoefficientRestrictionMaps

variable {C : Type*} [Category* C]
variable {D : Type*} [Category* D]
variable {E : Type*} [Category* E]

/-- Retain the native composition equation at the same mapped objects and arrows. -/
@[expose]
def ofFunctor (R : C ⥤ D) (H : D ⥤ E) {K L M : C} {S : D}
    (z : S ⟶ R.obj K) (p : K ⟶ L) (t : L ⟶ M)
    (h : H.map (z ≫ R.map (p ≫ t)) = H.map (z ≫ R.map p) ≫ H.map (R.map t)) :
    CoefficientRestrictionMaps E where
  source := H.obj S
  pulled := H.obj (R.obj L)
  target := H.obj (R.obj M)
  restriction := H.map (z ≫ R.map p)
  coefficient := H.map (R.map t)
  composite := H.map (z ≫ R.map (p ≫ t))
  composition := h

end CoefficientRestrictionMaps

/-- Three objects of `E` with arrows to the source, pulled and target objects of `m`, and two arrows
between them. No equation is part of the data. -/
structure CoefficientRestrictionUnits {E : Type*} [Category* E]
    (m : CoefficientRestrictionMaps E) where
  sourceSections : E
  pulledSections : E
  targetSections : E
  sourceUnit : sourceSections ⟶ m.source
  pulledUnit : pulledSections ⟶ m.pulled
  targetUnit : targetSections ⟶ m.target
  restriction : sourceSections ⟶ pulledSections
  coefficient : pulledSections ⟶ targetSections

namespace CoefficientRestrictionUnits

variable {E : Type*} [Category* E]
variable {m : CoefficientRestrictionMaps E}

/-- Paste the unit equations at the stored coefficient-category arrows. This is
`CategoryTheory.CommSq.horiz_comp` for the two unit squares. -/
theorem paste (u : CoefficientRestrictionUnits m)
    (h₁ : u.sourceUnit ≫ m.restriction = u.restriction ≫ u.pulledUnit)
    (h₂ : u.pulledUnit ≫ m.coefficient = u.coefficient ≫ u.targetUnit) :
    u.sourceUnit ≫ m.composite = u.restriction ≫ u.coefficient ≫ u.targetUnit := by
  rw [m.composition, ← Category.assoc u.restriction]
  exact (CommSq.horiz_comp ⟨h₁.symm⟩ ⟨h₂.symm⟩).w.symm

end CoefficientRestrictionUnits

end CategoryTheory.Functor
