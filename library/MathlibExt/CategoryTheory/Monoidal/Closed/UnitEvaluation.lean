/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# The original closed unit evaluation

The chosen closed unit comparison retains the original left unitor and evaluation.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
universe uC vC uV vV
open CategoryTheory MonoidalCategory
open scoped MonoidalClosed

/- The characteristic below retains its original name and proof from
EnrichedAdjunctionValue.lean (historical authors: @toskua, Avocado). -/
namespace CategoryTheory.EnrichedAdjunctionHom.UnitValue

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [Closed (𝟙_ V)]

/-- The canonical closed-unit map uncurries to the actual left unitor. -/
theorem unitNatIso_hom_uncurry (Y : V) :
    MonoidalClosed.uncurry (MonoidalClosed.unitNatIso.hom.app Y) = (λ_ Y).hom := by
  simpa [MonoidalClosed.uncurry_eq, MonoidalClosed.unitNatIso] using
    (conjugateEquiv_counit (Adjunction.id (C := V)) (ihom.adjunction (𝟙_ V))
      (leftUnitorNatIso V).hom Y)

end CategoryTheory.EnrichedAdjunctionHom.UnitValue

namespace CategoryTheory.MonoidalClosed.UnitEvaluation
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Closed (𝟙_ C)]

/-- The original public inverse API is the curry of the canonical closed-unit characteristic. -/
theorem inverse (Y : C) :
    MonoidalClosed.unitNatIso.hom.app Y = MonoidalClosed.curry (λ_ Y).hom := by
  apply MonoidalClosed.uncurry_injective
  rw [CategoryTheory.EnrichedAdjunctionHom.UnitValue.unitNatIso_hom_uncurry,
    MonoidalClosed.uncurry_curry]

/-- Its complete forward map is the original unit-Hom evaluation and
actual left unitor, with no alternative closed or unit data. -/
theorem forward (Y : C) :
    (MonoidalClosed.unitIsoSelf (X := Y)).hom =
      (λ_ ((ihom (𝟙_ C)).obj Y)).inv ≫ (ihom.ev (𝟙_ C)).app Y := by
  exact CategoryTheory.conjugateEquiv_adjunction_id (ihom.adjunction (𝟙_ C))
    (leftUnitorNatIso C).inv Y

/-- Every complete map to the chosen unit cotensor evaluates by its
actual ordinary closed transpose, preserving the original unit comparison. -/
theorem map {X Y : C} (g : X ⟶ (ihom (𝟙_ C)).obj Y) :
    g ≫ (MonoidalClosed.unitIsoSelf (X := Y)).hom =
      (λ_ X).inv ≫ MonoidalClosed.uncurry g := by
  rw [forward Y, leftUnitor_inv_naturality_assoc, MonoidalClosed.uncurry_eq]

end CategoryTheory.MonoidalClosed.UnitEvaluation
