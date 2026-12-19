/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.OriginalSplittingZModEightDifferenceControls
public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingMorphismComposition
public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingMorphismIsomorphisms
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Ring

/-!
# Actual ZMod eight source-morphism and inverse-coordinate controls

The two actual native split-row source maps have different ordered
defect composites, namely zero and twice the endpoint identity. They
therefore do not commute. A source map with identity endpoints has a
concrete inverse from the original coordinate formula, despite its
nonzero defect. A coefficient4 endpoint map loses a nonzero original
defect coordinate, while coefficient3 reflects the original choices.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OriginalSplittingZModEightMorphismControls

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open CategoryTheory.ShortComplex.Splitting
open OriginalSplittingZModEightDifferenceControls

/-- The original first split-row source map retains identity, zero and identity coordinates. -/
def first : S ⟶ S := originalMorphism initial initial (𝟙 V) 0 (𝟙 V)

/-- The original second split-row source map retains zero, identity and identity coordinates. -/
def secondMap : S ⟶ S := originalMorphism initial initial 0 (𝟙 V) (𝟙 V)

/-- The original first-then-second composite has zero actual defect coordinate. -/
theorem first_second_defect_zero :
    originalSourceDefect initial initial (first ≫ secondMap) = 0 := by
  rw [first, secondMap, originalSourceDefect_comp,
    originalMorphism_defect, originalMorphism_defect]
  change (𝟙 V) ≫ 0 + 0 ≫ (𝟙 V) = 0
  simp only [Limits.comp_zero, Limits.zero_comp, add_zero]

/-- The original reversed composite has the actual twice-identity defect coordinate. -/
theorem second_first_defect_twice :
    originalSourceDefect initial initial (secondMap ≫ first) = twice := by
  rw [first, secondMap, originalSourceDefect_comp,
    originalMorphism_defect, originalMorphism_defect]
  change (𝟙 V) ≫ (𝟙 V) + (𝟙 V) ≫ (𝟙 V) = twice
  rw [Category.id_comp]
  rfl

/-- The actual original ZMod-eight split-row source maps do not commute. -/
theorem original_source_maps_do_not_commute : first ≫ secondMap ≠ secondMap ≫ first := by
  intro h
  have hd := congrArg (originalSourceDefect initial initial) h
  rw [first_second_defect_zero, second_first_defect_twice] at hd
  exact twice_ne_zero hd.symm

/-- The actual native source map with identity endpoints retains a nonzero identity defect. -/
def unipotent : S ⟶ S := originalMorphism initial initial (𝟙 V) (𝟙 V) (𝟙 V)

/-- The original identity-defect source map has an earned native coordinate inverse. -/
def unipotentIso : S ≅ S :=
  originalMorphismIso initial initial (Iso.refl V) (Iso.refl V) (𝟙 V)

/-- The actual original forward source map is the earned coordinate isomorphism map. -/
theorem unipotentIso_hom : unipotentIso.hom = unipotent := rfl

/-- The actual original source map is invertible despite its nonzero defect. -/
theorem unipotent_isIso : IsIso unipotent := by
  rw [← unipotentIso_hom]
  infer_instance

/-- The original forward identity-endpoint map retains its actual identity defect. -/
theorem unipotent_defect : originalSourceDefect initial initial unipotent = 𝟙 V :=
  originalMorphism_defect initial initial (𝟙 V) (𝟙 V) (𝟙 V)

/-- The actual original inverse has negative identity as its native defect coordinate. -/
theorem unipotent_inverse_defect :
    originalSourceDefect initial initial unipotentIso.inv = -(𝟙 V) := by
  change originalSourceDefect initial initial
    (originalMorphism initial initial (𝟙 V) (𝟙 V)
      (originalInverseDefect (Iso.refl V) (Iso.refl V) (𝟙 V))) = _
  rw [originalMorphism_defect]
  change -((𝟙 V) ≫ (𝟙 V) ≫ (𝟙 V)) = -(𝟙 V)
  rw [Category.id_comp, Category.id_comp]

/-- A genuine original source-defect coordinate survives as nonzero before coefficient four. -/
def twiceDefectMap : S ⟶ S := originalMorphism initial initial (𝟙 V) (𝟙 V) twice

/-- The actual original source map has the preformed nonzero twice-identity defect. -/
theorem twiceDefectMap_defect_ne_zero :
    originalSourceDefect initial initial twiceDefectMap ≠ 0 := by
  rw [twiceDefectMap, originalMorphism_defect]
  exact twice_ne_zero

/-- The actual coefficient four kills this original nonzero source-defect coordinate. -/
theorem twiceDefectMap_defect_comp_four_zero :
    originalSourceDefect initial initial twiceDefectMap ≫ four = 0 := by
  rw [twiceDefectMap, originalMorphism_defect, twice_comp_four_zero]

/-- The actual coefficient three reflects vanishing of every original source-defect coordinate. -/
theorem original_source_defect_comp_three_zero_iff (f : S ⟶ S) :
    originalSourceDefect initial initial f ≫ three = 0 ↔
      originalSourceDefect initial initial f = 0 := by
  calc
    originalSourceDefect initial initial f ≫ three = 0 ↔
        originalSourceDefect initial initial f ≫ three = 0 ≫ three := by
      rw [Limits.zero_comp]
    _ ↔ originalSourceDefect initial initial f = 0 := comp_three_eq_iff _ _

end OriginalSplittingZModEightMorphismControls
