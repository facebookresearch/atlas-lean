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
# Morphism coordinates over ZMod eight

Two split-row morphisms have ordered composite defects zero and
twice the identity, so they do not commute. Identity endpoints with
identity defect give an isomorphism whose inverse defect is minus
the identity. Scalar four kills a nonzero defect; scalar three
reflects its vanishing.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OriginalSplittingZModEightMorphismControls

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open CategoryTheory.ShortComplex.Splitting
open OriginalSplittingZModEightDifferenceControls

/-- The coordinate morphism with first endpoint identity, last endpoint zero and defect
identity. -/
def first : S ⟶ S := homMk initial initial (𝟙 V) 0 (𝟙 V)

/-- The coordinate morphism with first endpoint zero, last endpoint identity and defect
identity. -/
def secondMap : S ⟶ S := homMk initial initial 0 (𝟙 V) (𝟙 V)

/-- The first ordered composite has zero defect. -/
theorem first_second_defect_zero :
    sourceDefect initial initial (first ≫ secondMap) = 0 := by
  rw [first, secondMap, sourceDefect_comp,
    sourceDefect_homMk, sourceDefect_homMk]
  change (𝟙 V) ≫ 0 + 0 ≫ (𝟙 V) = 0
  simp only [Limits.comp_zero, Limits.zero_comp, add_zero]

/-- The reverse ordered composite has twice-identity defect. -/
theorem second_first_defect_twice :
    sourceDefect initial initial (secondMap ≫ first) = twice := by
  rw [first, secondMap, sourceDefect_comp,
    sourceDefect_homMk, sourceDefect_homMk]
  change (𝟙 V) ≫ (𝟙 V) + (𝟙 V) ≫ (𝟙 V) = twice
  rw [Category.id_comp]
  rfl

/-- The two coordinate morphisms do not commute. -/
theorem original_source_maps_do_not_commute : first ≫ secondMap ≠ secondMap ≫ first := by
  intro h
  have hd := congrArg (sourceDefect initial initial) h
  rw [first_second_defect_zero, second_first_defect_twice] at hd
  exact twice_ne_zero hd.symm

/-- The coordinate endomorphism with identity endpoints and identity defect. -/
def unipotent : S ⟶ S := homMk initial initial (𝟙 V) (𝟙 V) (𝟙 V)

/-- The isomorphism with identity endpoints and identity defect. -/
def unipotentIso : S ≅ S :=
  isoMk initial initial (Iso.refl V) (Iso.refl V) (𝟙 V)

/-- The forward map of the coordinate isomorphism is the unipotent endomorphism. -/
theorem unipotentIso_hom : unipotentIso.hom = unipotent := rfl

/-- The unipotent coordinate endomorphism is invertible. -/
theorem unipotent_isIso : IsIso unipotent := by
  rw [← unipotentIso_hom]
  infer_instance

/-- The unipotent endomorphism has identity defect. -/
theorem unipotent_defect : sourceDefect initial initial unipotent = 𝟙 V :=
  sourceDefect_homMk initial initial (𝟙 V) (𝟙 V) (𝟙 V)

/-- Its inverse has negative-identity defect. -/
theorem unipotent_inverse_defect :
    sourceDefect initial initial unipotentIso.inv = -(𝟙 V) := by
  change sourceDefect initial initial
    (homMk initial initial (𝟙 V) (𝟙 V)
      (inverseDefect (Iso.refl V) (Iso.refl V) (𝟙 V))) = _
  rw [sourceDefect_homMk]
  change -((𝟙 V) ≫ (𝟙 V) ≫ (𝟙 V)) = -(𝟙 V)
  rw [Category.id_comp, Category.id_comp]

/-- The coordinate endomorphism with identity endpoints and twice-identity defect. -/
def twiceDefectMap : S ⟶ S := homMk initial initial (𝟙 V) (𝟙 V) twice

/-- The twice-defect endomorphism has nonzero defect. -/
theorem twiceDefectMap_defect_ne_zero :
    sourceDefect initial initial twiceDefectMap ≠ 0 := by
  rw [twiceDefectMap, sourceDefect_homMk]
  exact twice_ne_zero

/-- Multiplication by four annihilates its nonzero defect. -/
theorem twiceDefectMap_defect_comp_four_zero :
    sourceDefect initial initial twiceDefectMap ≫ four = 0 := by
  rw [twiceDefectMap, sourceDefect_homMk, twice_comp_four_zero]

/-- Multiplication by three annihilates a defect exactly when it is zero. -/
theorem original_source_defect_comp_three_zero_iff (f : S ⟶ S) :
    sourceDefect initial initial f ≫ three = 0 ↔
      sourceDefect initial initial f = 0 := by
  calc
    sourceDefect initial initial f ≫ three = 0 ↔
        sourceDefect initial initial f ≫ three = 0 ≫ three := by
      rw [Limits.zero_comp]
    _ ↔ sourceDefect initial initial f = 0 := comp_three_eq_iff _ _

end OriginalSplittingZModEightMorphismControls
