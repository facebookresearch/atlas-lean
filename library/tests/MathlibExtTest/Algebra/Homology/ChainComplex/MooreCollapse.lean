/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.ChainComplex.MooreCollapse.Obstruction
import Mathlib.Tactic

/-!
# Examples of the Moore product collapse
-/

noncomputable section
open CategoryTheory HomologicalComplex ChainComplex.MooreCollapse
namespace MooreCollapseTest

-- Odd lower degree: the two terms add. The source generator and its image have order six.
example : mixed 6 1 = upperLeft 6 1 + upperRight 6 1 := by
  change _ + (1 : ℤ) • _ = _; rw [one_zsmul]
example : addOrderOf (sourceClass 6 1 (by decide) 1) = 6 := source_order ..
example : sourceClass 6 1 (by decide) 3 ≠ 0 := by rw [ne_eq, source_zero]; decide
example : targetClass 6 1 (by decide) 12 = 0 := (target_zero ..).mpr (by decide)
example : ∀ k, homologyMap (collapse 6 1) k = 0 := collapse_homology 6 1 (by decide)
example : homologyMap (induced 6 1) 3 ≠ 0 := detected 6 1 (by decide) (by decide)

-- Even lower degree: the second mixed summand changes sign, but the surviving mark does not.
example : mixed 6 2 = upperLeft 6 2 - upperRight 6 2 := by
  change _ + (-1 : ℤ) • _ = _; rw [neg_one_zsmul, sub_eq_add_neg]
example : (square 6 2).d 6 5 (topCell 6 2) = (-6 : ℤ) • mixed 6 2 := top_d ..
example : residue 6 2 (by decide) (homologyMap (induced 6 2) 5
    (sourceClass 6 2 (by decide) (-2))) = 4 :=
  (residue_image 6 2 (by decide) (-2)).trans (by decide)
example : addOrderOf (homologyMap (induced 6 2) 5 (sourceClass 6 2 (by decide) 1)) = 6 := by
  rw [← (residue 6 2 (by decide)).addOrderOf_eq, residue_image, Int.cast_one, ZMod.addOrderOf_one]

-- The algebraic edge cases do not give the claimed obstruction for degree-one attachment.
example : sourceClass 1 3 (by decide) 1 = 0 := (source_zero ..).mpr (one_dvd _)
example : sourceClass 0 3 (by decide) 1 ≠ 0 := by rw [ne_eq, source_zero]; decide
example : addOrderOf (sourceClass 0 3 (by decide) 1) = 0 := source_order ..

-- It already fails on the full subcategory with only these two cellular complexes.
private abbrev pair : ObjectProperty (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  fun K => K = moore 2 1 ∨ K = sphere 1

example (F : GradedObject ℕ (ModuleCat.{0} ℤ) ⥤ ModuleCat.{0} ℤ) :
    ¬ Nonempty ((pair.ι ⋙ gradedHomologyFunctor (ModuleCat ℤ) (.down ℕ) ⋙ F) ≅
      (pair.ι ⋙ productHomology 2 1)) :=
  no_factorization 2 1 (by decide) (by decide) pair (.inl rfl) (.inr rfl) F

end MooreCollapseTest
