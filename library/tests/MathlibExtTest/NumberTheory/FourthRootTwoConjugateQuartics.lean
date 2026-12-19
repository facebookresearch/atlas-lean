/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourthRootTwoConjugateQuartics
import Mathlib.Analysis.SpecialFunctions.Sqrt

#print axioms IntermediateField.fourth_root_two_conjugate_quartic_fields

open Complex IntermediateField
open scoped IntermediateField

-- A negative real fourth root of two.
private lemma neg_root : (-Real.sqrt (Real.sqrt 2)) ^ 4 = 2 := by
  rw [show (-Real.sqrt (Real.sqrt 2)) ^ 4 = (Real.sqrt (Real.sqrt 2) ^ 2) ^ 2 by ring,
    Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]

private noncomputable abbrev t : ℂ := ((-Real.sqrt (Real.sqrt 2) : ℝ) : ℂ)

-- Complex conjugation sends one field onto the other.
example : ℚ⟮(1+I)*t⟯.map (Complex.conjAe.restrictScalars ℚ).toAlgHom = ℚ⟮(1-I)*t⟯ :=
  (fourth_root_two_conjugate_quartic_fields _ neg_root).2.2.1

-- The two fields are distinct.
example : ℚ⟮(1+I)*t⟯ ≠ ℚ⟮(1-I)*t⟯ :=
  (fourth_root_two_conjugate_quartic_fields _ neg_root).2.2.2.2.1

-- Their meet and join.
example : ℚ⟮(1+I)*t⟯ ⊓ ℚ⟮(1-I)*t⟯ = ℚ⟮I*t^2⟯ ∧
    ℚ⟮(1+I)*t⟯ ⊔ ℚ⟮(1-I)*t⟯ = adjoin ℚ {t, I} :=
  (fourth_root_two_conjugate_quartic_fields _ neg_root).2.2.2.2.2
