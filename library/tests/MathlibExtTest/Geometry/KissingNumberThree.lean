/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.KissingNumberThree
import Mathlib.Tactic.NormNum

/-!
# Tests for the three-dimensional kissing number

The maximum gives an attained configuration of twelve points and excludes configurations of
thirteen points.
-/

namespace MathlibExtTest.Geometry.KissingNumberThree

open MathlibExt.Geometry.SphericalCode
open MathlibExt.Geometry.KissingNumberThreeWanted

example :
    ∃ C : Finset (EuclideanSpace ℝ (Fin 3)),
      IsSphericalCode (1 / 2) C ∧ C.card = 12 := by
  obtain ⟨C, hC, hcard⟩ := exists_card_eq_sphericalCodeMaximum 3 (s := 1 / 2) (by norm_num)
  rw [sphericalCodeMaximum_three_half] at hcard
  exact ⟨C, hC, by exact_mod_cast hcard⟩

example (C : Finset (EuclideanSpace ℝ (Fin 3))) (hc : C.card = 13) :
    ¬ IsSphericalCode (1 / 2) C := by
  intro hC
  have hbound := (sphericalCodeMaximum_le_iff.mp sphericalCodeMaximum_three_half.le) C hC
  rw [hc] at hbound
  norm_num at hbound

end MathlibExtTest.Geometry.KissingNumberThree
