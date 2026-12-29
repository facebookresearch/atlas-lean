/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.RayCrossing
import Mathlib.Tactic

open MathlibExt.Geometry.OctahedralWinding
open Set

open Complex

example : ∃ t ∈ Ioo (0 : ℝ) 3, 0 < (turn t * I).re ∧ (turn t * I).im = 0 := by
  obtain ⟨t, ht, h⟩ := ray_cross (z := I) (by simp)
  exact ⟨t, ht, (h t (Ioo_subset_Icc_self ht)).mpr rfl⟩

example (s : ℝ) : turn (s + 3) = turn s := by simp [turn_add]

example : HasDerivAt (fun t => (turn t * I).im) 0 0 := by simpa using turn_deriv I 0
