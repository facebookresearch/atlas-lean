/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Convex.GeometricDilation
import MathlibExt.Geometry.Convex.CubeCovering
import Mathlib.Tactic.NormNum

/-! # Tests for geometric distance up to translation and dilation -/

open Set ConvexCovering GeometricDilation

-- Translate independently on either side of a nontrivial dilation.
example (K : Set (EuclideanSpace ℝ (Fin 2))) (x y : EuclideanSpace ℝ (Fin 2)) :
    1 ∈ feasible K ((fun u ↦ (2 : ℝ) • (u + x) - y) '' K) := by
  refine ⟨2⁻¹, 2, by norm_num, by norm_num, by norm_num, x, y, ?_, ?_⟩ <;>
    simp only [inv_inv, ← image_smul, image_image, sub_add_cancel, Subset.rfl]

-- Zero cannot be the product of two admissible factors.
example (K T : Set (EuclideanSpace ℝ (Fin 1))) : 0 ∉ feasible K T := by
  rintro ⟨a, b, ha, hb, h, _⟩
  exact (mul_pos ha hb).ne h

-- In dimension one the two identity inclusions give a feasible upper bound for the cube.
example :
    let K := coordinateCube 1
    let h := coordinateCube_isConvexBody 1
    distance le_rfl K K h h ∈ Icc 0 1 := by
  intro K h
  obtain ⟨mem, _, glb⟩ := rules le_rfl K K h h
  constructor
  · apply glb.2
    intro r hr
    obtain ⟨a, b, ha, hb, rfl, _⟩ := (mem r).mp hr
    exact (mul_pos ha hb).le
  · apply glb.1
    refine (mem 1).mpr ⟨1, 1, zero_lt_one, zero_lt_one, (one_mul 1).symm, 0, 0, ?_, ?_⟩
    · exact fun u hu ↦ ⟨u, hu, by simp⟩
    · exact fun v hv ↦ ⟨v, hv, by simp⟩
