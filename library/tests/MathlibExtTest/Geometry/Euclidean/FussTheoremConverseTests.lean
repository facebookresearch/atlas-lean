/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Geometry.Euclidean.FussTheoremConverse

/-! # Tests for Fuss's theorem and its converse -/

open EuclideanGeometry EuclideanGeometry.Sphere

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private local instance instFactFinrankPlane : Fact (Module.finrank ℝ Plane = 2) :=
  ⟨by simp⟩

private noncomputable def pt2 (x y : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

-- 1. Concentric square (R = √2, r = 1, x = 0): satisfies Fuss's relation with equality
-- √2 * r = R, and any prescribed vertex on the outer circle extends to a bicentric quad.
example :
    let outer : Sphere Plane := ⟨pt2 0 0, Real.sqrt 2⟩
    let inner : Sphere Plane := ⟨pt2 0 0, 1⟩
    let a : Plane := pt2 (Real.sqrt 2) 0
    a ∈ outer ∧
      ∃ b c d p : Plane, Function.Injective ![a, b, c, d] ∧
        b ∈ outer ∧ c ∈ outer ∧ d ∈ outer ∧ Sbtw ℝ a p c ∧ Sbtw ℝ b p d ∧
        inner.IsQuadrilateralIncircle a b c d := by
  dsimp only
  set outer : Sphere Plane := ⟨pt2 0 0, Real.sqrt 2⟩
  set inner : Sphere Plane := ⟨pt2 0 0, 1⟩
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ha : pt2 (Real.sqrt 2) 0 ∈ outer := by
    rw [mem_sphere, dist_eq_norm_vsub Plane]
    have hsq : ‖pt2 (Real.sqrt 2) 0 - pt2 0 0‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [pt2, Fin.sum_univ_two, hsq2]
    dsimp only [outer]
    rw [vsub_eq_sub]
    nlinarith [norm_nonneg (pt2 (Real.sqrt 2) 0 - pt2 0 0)]
  have hrel : 1 / (outer.radius - dist inner.center outer.center) ^ 2 +
      1 / (outer.radius + dist inner.center outer.center) ^ 2 = 1 / inner.radius ^ 2 := by
    simp only [outer, inner, dist_self, sub_zero, add_zero, hsq2]
    norm_num
  have hinc : dist inner.center outer.center + inner.radius < outer.radius := by
    simp only [outer, inner, dist_self, zero_add]
    have h12 : (1 : ℝ) < Real.sqrt 2 := by nlinarith
    linarith
  have h := (fuss_theorem_and_converse outer inner).2 (by norm_num) hinc hrel
  exact ⟨ha, h.2 _ ha⟩

-- 2. Non-concentric bicentric circles: R = 5, x = 1, r = 24 / √52, with a prescribed
-- off-axis vertex a = (3, 4) on the outer circle (3² + 4² = 25).
example :
    let outer : Sphere Plane := ⟨pt2 0 0, 5⟩
    let inner : Sphere Plane := ⟨pt2 1 0, 24 / Real.sqrt 52⟩
    let a : Plane := pt2 3 4
    a ∈ outer ∧
      ∃ b c d p : Plane, Function.Injective ![a, b, c, d] ∧
        b ∈ outer ∧ c ∈ outer ∧ d ∈ outer ∧ Sbtw ℝ a p c ∧ Sbtw ℝ b p d ∧
        inner.IsQuadrilateralIncircle a b c d := by
  dsimp only
  set outer : Sphere Plane := ⟨pt2 0 0, 5⟩
  set inner : Sphere Plane := ⟨pt2 1 0, 24 / Real.sqrt 52⟩
  have hsq52 : Real.sqrt 52 ^ 2 = 52 := Real.sq_sqrt (by norm_num)
  have hsq52_pos : 0 < Real.sqrt 52 := Real.sqrt_pos.mpr (by norm_num)
  have hdist : dist inner.center outer.center = 1 := by
    rw [dist_eq_norm_vsub Plane]
    have hsq : ‖pt2 1 0 - pt2 0 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [pt2, Fin.sum_univ_two]
    dsimp only [outer, inner]
    rw [vsub_eq_sub]
    nlinarith [norm_nonneg (pt2 1 0 - pt2 0 0)]
  have ha : pt2 3 4 ∈ outer := by
    rw [mem_sphere, dist_eq_norm_vsub Plane]
    have hsq : ‖pt2 3 4 - pt2 0 0‖ ^ 2 = 25 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [pt2, Fin.sum_univ_two]
      norm_num
    dsimp only [outer]
    rw [vsub_eq_sub]
    nlinarith [norm_nonneg (pt2 3 4 - pt2 0 0)]
  have hrel : 1 / (outer.radius - dist inner.center outer.center) ^ 2 +
      1 / (outer.radius + dist inner.center outer.center) ^ 2 = 1 / inner.radius ^ 2 := by
    rw [hdist]
    change 1 / ((5 : ℝ) - 1) ^ 2 + 1 / ((5 : ℝ) + 1) ^ 2 = 1 / (24 / Real.sqrt 52) ^ 2
    rw [div_pow, hsq52]
    norm_num
  have hinc : dist inner.center outer.center + inner.radius < outer.radius := by
    rw [hdist]
    change 1 + 24 / Real.sqrt 52 < 5
    have h6 : (6 : ℝ) < Real.sqrt 52 := by nlinarith
    have hlt : 24 / Real.sqrt 52 < 4 := by
      rw [div_lt_iff₀ hsq52_pos]
      linarith
    linarith
  have hr : 0 < inner.radius := by change 0 < 24 / Real.sqrt 52; positivity
  have h := (fuss_theorem_and_converse outer inner).2 hr hinc hrel
  exact ⟨ha, h.2 _ ha⟩

-- 3. Forward direction / sharpness: concentric circles with R = 1, r = 1, x = 0 violate
-- √2 * r ≤ R (and Fuss's relation), so no bicentric quadrilateral exists.
example :
    let outer : Sphere Plane := ⟨pt2 0 0, 1⟩
    let inner : Sphere Plane := ⟨pt2 0 0, 1⟩
    ¬ ∃ a ∈ outer, ∃ b c d p : Plane, Function.Injective ![a, b, c, d] ∧
        b ∈ outer ∧ c ∈ outer ∧ d ∈ outer ∧ Sbtw ℝ a p c ∧ Sbtw ℝ b p d ∧
        inner.IsQuadrilateralIncircle a b c d := by
  dsimp only
  intro hex
  have h := (fuss_theorem_and_converse ⟨pt2 0 0, 1⟩ ⟨pt2 0 0, 1⟩).1 hex
  have hle : Real.sqrt 2 * 1 ≤ 1 := h.2.2.2
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

-- 4. Sharpness of the reciprocal relation: R = 5, x = 1, r = 2 satisfy r > 0 and
-- x + r = 3 < 5 = R, yet violate Fuss's relation so no bicentric quadrilateral exists.
example :
    let outer : Sphere Plane := ⟨pt2 0 0, 5⟩
    let inner : Sphere Plane := ⟨pt2 1 0, 2⟩
    0 < inner.radius ∧ dist inner.center outer.center + inner.radius < outer.radius ∧
      ¬ ∃ a ∈ outer, ∃ b c d p : Plane, Function.Injective ![a, b, c, d] ∧
        b ∈ outer ∧ c ∈ outer ∧ d ∈ outer ∧ Sbtw ℝ a p c ∧ Sbtw ℝ b p d ∧
        inner.IsQuadrilateralIncircle a b c d := by
  dsimp only
  set outer : Sphere Plane := ⟨pt2 0 0, 5⟩
  set inner : Sphere Plane := ⟨pt2 1 0, 2⟩
  have hdist : dist inner.center outer.center = 1 := by
    rw [dist_eq_norm_vsub Plane]
    have hsq : ‖pt2 1 0 - pt2 0 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [pt2, Fin.sum_univ_two]
    dsimp only [outer, inner]
    rw [vsub_eq_sub]
    nlinarith [norm_nonneg (pt2 1 0 - pt2 0 0)]
  refine ⟨by norm_num, by rw [hdist]; norm_num, ?_⟩
  intro hex
  have h := (fuss_theorem_and_converse outer inner).1 hex
  have hid := h.2.2.1
  rw [hdist] at hid
  norm_num [outer, inner] at hid
