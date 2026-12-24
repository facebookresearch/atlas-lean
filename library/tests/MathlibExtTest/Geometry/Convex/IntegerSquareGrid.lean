/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import MathlibExt.Geometry.Convex.IntegerSquareGrid

open MathlibExt.Geometry

/-- A grid corner with the upper endpoint on the second axis is included. -/
example : ((0, 1) : ℝ × ℝ) ∈ integerSquareGrid 1 := by
  refine ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), ?_⟩
  ext <;> norm_num

/-- Points with a negative coordinate are not included in the grid. -/
example : ((-1, 0) : ℝ × ℝ) ∉ integerSquareGrid 1 := by
  rintro ⟨p, hp⟩
  have he := congrArg Prod.fst hp
  change (p.1.val : ℝ) = -1 at he
  have hnonneg : (0 : ℝ) ≤ (p.1.val : ℝ) := Nat.cast_nonneg _
  rw [he] at hnonneg
  norm_num at hnonneg

/-- Empty and singleton hulls use the usual cardinalities, not a full-dimensional convention. -/
example : ((convexHull ℝ (∅ : Set (ℝ × ℝ))).extremePoints ℝ).ncard = 0 := by
  simp

example (p : ℝ × ℝ) : ((convexHull ℝ ({p} : Set (ℝ × ℝ))).extremePoints ℝ).ncard = 1 := by
  simp

/-- Adding an intermediate collinear point does not make it a hull vertex. -/
example (a b : ℝ × ℝ) (hne : a ≠ b) :
    let m := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    m ∉ (convexHull ℝ ({a, b, m} : Set (ℝ × ℝ))).extremePoints ℝ := by
  intro m hm
  obtain ⟨_, h⟩ := mem_extremePoints.mp hm
  have ha : a ∈ convexHull ℝ ({a, b, m} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ convexHull ℝ ({a, b, m} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
  have hmid : m ∈ openSegment ℝ a b :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  obtain ⟨ham, hbm⟩ := h a ha b hb hmid
  exact hne (ham.trans hbm.symm)
