/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LongLeggedA

/-! # Tests for the maximum region count of long-legged A's -/

open MetaMathlibExt

-- With no A's the formula gives the one region of the whole plane.
example : (9 * 0 ^ 2 - 5 * 0 + 2) / 2 = planeRegionCount ∅ := by
  rw [planeRegionCount_empty]
  norm_num

-- A single long-legged A cuts the plane into at most three regions.
example (c u₁ u₂ : ℝ × ℝ) (a b : ℝ) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    planeRegionCount ((fun s : ℝ => c + s • u₁) '' Set.Ici 0 ∪
      (fun s : ℝ => c + s • u₂) '' Set.Ici 0 ∪ segment ℝ (c + a • u₁) (c + b • u₂)) ≤ 3 := by
  have h := (isGreatest_planeRegionCount_longLeggedA 1).2
    ⟨fun _ => c, fun _ => u₁, fun _ => u₂, fun _ => a, fun _ => b,
      fun _ => ⟨hu₁, hu₂, ha, hb⟩, rfl⟩
  rw [Set.iUnion_const] at h
  exact h.trans (by norm_num)

-- Some two long-legged A's cut the plane into fourteen regions.
example : ∃ (c u₁ u₂ : Fin 2 → ℝ × ℝ) (a b : Fin 2 → ℝ),
    (∀ i, u₁ i ≠ 0 ∧ u₂ i ≠ 0 ∧ 0 < a i ∧ 0 < b i) ∧
      14 = planeRegionCount (⋃ i, ((fun s : ℝ => c i + s • u₁ i) '' Set.Ici 0 ∪
        (fun s : ℝ => c i + s • u₂ i) '' Set.Ici 0 ∪
        segment ℝ (c i + a i • u₁ i) (c i + b i • u₂ i))) := by
  obtain ⟨c, u₁, u₂, a, b, h, hN⟩ := (isGreatest_planeRegionCount_longLeggedA 2).1
  exact ⟨c, u₁, u₂, a, b, h, by rw [← hN]; norm_num⟩
