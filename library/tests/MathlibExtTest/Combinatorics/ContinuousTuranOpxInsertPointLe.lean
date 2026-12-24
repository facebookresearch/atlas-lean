/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranOpxInsertPointLe

/-!
# Tests for adding a point to the right of a pattern

The examples cover a finite pattern with distinct coordinates, a continuous horizontal
pattern with an explicit numerical bound, and successive insertions at different distances.
-/

namespace MathlibExtTest.Combinatorics.ContinuousTuranOpxInsertPointLe

open Set MetaMathlibExt

example :
    opx 4 (insert (2, 2) ({(0, 0), (1, 2)} : Set (ℝ × ℝ))) ≤
      opx 4 ({(0, 0), (1, 2)} : Set (ℝ × ℝ)) + 4 := by
  convert opx_insert_point_le (P := ({(0, 0), (1, 2)} : Set (ℝ × ℝ)))
    (x₀ := 1) (y₀ := 2) (c := 1) (n := 4) (by simp)
    (by rintro p (rfl | rfl) <;> norm_num) (by norm_num) (by norm_num) using 1 <;>
      norm_num

example : opx 5 (insert (3, 3) (Icc (-1 : ℝ) 1 ×ˢ {3})) ≤ 20 := by
  have hbase : opx 5 (Icc (-1 : ℝ) 1 ×ˢ {3}) = 10 := by
    convert opx_horizontal_segment (a := -1) (b := 3) (c := 2) (n := 5)
      (by norm_num) (by norm_num) using 1 <;> norm_num
  have h := opx_insert_point_le (P := Icc (-1 : ℝ) 1 ×ˢ {3})
    (x₀ := 1) (y₀ := 3) (c := 2) (n := 5) (by norm_num)
    (fun p hp => hp.1.2) (by norm_num) (by norm_num)
  rw [hbase] at h
  convert h using 1 <;> norm_num

example :
    opx 2 (insert (3, 1) (insert (0, 1) ({(-2, -1), (-1, 1)} : Set (ℝ × ℝ)))) ≤
      opx 2 ({(-2, -1), (-1, 1)} : Set (ℝ × ℝ)) + 8 := by
  have hfirst :
      opx 2 (insert (0, 1) ({(-2, -1), (-1, 1)} : Set (ℝ × ℝ))) ≤
        opx 2 ({(-2, -1), (-1, 1)} : Set (ℝ × ℝ)) + 2 := by
    convert opx_insert_point_le (P := ({(-2, -1), (-1, 1)} : Set (ℝ × ℝ)))
      (x₀ := -1) (y₀ := 1) (c := 1) (n := 2) (by simp)
      (by rintro p (rfl | rfl) <;> norm_num) (by norm_num) (by norm_num) using 1 <;>
        norm_num
  have hsecond :
      opx 2 (insert (3, 1) (insert (0, 1) ({(-2, -1), (-1, 1)} : Set (ℝ × ℝ)))) ≤
        opx 2 (insert (0, 1) ({(-2, -1), (-1, 1)} : Set (ℝ × ℝ))) + 6 := by
    convert opx_insert_point_le
      (P := insert (0, 1) ({(-2, -1), (-1, 1)} : Set (ℝ × ℝ)))
      (x₀ := 0) (y₀ := 1) (c := 3) (n := 2) (by simp)
      (by rintro p (rfl | rfl | rfl) <;> norm_num)
      (by norm_num) (by norm_num) using 1 <;> norm_num
  calc
    _ ≤ opx 2 (insert (0, 1) ({(-2, -1), (-1, 1)} : Set (ℝ × ℝ))) + 6 := hsecond
    _ ≤ (opx 2 ({(-2, -1), (-1, 1)} : Set (ℝ × ℝ)) + 2) + 6 :=
      add_le_add hfirst le_rfl
    _ = _ := by ring

end MathlibExtTest.Combinatorics.ContinuousTuranOpxInsertPointLe
