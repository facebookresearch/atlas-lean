/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranOpxStackedSegmentsIsBigO

/-!
# Tests for the upper bound for stacked horizontal segments

The examples specialize to the equal-sign pattern and to four unit-length segments.
-/

namespace MathlibExtTest.Combinatorics.ContinuousTuranOpxStackedSegmentsIsBigO

open MetaMathlibExt Set

example {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    (fun n : ℝ => opx n (Icc 0 s ×ˢ {c, 2 * c})) =O[Filter.atTop]
      (fun n : ℝ => s ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ)) := by
  have he : {p : ℝ × ℝ | p.1 ∈ Icc 0 s ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ∧ p.2 = i * c} =
      Icc 0 s ×ˢ {c, 2 * c} := by
    ext p
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨i, hi, hi', hy⟩
      interval_cases i <;> simp [hy]
    · rintro (hy | hy)
      · exact ⟨1, by decide, by decide, by simpa using hy⟩
      · exact ⟨2, by decide, by decide, by simpa using hy⟩
  simpa only [he, Nat.cast_ofNat, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num] using
    opx_stacked_segments_isBigO (t := 2) le_rfl hs hc

example {c : ℝ} (hc : 0 < c) :
    (fun n : ℝ => opx n {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧
        ∃ i : ℕ, 1 ≤ i ∧ i ≤ 4 ∧ p.2 = i * c}) =O[Filter.atTop]
      (fun n : ℝ => n ^ (7 / 4 : ℝ)) := by
  simpa only [Nat.cast_ofNat, Real.one_rpow, one_mul,
    show (2 : ℝ) - 1 / 4 = 7 / 4 by norm_num] using
    opx_stacked_segments_isBigO (t := 4) (by decide) (s := 1) zero_lt_one hc

end MathlibExtTest.Combinatorics.ContinuousTuranOpxStackedSegmentsIsBigO
