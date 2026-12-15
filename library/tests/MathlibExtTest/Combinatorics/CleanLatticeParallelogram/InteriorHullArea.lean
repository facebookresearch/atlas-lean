/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CleanLatticeParallelogram.InteriorHullArea
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.NormNum

/-! # Tests for the vertices and area of the interior hull of a standard clean parallelogram -/

open MeasureTheory

namespace MetaMathlibExt.interiorHull_stdCleanParallelogram_vertices_area

-- The open parallelogram `0 < y < n`, `0 < n x - a y < n` lies in the interior of `P_{a,n}`.
private theorem mem_interior_of {a n : ℕ} (hn : 0 < n) {x y : ℝ} (h₁ : 0 < y) (h₂ : y < n)
    (h₃ : a * y < n * x) (h₄ : n * x < a * y + n) :
    (x, y) ∈ interior (stdCleanParallelogram a n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let U : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < n ∧ a * p.2 < n * p.1 ∧ n * p.1 < a * p.2 + n}
  have hU : IsOpen U := by
    have h₁ : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have h₂ : IsOpen {p : ℝ × ℝ | p.2 < n} := isOpen_lt continuous_snd continuous_const
    have h₃ : IsOpen {p : ℝ × ℝ | a * p.2 < n * p.1} := isOpen_lt (by fun_prop) (by fun_prop)
    have h₄ : IsOpen {p : ℝ × ℝ | n * p.1 < a * p.2 + n} := isOpen_lt (by fun_prop) (by fun_prop)
    exact h₁.inter (h₂.inter (h₃.inter h₄))
  have hUP : U ⊆ stdCleanParallelogram a n := by
    rintro ⟨x, y⟩ ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨x - a * y / n, y / n, ?_, ?_, by positivity, (div_le_one hn').mpr h₂.le, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ hn']
      linarith
    · rw [sub_le_comm, le_div_iff₀ hn']
      linarith
    · ext <;> simp <;> field_simp
      ring
  exact interior_maximal hUP hU ⟨h₁, h₂, h₃, h₄⟩

-- Interior lattice points whose affine span is the whole plane give the hull positive area.
private theorem volume_pos_of {a n : ℕ} {S : Set (ℝ × ℝ)}
    (hS : S ⊆ interior (stdCleanParallelogram a n) ∩ latticePoints)
    (hspan : affineSpan ℝ S = ⊤) :
    0 < volume (convexHull ℝ (interior (stdCleanParallelogram a n) ∩ latticePoints)) :=
  (Measure.measure_pos_of_nonempty_interior volume
    (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan)).trans_le
    (measure_mono (convexHull_mono hS))

-- `8 / 3 = [2; 1, 2]`, so the expansion terminates at `m = 2`.
private theorem terminalIndex_eight_three :
    IsLeast {k | (GenContFract.of ((8 : ℚ) / 3)).TerminatedAt k} 2 := by
  constructor
  · change (GenContFract.of ((8 : ℚ) / 3)).s.get? 2 = none
    exact Option.isNone_iff_eq_none.mp (by decide +kernel)
  · intro k hk
    by_contra! h
    have : ((GenContFract.of ((8 : ℚ) / 3)).s.get? 1).isSome := by decide +kernel
    exact Option.isSome_iff_ne_none.mp this (GenContFract.terminated_stable (by omega : k ≤ 1) hk)

-- `8 / 5 = [1; 1, 1, 2]`, so the expansion terminates at `m = 3`.
private theorem terminalIndex_eight_five :
    IsLeast {k | (GenContFract.of ((8 : ℚ) / 5)).TerminatedAt k} 3 := by
  constructor
  · change (GenContFract.of ((8 : ℚ) / 5)).s.get? 3 = none
    exact Option.isNone_iff_eq_none.mp (by decide +kernel)
  · intro k hk
    by_contra! h
    have : ((GenContFract.of ((8 : ℚ) / 5)).s.get? 2).isSome := by decide +kernel
    exact Option.isSome_iff_ne_none.mp this (GenContFract.terminated_stable (by omega : k ≤ 2) hk)

-- The interior lattice points `(1, 1)`, `(1, 2)` and `(2, 3)` of `P_{3,8}` are not collinear.
private theorem volume_pos_eight_three :
    0 < volume (convexHull ℝ (interior (stdCleanParallelogram 3 8) ∩ latticePoints)) := by
  refine volume_pos_of (S := {(1, 1), (1, 2), (2, 3)}) ?_ ?_
  · rintro _ (rfl | rfl | rfl)
    · exact ⟨mem_interior_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), ⟨(1, 1), by simp⟩⟩
    · exact ⟨mem_interior_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), ⟨(1, 2), by simp⟩⟩
    · exact ⟨mem_interior_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), ⟨(2, 3), by simp⟩⟩
  · rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (ℝ × ℝ) (ℝ × ℝ)
      ⟨(1, 1), by simp⟩, eq_top_iff]
    rintro ⟨x, y⟩ -
    have h₁ : ((1, 2) : ℝ × ℝ) -ᵥ (1, 1) ∈
        vectorSpan ℝ ({(1, 1), (1, 2), (2, 3)} : Set (ℝ × ℝ)) :=
      vsub_mem_vectorSpan ℝ (by simp) (by simp)
    have h₂ : ((2, 3) : ℝ × ℝ) -ᵥ (1, 1) ∈
        vectorSpan ℝ ({(1, 1), (1, 2), (2, 3)} : Set (ℝ × ℝ)) :=
      vsub_mem_vectorSpan ℝ (by simp) (by simp)
    have hxy : ((x, y) : ℝ × ℝ) =
        x • (((2, 3) : ℝ × ℝ) -ᵥ (1, 1)) + (y - 2 * x) • (((1, 2) : ℝ × ℝ) -ᵥ (1, 1)) := by
      ext <;> simp <;> ring
    rw [hxy]
    exact add_mem (Submodule.smul_mem _ _ h₂) (Submodule.smul_mem _ _ h₁)

-- The interior lattice points `(1, 1)`, `(2, 2)` and `(2, 3)` of `P_{5,8}` are not collinear.
private theorem volume_pos_eight_five :
    0 < volume (convexHull ℝ (interior (stdCleanParallelogram 5 8) ∩ latticePoints)) := by
  refine volume_pos_of (S := {(1, 1), (2, 2), (2, 3)}) ?_ ?_
  · rintro _ (rfl | rfl | rfl)
    · exact ⟨mem_interior_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), ⟨(1, 1), by simp⟩⟩
    · exact ⟨mem_interior_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), ⟨(2, 2), by simp⟩⟩
    · exact ⟨mem_interior_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), ⟨(2, 3), by simp⟩⟩
  · rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (ℝ × ℝ) (ℝ × ℝ)
      ⟨(1, 1), by simp⟩, eq_top_iff]
    rintro ⟨x, y⟩ -
    have h₁ : ((2, 2) : ℝ × ℝ) -ᵥ (1, 1) ∈
        vectorSpan ℝ ({(1, 1), (2, 2), (2, 3)} : Set (ℝ × ℝ)) :=
      vsub_mem_vectorSpan ℝ (by simp) (by simp)
    have h₂ : ((2, 3) : ℝ × ℝ) -ᵥ (1, 1) ∈
        vectorSpan ℝ ({(1, 1), (2, 2), (2, 3)} : Set (ℝ × ℝ)) :=
      vsub_mem_vectorSpan ℝ (by simp) (by simp)
    have hxy : ((x, y) : ℝ × ℝ) =
        (2 * x - y) • (((2, 2) : ℝ × ℝ) -ᵥ (1, 1)) + (y - x) • (((2, 3) : ℝ × ℝ) -ᵥ (1, 1)) := by
      ext <;> simp <;> ring
    rw [hxy]
    exact add_mem (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)

-- `8 / 3 = [2; 1, 2]` has `q_0 = 2 > 1` and `m = 2`: the hull has `2 (m + 1) = 6` vertices
-- (by hand: `(1, 1)`, `(1, 2)`, `(2, 3)`, `(2, 5)`, `(3, 6)`, `(3, 7)`), and the two areas differ
-- by `2 + 1 + 2 = 5` (by hand: `8 - 3`).
example :
    let H := convexHull ℝ (interior (stdCleanParallelogram 3 8) ∩ latticePoints)
    (Set.extremePoints ℝ H).ncard = 6 ∧
      (volume (stdCleanParallelogram 3 8)).toReal - (volume H).toReal = 5 := by
  have hq₀ : partialQuotient ((8 : ℚ) / 3) 0 = 2 := by decide +kernel
  have hq₁ : partialQuotient ((8 : ℚ) / 3) 1 = 1 := by decide +kernel
  have hq₂ : partialQuotient ((8 : ℚ) / 3) 2 = 2 := by decide +kernel
  obtain ⟨hv, ha⟩ := interiorHull_stdCleanParallelogram_vertices_area (a := 3) (n := 8)
    (by decide) (by decide) (by decide) terminalIndex_eight_three volume_pos_eight_three
  simp only [Nat.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_zero, hq₀, hq₁, hq₂] at hv ha
  norm_num at hv ha
  exact ⟨hv, ha.symm⟩

-- `8 / 5 = [1; 1, 1, 2]` has `q_0 = 1` and `m = 3`: the hull has `2 m = 6` vertices (by hand:
-- `(1, 1)`, `(2, 2)`, `(4, 5)`, `(5, 7)`, `(4, 6)`, `(2, 3)`), and the two areas differ by
-- `1 + 1 + 1 + 2 = 5` (by hand: `8 - 3`).
example :
    let H := convexHull ℝ (interior (stdCleanParallelogram 5 8) ∩ latticePoints)
    (Set.extremePoints ℝ H).ncard = 6 ∧
      (volume (stdCleanParallelogram 5 8)).toReal - (volume H).toReal = 5 := by
  have hq₀ : partialQuotient ((8 : ℚ) / 5) 0 = 1 := by decide +kernel
  have hq₁ : partialQuotient ((8 : ℚ) / 5) 1 = 1 := by decide +kernel
  have hq₂ : partialQuotient ((8 : ℚ) / 5) 2 = 1 := by decide +kernel
  have hq₃ : partialQuotient ((8 : ℚ) / 5) 3 = 2 := by decide +kernel
  obtain ⟨hv, ha⟩ := interiorHull_stdCleanParallelogram_vertices_area (a := 5) (n := 8)
    (by decide) (by decide) (by decide) terminalIndex_eight_five volume_pos_eight_five
  simp only [Nat.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_zero, hq₀, hq₁, hq₂, hq₃]
    at hv ha
  norm_num at hv ha
  exact ⟨hv, ha.symm⟩

end MetaMathlibExt.interiorHull_stdCleanParallelogram_vertices_area
