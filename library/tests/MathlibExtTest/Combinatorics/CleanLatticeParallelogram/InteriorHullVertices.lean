/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CleanLatticeParallelogram.InteriorHullVertices
import Mathlib.Tactic.NormNum

/-! # Tests for the vertices of the interior hull of a standard clean parallelogram -/

open MetaMathlibExt

namespace MetaMathlibExt.extremePoints_interiorHull_stdCleanParallelogram

-- The continued fraction 8/3 = [2; 1, 2] terminates at m = 2.
private theorem terminalIndex :
    IsLeast {k | (GenContFract.of ((8 : ℚ) / 3)).TerminatedAt k} 2 := by
  constructor
  · change (GenContFract.of ((8 : ℚ) / 3)).s.get? 2 = none
    exact Option.isNone_iff_eq_none.mp (by decide +kernel)
  · intro k hk
    by_contra! h
    have : ((GenContFract.of ((8 : ℚ) / 3)).s.get? 1).isSome := by decide +kernel
    exact Option.isSome_iff_ne_none.mp this (GenContFract.terminated_stable (by omega : k ≤ 1) hk)

-- Its convergent vectors are v₋₁ = (0, 1), v₀ = (1, 2) and v₁ = (1, 3).
private theorem convergentVec_values :
    convergentVec ((8 : ℚ) / 3) (-1) = (0, 1) ∧ convergentVec ((8 : ℚ) / 3) 0 = (1, 2) ∧
      convergentVec ((8 : ℚ) / 3) 1 = (1, 3) := by
  obtain ⟨-, h₁, h₀, -⟩ := convergentVec_initial ((8 : ℚ) / 3)
  have hfloor : ⌊(8 : ℚ) / 3⌋ = 2 := by decide +kernel
  have hden : (GenContFract.of ((8 : ℚ) / 3)).dens 1 = 1 := by decide +kernel
  have hnum : (GenContFract.of ((8 : ℚ) / 3)).nums 1 = 3 := by decide +kernel
  refine ⟨h₁, by rw [h₀, hfloor]; norm_num, ?_⟩
  simp [convergentVec, hden, hnum]

-- Here q₀ = 2 > 1, so the six claimed vertices are distinct. The center (2, 4) of P_{3,8} is the
-- only interior lattice point that is not a vertex.
example :
    Set.extremePoints ℝ (convexHull ℝ (interior (stdCleanParallelogram 3 8) ∩ latticePoints)) =
      {(1, 1), (1, 2), (2, 3), (2, 5), (3, 6), (3, 7)} := by
  have h := extremePoints_interiorHull_stdCleanParallelogram (a := 3) (n := 8) (by decide)
    (by decide) (by decide) terminalIndex le_rfl
  obtain ⟨hm1, h0, h1⟩ := convergentVec_values
  have hodd : {p : ℝ × ℝ | ∃ i : ℕ, Odd i ∧ i < 2 ∧
      (p = convergentVec ((8 : ℚ) / 3) i + (1, 0) ∨
        p = (((3 : ℕ) : ℝ) + 1, ((8 : ℕ) : ℝ)) - (convergentVec ((8 : ℚ) / 3) i + (1, 0)))} =
      {(2, 3), (2, 5)} := by
    ext p
    constructor
    · rintro ⟨i, hi, hi2, hp⟩
      obtain rfl : i = 1 := by
        obtain ⟨k, rfl⟩ := hi
        omega
      rcases hp with rfl | rfl <;> norm_num [h1]
    · rintro (rfl | rfl)
      · exact ⟨1, odd_one, by norm_num, Or.inl (by norm_num [h1])⟩
      · exact ⟨1, odd_one, by norm_num, Or.inr (by norm_num [h1])⟩
  have heven : {p : ℝ × ℝ | ∃ i : ℕ, Even i ∧ i < 2 ∧
      (p = convergentVec ((8 : ℚ) / 3) i ∨
        p = (((3 : ℕ) : ℝ) + 1, ((8 : ℕ) : ℝ)) - convergentVec ((8 : ℚ) / 3) i)} =
      {(1, 2), (3, 6)} := by
    ext p
    constructor
    · rintro ⟨i, hi, hi2, hp⟩
      obtain rfl : i = 0 := by
        obtain ⟨k, rfl⟩ := hi
        omega
      rcases hp with rfl | rfl <;> norm_num [h0]
    · rintro (rfl | rfl)
      · exact ⟨0, ⟨0, rfl⟩, by norm_num, Or.inl (by norm_num [h0])⟩
      · exact ⟨0, ⟨0, rfl⟩, by norm_num, Or.inr (by norm_num [h0])⟩
  simp only [Nat.cast_ofNat] at h hodd heven
  rw [h, hodd, heven, hm1]
  ext p
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  norm_num
  tauto

end MetaMathlibExt.extremePoints_interiorHull_stdCleanParallelogram
