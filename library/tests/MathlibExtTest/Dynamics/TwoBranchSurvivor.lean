/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.TwoBranchSurvivor
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Dynamics.TwoBranchSurvivor

open MathlibExt.Dynamics.TwoBranchSurvivor

/-- The tent map of slope `3` on `[0, 1]`, folding at `1/2`. -/
noncomputable def tent3 (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 3 * x else 3 - 3 * x

/-- Its two branches, `[0, 1/3]` and `[2/3, 1]`, each mapped onto `[0, 1]`. -/
noncomputable def I₀ : Set ℝ := Set.Icc 0 (1 / 3)

/-- The right branch `[2/3, 1]`. -/
noncomputable def I₁ : Set ℝ := Set.Icc (2 / 3) 1

theorem tent3_zero : tent3 0 = 0 := by norm_num [tent3]

theorem tent3_one : tent3 1 = 0 := by norm_num [tent3]

theorem iterate_tent3_zero (j : ℕ) : tent3^[j] 0 = 0 :=
  Function.iterate_fixed tent3_zero j

-- The fixed point `0` survives, and its itinerary stays in the left branch.
theorem zero_mem : (0 : ℝ) ∈ twoBranchSurvivor tent3 I₀ I₁ := by
  rw [mem_twoBranchSurvivor_iff]
  intro j
  rw [iterate_tent3_zero]
  left
  norm_num [I₀]

example (j : ℕ) : binaryItinerary tent3 I₀ I₁ ⟨0, zero_mem⟩ j = 0 := by
  rw [binaryItinerary_eq_zero_iff]
  simp only [iterate_tent3_zero]
  norm_num [I₀]

-- The point `1` survives: it maps to `0`. Its itinerary starts in the right branch and then
-- stays in the left one.
theorem one_mem : (1 : ℝ) ∈ twoBranchSurvivor tent3 I₀ I₁ := by
  rw [mem_twoBranchSurvivor_iff]
  intro j
  cases j with
  | zero =>
    right
    norm_num [I₁]
  | succ j =>
    rw [Function.iterate_succ_apply, tent3_one, iterate_tent3_zero]
    left
    norm_num [I₀]

theorem disjoint_branches : Disjoint I₀ I₁ := by
  rw [Set.disjoint_left]
  intro x h₀ h₁
  simp only [I₀, I₁, Set.mem_Icc] at h₀ h₁
  linarith [h₀.2, h₁.1]

example : binaryItinerary tent3 I₀ I₁ ⟨1, one_mem⟩ 0 = 1 := by
  rw [binaryItinerary_eq_one_iff disjoint_branches]
  norm_num [I₁]

example (j : ℕ) : binaryItinerary tent3 I₀ I₁ ⟨1, one_mem⟩ (j + 1) = 0 := by
  rw [binaryItinerary_eq_zero_iff]
  simp only [Function.iterate_succ_apply, tent3_one, iterate_tent3_zero]
  norm_num [I₀]

-- The fold point `1/2` lies in neither branch, so it does not survive.
example : (1 / 2 : ℝ) ∉ twoBranchSurvivor tent3 I₀ I₁ := by
  rw [mem_twoBranchSurvivor_iff]
  intro h
  rcases h 0 with h | h <;> norm_num [I₀, I₁] at h

end MathlibExtTest.Dynamics.TwoBranchSurvivor
