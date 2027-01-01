/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.StarProfile

/-!
# Tests for profiles with values in a star
-/

@[expose] public section

open Real ValueDistribution

namespace MathlibExtTest.Analysis.Complex.ValueDistribution.StarProfile

-- The profile `|cos θ|` in the star with two rays, on the first ray where `cos θ > 0` and on the
-- second where `cos θ < 0`, satisfies all hypotheses of the classification with `ρ = 1`.
noncomputable def ray (b : Bool) (θ : ℝ) : ℝ := max (if b then cos θ else -cos θ) 0

theorem continuous_ray (b : Bool) : Continuous (ray b) := by
  cases b
  · exact continuous_cos.neg.max continuous_const
  · exact continuous_cos.max continuous_const

theorem isStarPoint_ray (θ : ℝ) : IsStarPoint (ray · θ) |cos θ| := by
  refine ⟨abs_nonneg _, .inr ?_⟩
  rcases le_total 0 (cos θ) with h | h
  · refine ⟨true, by simp [ray, h, abs_of_nonneg h], fun c hc ↦ ?_⟩
    cases c <;> simp_all [ray]
  · refine ⟨false, by simp [ray, h, abs_of_nonpos h], fun c hc ↦ ?_⟩
    cases c <;> simp_all [ray]

theorem abs_cos_sub_ray (b : Bool) (θ : ℝ) :
    |cos θ| - 2 * ray b θ = if b then -cos θ else cos θ := by
  rcases le_total 0 (cos θ) with h | h <;> cases b <;>
    simp [ray, h, abs_of_nonneg, abs_of_nonpos] <;> ring

example : ∃ n : ℕ, 2 ≤ n ∧ 2 * (1 : ℝ) = n ∧ ∀ b, ∃ p : ℕ,
    n * ∫ θ in 0..2 * π, ray b θ = p * ∫ θ in 0..2 * π, |cos θ| := by
  refine exists_nat_two_mul_eq_of_trigConvex (U := fun θ ↦ |cos θ|) (W := ray) (by fun_prop)
    continuous_ray (fun θ ↦ by simp)
    (fun b θ ↦ by simp [ray]) isStarPoint_ray (fun b θ t _ _ ↦ ?_) zero_le_one ⟨0, by simp⟩
    fun b ↦ ?_
  · simp only [abs_cos_sub_ray, one_mul]
    cases b <;> simp [cos_add, cos_sub] <;> linarith
  · cases b
    · exact ⟨0, by simp [ray]⟩
    · exact ⟨π, by simp [ray]⟩

-- The signed pairing of a point with itself is the square of its height.
example : starPairing (ray · 0) |cos 0| (ray · 0) |cos 0| = 1 := by
  simp [starPairing, ray, tsum_fintype]
  norm_num

-- Points on different rays: the squared distance is the square of the sum of the heights.
example : starDistSq (ray · 0) |cos 0| (ray · π) |cos π| = 4 := by
  simp [starDistSq, starPairing, ray, tsum_fintype]
  norm_num

end MathlibExtTest.Analysis.Complex.ValueDistribution.StarProfile
