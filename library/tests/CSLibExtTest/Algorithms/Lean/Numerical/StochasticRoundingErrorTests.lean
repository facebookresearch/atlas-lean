/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Numerical.StochasticRoundingError

/-!
# Tests for binary stochastic rounding error bounds

The fixtures use exact inputs and actual neighbors: a negative binade carry, an exact
largest-magnitude finite input, an unbounded precision-one midpoint, zero, and half the
smallest positive subnormal.
-/

namespace Cslib.Algorithms.Lean.Numerical.StochasticRounding

open FloatingPoint MeasureTheory ProbabilityTheory

private abbrev format : Set ℝ := {y | IsFloatIn 3 (-2) (-1) y}

private theorem format_grid {y : ℝ} (hy : y ∈ format) : ∃ k : ℤ, 4 * y = k := by
  change IsFloatIn 3 (-2) (-1) y at hy
  obtain ⟨m, e, -, he₁, he₂, rfl⟩ := hy
  have he : e = -2 ∨ e = -1 := by omega
  rcases he with rfl | rfl
  · exact ⟨m, by norm_num; ring⟩
  · exact ⟨2 * m, by push_cast; norm_num; ring⟩

private noncomputable def carryNeighbors : Neighbors format (-113 / 64) where
  lower := -2
  upper := -7 / 4
  lower_spec := by
    refine ⟨⟨⟨-4, -1, by norm_num, by norm_num, le_rfl, by norm_num⟩, by norm_num⟩, ?_⟩
    intro y hy
    obtain ⟨k, hk⟩ := format_grid hy.1
    have hy' : y ≤ -113 / 64 := hy.2
    have hk' : (k : ℝ) < -7 := by linarith
    have hk₁ : k < -7 := by exact_mod_cast hk'
    have hk₂ : (k : ℝ) ≤ -8 := by exact_mod_cast (show k ≤ -8 by omega)
    linarith
  upper_spec := by
    refine ⟨⟨⟨-7, -2, by norm_num, le_rfl, by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩
    intro y hy
    obtain ⟨k, hk⟩ := format_grid hy.1
    have hy' : -113 / 64 ≤ y := hy.2
    have hk' : (-8 : ℝ) < k := by linarith
    have hk₁ : -8 < k := by exact_mod_cast hk'
    have hk₂ : (-7 : ℝ) ≤ k := by exact_mod_cast (show -7 ≤ k by omega)
    linarith

-- The larger error exceeds the round-to-nearest constant, so replacing $2u$ by $u$ fails.
example : |carryNeighbors.lower - (-113 / 64)| = (15 : ℝ) / 64 ∧
    |carryNeighbors.upper - (-113 / 64)| = (1 : ℝ) / 64 ∧
    (2 : ℝ) ^ (-3 : ℤ) * |(-113 : ℝ) / 64| < |carryNeighbors.lower - (-113 / 64)| := by
  norm_num [carryNeighbors, abs_of_neg]

example : ∀ᵐ y ∂carryNeighbors.law, ∃ δ : ℝ, |δ| ≤ 1 / 4 ∧ y = (-113 / 64) * (1 + δ) := by
  have hlo : (2 : ℝ) ^ ((-2 : ℤ) + ((3 : ℤ) - 1)) ≤ |(-113 : ℝ) / 64| := by norm_num
  have hhi : |(-113 : ℝ) / 64| ≤ ((2 : ℝ) ^ (3 : ℕ) - 1) * 2 ^ (-1 : ℤ) := by norm_num
  have h := ae_exists_eq_mul_one_add_of_normal (p := 3) (qmin := -2) (qmax := -1)
    (by norm_num) hlo hhi carryNeighbors
  norm_num at h ⊢
  exact h

private theorem carry_notMem : (-113 / 64 : ℝ) ∉ format := by
  intro h
  obtain ⟨k, hk⟩ := format_grid h
  have hk' : (16 * k : ℝ) = -113 := by linarith
  have hk₁ : 16 * k = -113 := by exact_mod_cast hk'
  omega

-- In a floating-point format the proportional law has mean $x$; equal probabilities do not.
example : ∫ y, y ∂carryNeighbors.law = -113 / 64 ∧
    ∫ y, (y - -113 / 64) / (-113 / 64) ∂carryNeighbors.law = 0 ∧
    ∫ y : ℝ, y ∂bernoulliMeasure (-7 / 4) (-2) ⟨1 / 2, by norm_num⟩ = -15 / 8 := by
  obtain ⟨hmean, herr, hhalf⟩ := carryNeighbors.law_unbiased
  refine ⟨hmean, herr (by norm_num), (hhalf carry_notMem).1.trans ?_⟩
  norm_num [carryNeighbors]

private theorem maxFinite_mem : (-7 / 2 : ℝ) ∈ format :=
  ⟨-7, -1, by norm_num, by norm_num, le_rfl, by norm_num⟩

private noncomputable def maxFiniteNeighbors : Neighbors format (-7 / 2) where
  lower := -7 / 2
  upper := -7 / 2
  lower_spec := ⟨⟨maxFinite_mem, le_rfl⟩, fun _ hy => hy.2⟩
  upper_spec := ⟨⟨maxFinite_mem, le_rfl⟩, fun _ hy => hy.2⟩

example : ∀ᵐ y ∂maxFiniteNeighbors.law, ∃ δ : ℝ, |δ| ≤ 1 / 4 ∧ y = (-7 / 2) * (1 + δ) := by
  have hlo : (2 : ℝ) ^ ((-2 : ℤ) + ((3 : ℤ) - 1)) ≤ |(-7 : ℝ) / 2| := by norm_num
  have hhi : |(-7 : ℝ) / 2| ≤ ((2 : ℝ) ^ (3 : ℕ) - 1) * 2 ^ (-1 : ℤ) := by norm_num
  have h := ae_exists_eq_mul_one_add_of_normal (p := 3) (qmin := -2) (qmax := -1)
    (by norm_num) hlo hhi maxFiniteNeighbors
  norm_num at h ⊢
  exact h

private abbrev precisionOne : Set ℝ := {y | IsFloat 1 y}

private theorem pow_mem_precisionOne (e : ℤ) : (2 : ℝ) ^ e ∈ precisionOne :=
  ⟨1, e, by norm_num, by simp⟩

private theorem exists_exponent_precisionOne {y : ℝ} (hy : 0 < y) (h : y ∈ precisionOne) :
    ∃ e : ℤ, y = 2 ^ e := by
  obtain ⟨m, e, hm, rfl⟩ := h
  have hmpos : (0 : ℤ) < m := by
    exact_mod_cast (pos_of_mul_pos_left hy (two_zpow_pos e).le : (0 : ℝ) < (m : ℝ))
  have hm' : m < 2 := (le_abs_self m).trans_lt (by simpa using hm)
  obtain rfl : m = 1 := by omega
  exact ⟨e, by simp⟩

private noncomputable def precisionOneNeighbors : Neighbors precisionOne (3 / 2) where
  lower := 1
  upper := 2
  lower_spec := by
    refine ⟨⟨by simpa using pow_mem_precisionOne 0, by norm_num⟩, fun y hy => ?_⟩
    by_contra! h
    obtain ⟨e, rfl⟩ := exists_exponent_precisionOne (zero_lt_one.trans h) hy.1
    have he : (0 : ℤ) < e := by
      apply lt_of_not_ge
      intro he
      exact h.not_ge (by simpa using zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) he)
    have h₂ := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (1 : ℤ) ≤ e by omega)
    have hy' : (2 : ℝ) ^ e ≤ 3 / 2 := hy.2
    rw [zpow_one] at h₂
    linarith
  upper_spec := by
    refine ⟨⟨by simpa using pow_mem_precisionOne 1, by norm_num⟩, fun y hy => ?_⟩
    have hy' : (3 : ℝ) / 2 ≤ y := hy.2
    obtain ⟨e, rfl⟩ := exists_exponent_precisionOne (by linarith) hy.1
    have he : (1 : ℤ) ≤ e := by
      by_contra! he
      have h₁ := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show e ≤ 0 by omega)
      rw [zpow_zero] at h₁
      linarith
    simpa using zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) he

example : |precisionOneNeighbors.lower - 3 / 2| ≤ (3 : ℝ) / 2 ∧
    |precisionOneNeighbors.upper - 3 / 2| ≤ (3 : ℝ) / 2 := by
  have h := abs_sub_le (p := 1) (by norm_num) precisionOneNeighbors
  norm_num at h ⊢
  exact h

example (b : Neighbors {y : ℝ | IsFloat 1 y} 0) : ∀ᵐ y ∂b.law, y = 0 := by
  filter_upwards [ae_exists_eq_mul_one_add (p := 1) (by norm_num) b] with y hy
  obtain ⟨δ, -, hδ⟩ := hy
  simpa using hδ

-- Here the minimum positive subnormal is $1/4$, and the minimum positive normal is $1$.
example : ∃ b : Neighbors format (1 / 8), b.lower = 0 ∧ b.upper = 1 / 4 ∧
    b.law.real {0} = 1 / 2 ∧ b.law.real {1 / 4} = 1 / 2 ∧
    |(b.lower - 1 / 8) / (1 / 8)| = 1 ∧ |(b.upper - 1 / 8) / (1 / 8)| = 1 := by
  have h := exists_subnormal_midpoint_neighbors (p := 3) (qmin := -2) (qmax := -1)
    (by norm_num) (by norm_num)
  dsimp only at h
  rw [show (2 : ℝ) ^ (-2 : ℤ) / 2 = 1 / 8 by norm_num] at h
  obtain ⟨-, b, hl, hu, hprob, hlow, hupp⟩ := h
  norm_num at hl hu hprob hlow hupp
  refine ⟨b, hl, hu, ?_, ?_, hlow, hupp⟩
  · rw [b.law_eq_bernoulli, hl, hu,
      bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by norm_num)
        (by simp), hprob]
    norm_num
  · rw [b.law_eq_bernoulli, hl, hu,
      bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp)
        (by norm_num), hprob]

-- Every bounded binary format of precision at least two has inputs at which rounding to either
-- neighbor with probability $1/2$ is biased.
example {p : ℕ} {qmin qmax : ℤ} (hp : 2 ≤ p) (hq : qmin ≤ qmax) :
    ∃ (z : ℝ) (c : Neighbors {y : ℝ | IsFloatIn p qmin qmax y} z),
      ¬ IsFloatIn p qmin qmax z ∧
        ∫ y, y ∂bernoulliMeasure c.upper c.lower ⟨1 / 2, by norm_num⟩ ≠ z := by
  obtain ⟨-, b, hl, -⟩ := exists_subnormal_midpoint_neighbors hp hq
  refine (b.law_unbiased.2.2 fun h => ?_).2
  have hle := b.lower_spec.2 ⟨h, le_rfl⟩
  rw [hl] at hle
  exact hle.not_gt (half_pos (two_zpow_pos qmin))

end Cslib.Algorithms.Lean.Numerical.StochasticRounding
