/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.PrescribedLengths
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed

open Filter Finset MathlibExt.PrescribedLengths
open scoped Topology

namespace PrescribedLengthsTest

private lemma plane : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num

private def two (a b : ℝ) (n : ℕ) := (if n = 0 then a else 0) + (if n = 1 then b else 0)
private lemma two_sum (a b : ℝ) : HasSum (two a b) (a + b) :=
  (hasSum_ite_eq 0 a).add (hasSum_ite_eq 1 b)

-- Two lengths, three and one, give a genuine hole: both boundary circles occur.
example (z : ℂ) : (∃ u : ℕ → ℂ, HasSum u z ∧ ∀ n, ‖u n‖ = two 3 1 n) ↔ ‖z‖ ∈ Set.Icc 2 4 := by
  rw [attainable_iff plane (two_sum 3 1).summable (fun n ↦ by simp [two]; positivity),
    (two_sum 3 1).tsum_eq]
  constructor
  · rintro ⟨hu, hl⟩; have h := hl 0; norm_num [two] at h; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hu⟩; refine ⟨by linarith, fun n ↦ ?_⟩
    by_cases h : n = 0 <;> by_cases k : n = 1 <;> simp [two, h, k] <;> linarith

-- With a geometric list whose first term equals the entire tail, the hole disappears.
example (z : ℂ) : (∃ u : ℕ → ℂ, HasSum u z ∧ ∀ n, ‖u n‖ = (1 / 2 : ℝ)^n) ↔ ‖z‖ ≤ 2 := by
  rw [attainable_iff plane summable_geometric_two (fun n ↦ by positivity), tsum_geometric_two]
  refine ⟨And.left, fun h ↦ ⟨h, fun n ↦ ?_⟩⟩
  linarith [pow_le_one₀ (n := n) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1), norm_nonneg z]

-- Two unit terms can give the complex number one, but not the real number one in a real line.
example : (∃ u : ℕ → ℂ, HasSum u 1 ∧ ∀ n, ‖u n‖ = two 1 1 n) ∧
    ¬ (∃ v : ℕ → ℝ, HasSum v 1 ∧ ∀ n, ‖v n‖ = two 1 1 n) := by
  constructor
  · apply (attainable_iff plane (two_sum 1 1).summable (fun n ↦ by simp [two]; positivity) _).mpr
    rw [(two_sum 1 1).tsum_eq, norm_one]; refine ⟨by norm_num, fun n ↦ ?_⟩
    by_cases h : n = 0 <;> by_cases k : n = 1 <;> simp [two, h, k] <;> norm_num
  · rintro ⟨v, hv, lens⟩
    have hfin : HasSum v (∑ i ∈ range 2, v i) := hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      apply norm_eq_zero.mp; rw [lens]; simp only [mem_range, not_lt] at hn
      simp [two, show n ≠ 0 by omega, show n ≠ 1 by omega]
    have he := hfin.unique hv; rw [sum_range_succ, sum_range_one] at he
    have h0 : |v 0| = 1 := by simpa [Real.norm_eq_abs, two] using lens 0
    have h1 : |v 1| = 1 := by simpa [Real.norm_eq_abs, two] using lens 1
    rcases eq_or_eq_neg_of_abs_eq h0 with h | h <;>
      rcases eq_or_eq_neg_of_abs_eq h1 with k | k <;> linarith

private def tri (n : ℕ) : ℝ := if n < 3 then 1 else 0
private def radial (n : ℕ) : ℝ := if n = 1 ∨ n = 2 then 1 else 0
private lemma trisum : Summable tri := summable_of_ne_finset_zero (s := range 3) (by
  intro n hn; simp only [mem_range] at hn; simp [tri, hn])

-- Close an equilateral triangle while prescribing all (not merely the final) radii.
example : ∃ u : ℕ → ℂ, HasSum u 0 ∧ (∀ n, ‖u n‖ = tri n) ∧
    ∀ n, ‖(0 : ℂ) - ∑ i ∈ range n, u i‖ = radial n := by
  apply (remainder_lengths_iff plane trisum 0).mpr
  refine ⟨by norm_num [radial], EventuallyEq.tendsto ?_, fun n ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop 2] with n hn; simp [radial, show n ≠ 1 by omega, hn.ne']
  · by_cases hn : n < 3
    · rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;> norm_num [radial, tri]
    · have h1 : n ≠ 1 := by omega
      have h2 : n ≠ 2 := by omega
      simp [radial, tri, hn, h1, h2, show n ≠ 0 by omega, show n + 1 ≠ 2 by omega]

-- The same three lengths close, but no such triangle can have zero remainder after two terms.
example : ¬ ∃ u : ℕ → ℂ, HasSum u 0 ∧ (∀ n, ‖u n‖ = tri n) ∧
    ∀ n, ‖(0 : ℂ) - ∑ i ∈ range n, u i‖ = if n = 1 then 1 else 0 := by
  intro h; have hh := ((remainder_lengths_iff plane trisum 0).mp h).2.2 2
  norm_num [tri] at hh

-- For ratio 2/3, the initial upper bound controls the first cut and the tail bound the
-- second. Both values are attained in the same series of sum zero.
example : ∃ u : ℕ → ℂ, HasSum u 0 ∧ (∀ n, ‖u n‖ = (2 / 3 : ℝ)^n) ∧
    ‖u 0‖ = 1 ∧ ‖u 0 + u 1‖ = 4 / 3 := by
  let a (n : ℕ) := (2 / 3 : ℝ)^n
  have ha : Summable a := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have tot : ∑' k, a k = 3 := by
    rw [show a = _ from rfl, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have bal n : 2 * a n ≤ (∑' k, a k) + ‖(0 : ℂ)‖ := by
    rw [tot, norm_zero]; have hu : a n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
  obtain ⟨u, hs, hu, hr⟩ := (greatest_remainders plane ha (fun n ↦ by dsimp [a]; positivity)
    (show ‖(0 : ℂ)‖ ≤ ∑' k, a k from by rw [norm_zero, tot]; norm_num) bal).1
  have bound := hr 2
  have pref : ∑ i ∈ range 2, a i = 5 / 3 := by norm_num [sum_range_succ, a]
  have tail : (∑' k, a (k + 2)) = 4 / 3 := by linarith [ha.sum_add_tsum_nat_add 2]
  refine ⟨u, hs, hu, by simpa [a] using hu 0, ?_⟩
  simpa only [pref, tail, norm_zero, zero_add, zero_sub, norm_neg,
    min_eq_left (by norm_num : (4 / 3 : ℝ) ≤ 5 / 3), sum_range_succ, sum_range_zero] using bound

-- In the max norm the boundary is a square, not a circle. Its corner (2,-2) is attained.
example : ∃ u : ℕ → ℝ × ℝ, HasSum u (2, -2) ∧ ∀ n, ‖u n‖ = (1 / 2 : ℝ)^n := by
  have hd : 1 < Module.rank ℝ (ℝ × ℝ) := by rw [rank_prod]; norm_num
  apply (attainable_iff hd summable_geometric_two (fun n ↦ by positivity) _).mpr
  have hz : ‖((2, -2) : ℝ × ℝ)‖ = 2 := by norm_num [Prod.norm_def, Real.norm_eq_abs]
  rw [tsum_geometric_two, hz]; refine ⟨le_rfl, fun n ↦ ?_⟩
  linarith [pow_le_one₀ (n := n) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)]

-- Lebl, Basic Analysis II, v6.3, §11.1, Exercise 11.1.5, p. 143 (Prop. 11.1.5, p. 142):
-- absolute convergence supplies a sum. For the same sequence the annulus test also bounds
-- the length of each term in terms of the actual sum.
example (u : ℕ → ℂ) (h : Summable fun i ↦ ‖u i‖) :
    ∃ z, Tendsto (fun n ↦ ∑ i ∈ range n, u i) atTop (𝓝 z) ∧
      ∀ i, 2 * ‖u i‖ ≤ (∑' j, ‖u j‖) + ‖z‖ := by
  have hs := h.of_norm.hasSum
  exact ⟨_, hs.tendsto_sum_nat, ((attainable_iff plane h (fun i ↦ norm_nonneg (u i)) _).mp
    ⟨u, hs, fun _ ↦ rfl⟩).2⟩

end PrescribedLengthsTest
