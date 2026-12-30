/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomTruncation
import MathlibExt.Analysis.SpecificLimits.DiscountedSum
import Mathlib.Probability.Distributions.Geometric

/-!
# Tests for stopping at a random time

The geometric tests use the identity on $\mathbb N$ under the geometric law with success probability
$0 < p \le 1$, for which $P(N \ge n) = (1 - p)^n$. The point-mass tests use the identity under the
point mass at $0$ and the constant function $N = 2$ under the point mass at $2$. All hypotheses are
proved.

* $\gamma = \rho = 1/2$ and every reward $1$: the mean number of terms is $2$, and the second moment
  of the stopped sum is $6 = (1 + \gamma)/(1 - \gamma)^2$.
* $\gamma = 1/2$, $\rho = 1/4 = \gamma^2$ and every reward $1$: the extended second moment is
  infinite.
* $\gamma = 0$, where $N = 0$ almost surely: the stopped sum of the rewards $1/(n + 1)$ has mean
  $1$, the first reward, and the mean number of terms is $1$.
* Terms that vanish after the first: the stopped sum has the mean $3$ of the first term.
* A fixed time $N = 2$: $P(N \ge 3) = 0$, so the hypothesis $P(N \ge n) > 0$ fails, and the stopped
  sum of $(1/2)^n$ is the sum $7/4$ of its first three terms, while the whole sum is $2$.
* The first three terms of $\sum_n (1/2)^n$ miss $(1/2)^3 / (1 - 1/2) = 1/4$: equality in the bound
  $M \beta^T / (1 - \beta)$ on the error of a fixed truncation, for the rewards $1$.
-/

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Probability.RandomTruncation

namespace MathlibExtTest.Probability.RandomTruncation

/- Under the geometric law with success probability `p ≠ 0`, `P(N ≥ n) = (1 - p)^n`. -/
private theorem stopTail_geometric {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    stopTail (geometricMeasure p) id n = (1 - p : ℝ) ^ n := by
  have hset : {k : ℕ | n ≤ id k} = ((Finset.range n : Set ℕ))ᶜ := by
    ext k
    simp
  rw [stopTail, hset, probReal_compl_eq_one_sub (Finset.measurableSet _),
    ← sum_measureReal_singleton]
  simp only [geometricMeasure_real_singleton hp]
  rw [← Finset.sum_mul]
  have := geom_sum_mul_neg (1 - p : ℝ) n
  rw [sub_sub_cancel] at this
  rw [this]
  ring

/-- The success probability `1/2`. -/
private noncomputable abbrev half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The success probability `3/4`. -/
private noncomputable abbrev threeQuarter : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩

private theorem stopTail_half (n : ℕ) : stopTail (geometricMeasure half) id n = (1 / 2) ^ n := by
  rw [stopTail_geometric (by simp [Subtype.ext_iff]) n]
  norm_num

private theorem stopTail_threeQuarter (n : ℕ) :
    stopTail (geometricMeasure threeQuarter) id n = (1 / 4) ^ n := by
  rw [stopTail_geometric (by simp [Subtype.ext_iff]) n]
  norm_num

-- With `P(N ≥ n) = (1/2)^n` the mean number of terms is `2`.
example : ∫ k, ((id k : ℕ) + 1 : ℝ) ∂geometricMeasure half = 2 := by
  have h := (integral_sum_range_eq_tsum_pow_mul (r := fun _ _ ↦ (1 : ℝ)) (B := 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) measurable_id
    (fun _ ↦ aestronglyMeasurable_const) (fun _ ↦ ae_of_all _ fun _ ↦ by simp)
    (fun _ ↦ indepFun_const_left _ _) stopTail_half).2.2
  rw [h]
  norm_num

-- With `γ = ρ = 1/2` and every reward `1`, the stopped sum has second moment `6`.
example : ∫ k, randomTruncation (geometricMeasure half) (fun n _ ↦ (1 / 2 : ℝ) ^ n * 1) id k ^ 2
    ∂geometricMeasure half = 6 := by
  have h := ((integral_sq_randomTruncation_geometric (r := fun _ ↦ 1) measurable_id
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) stopTail_half
    (fun _ ↦ by simp)).1 (by norm_num)).2.2 fun _ ↦ rfl
  rw [h]
  norm_num

-- With `ρ = 1/4 = γ²` and every reward `1`, the extended second moment is infinite.
example : ∫⁻ k, ENNReal.ofReal (randomTruncation (geometricMeasure threeQuarter)
    (fun n _ ↦ (1 / 2 : ℝ) ^ n * 1) id k ^ 2) ∂geometricMeasure threeQuarter = ⊤ :=
  (integral_sq_randomTruncation_geometric (r := fun _ ↦ 1) measurable_id
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 4 : ℝ) < 1) stopTail_threeQuarter
    (fun _ ↦ by simp)).2 (by norm_num) (by norm_num) fun _ ↦ rfl

/- Under the point mass at `0`, `P(N ≥ n) = 0^n`. -/
private theorem stopTail_dirac_zero (n : ℕ) :
    stopTail (Measure.dirac (0 : ℕ)) id n = (0 : ℝ) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [stopTail]
  · rw [zero_pow hn.ne', stopTail, measureReal_def,
      Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
    simp [Set.indicator, hn.ne']

-- At `γ = 0`, the stopped sum of `1 / (n + 1)` and the number of terms both have mean `1`.
example : ∫ k, ∑ n ∈ Finset.range (id k + 1), (1 / ((n : ℝ) + 1)) ∂Measure.dirac (0 : ℕ) = 1 ∧
    ∫ k, ((id k : ℕ) + 1 : ℝ) ∂Measure.dirac (0 : ℕ) = 1 := by
  have hB : ∀ n : ℕ, |1 / ((n : ℝ) + 1)| ≤ 1 := fun n ↦ by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h := integral_sum_range_eq_tsum_pow_mul (r := fun n _ ↦ 1 / ((n : ℝ) + 1)) (B := 1)
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num) measurable_id
    (fun _ ↦ aestronglyMeasurable_const) (fun n ↦ ae_of_all _ fun _ ↦ hB n)
    (fun _ ↦ indepFun_const_left _ _) stopTail_dirac_zero
  refine ⟨?_, ?_⟩
  · rw [h.2.1, tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
    simp
  · rw [h.2.2]
    norm_num

-- Terms that vanish after the first: the stopped sum has the mean `3` of the first term.
example : ∫ k, randomTruncation (geometricMeasure half)
    (fun n _ ↦ if n = 0 then (3 : ℝ) else 0) id k ∂geometricMeasure half = 3 := by
  have h := (integral_randomTruncation (Δ := fun n _ ↦ if n = 0 then (3 : ℝ) else 0)
    measurable_id (fun _ ↦ integrable_const _) (fun _ ↦ indepFun_const_left _ _)
    (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn])
    fun n ↦ by rw [stopTail_half]; positivity).2.2
  rw [h, tsum_eq_single 0 fun n hn ↦ by simp [hn]]
  simp

-- A fixed time `N = 2`: `P(N ≥ 3) = 0`, so the hypothesis `P(N ≥ n) > 0` fails. The stopped sum
-- of `(1/2)^n` is then the sum `7/4` of its first three terms, which misses `1/4` of the whole
-- sum `2`.
example : stopTail (Measure.dirac (2 : ℕ)) (fun _ ↦ 2) 3 = 0 ∧
    randomTruncation (Measure.dirac (2 : ℕ)) (fun n _ ↦ (1 / 2 : ℝ) ^ n) (fun _ ↦ 2) 0 = 7 / 4 ∧
    ∑' n : ℕ, (1 / 2 : ℝ) ^ n = 2 := by
  refine ⟨by simp [stopTail], ?_, ?_⟩
  · simp [randomTruncation, stopTail, Finset.sum_range_succ]
    norm_num
  · rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

-- The first three terms of `∑ (1/2)^n` miss `(1/2)^3 / (1 - 1/2) = 1/4`: equality in the bound
-- `M β^T / (1 - β)` on the error of a fixed truncation, for the rewards `1`.
example : |MathlibExt.DiscountedSum.discountedValue (1 / 2) (fun _ ↦ 1) -
      MathlibExt.DiscountedSum.truncatedValue (1 / 2) (fun _ ↦ 1) 3| =
      1 * (1 / 2) ^ 3 / (1 - 1 / 2) := by
  simp only [MathlibExt.DiscountedSum.discountedValue, MathlibExt.DiscountedSum.truncatedValue,
    mul_one, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

end MathlibExtTest.Probability.RandomTruncation
