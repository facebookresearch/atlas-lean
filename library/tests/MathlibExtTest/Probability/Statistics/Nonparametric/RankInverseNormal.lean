/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Nonparametric.RankInverseNormal

/-!
# Tests for the rank-based inverse normal transformation

* Offset case: for `n = 3` and `c = 3/8` the fractional ranks of `r = 1, 2, 3` are `5/26`, `1/2`
  and `21/26`.
* End-of-range cases: for `n = 3`, the offsets `c = 0` and `c = 1/2` and the end ranks `r = 1` and
  `r = 3`, `fractionalRank_mem_Ioo` applies, and the fractional ranks are `1/4`, `3/4`, `1/6` and
  `5/6`.
* Ranking case: the sample `(7, 2, 5)` has the ranks `3, 1, 2`.
* Distribution-function case: for `(7, 2, 5)` and `c = 3/8`, `cdf_rankInverseNormal` gives the
  values `21/26`, `5/26` and `1/2` of the standard normal distribution function at the transformed
  values.
* Symmetry cases: in `(7, 2, 5)` with `c = 3/8` the observations of ranks `3` and `1` have opposite
  transformed values, the observation of rank `2` has the value `0`, and the three values add up to
  `0`.
* Single-observation case: for a sample of one natural number (`n = 1`) the transformed value is
  `0` for every offset.
* Empty-sample case: for `n = 0`, `sum_rankInverseNormal_eq_zero` applies.
* Ties cases: the sample `(4, 4)` has the ranks `1, 1`; for `c = 1/2`, `cdf_rankInverseNormal`
  gives the value `1/4` at the first transformed value, and the two transformed values have a
  negative sum.
* Boundary offset: for `n = 3` and `c = 1` the fractional rank of `r = 1` is not in `(0, 1)`.
* Zero-denominator case: for `n = 3` and `c = 2`, every transformed value of `(7, 2, 5)` is `0`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.Statistics.Measurement

namespace RankInverseNormalTest

/-- Offset case: for `n = 3` and `c = 3/8` the fractional ranks `(r - c) / (n + 1 - 2 c)` of
`r = 1, 2, 3` are `5/26`, `1/2` and `21/26`. -/
example : ((1 : ℝ) - 3 / 8) / ((3 : ℝ) + 1 - 2 * (3 / 8)) = 5 / 26 ∧
    ((2 : ℝ) - 3 / 8) / ((3 : ℝ) + 1 - 2 * (3 / 8)) = 1 / 2 ∧
    ((3 : ℝ) - 3 / 8) / ((3 : ℝ) + 1 - 2 * (3 / 8)) = 21 / 26 := by
  norm_num

/-- End-of-range cases: for `n = 3`, `fractionalRank_mem_Ioo` applies to the offsets `c = 0` and
`c = 1/2` at the end ranks `r = 1` and `r = 3`. -/
example : ((1 : ℕ) - (0 : ℝ)) / ((3 : ℕ) + 1 - 2 * 0) ∈ Ioo 0 1 ∧
    ((3 : ℕ) - (0 : ℝ)) / ((3 : ℕ) + 1 - 2 * 0) ∈ Ioo 0 1 ∧
    ((1 : ℕ) - (1 / 2 : ℝ)) / ((3 : ℕ) + 1 - 2 * (1 / 2)) ∈ Ioo 0 1 ∧
    ((3 : ℕ) - (1 / 2 : ℝ)) / ((3 : ℕ) + 1 - 2 * (1 / 2)) ∈ Ioo 0 1 :=
  ⟨fractionalRank_mem_Ioo (by norm_num) le_rfl (by norm_num),
    fractionalRank_mem_Ioo (by norm_num) (by norm_num) le_rfl,
    fractionalRank_mem_Ioo (by norm_num) le_rfl (by norm_num),
    fractionalRank_mem_Ioo (by norm_num) (by norm_num) le_rfl⟩

/-- End-of-range cases: for `n = 3` these four fractional ranks are `1/4`, `3/4`, `1/6` and
`5/6`. -/
example : ((1 : ℝ) - 0) / ((3 : ℝ) + 1 - 2 * 0) = 1 / 4 ∧
    ((3 : ℝ) - 0) / ((3 : ℝ) + 1 - 2 * 0) = 3 / 4 ∧
    ((1 : ℝ) - 1 / 2) / ((3 : ℝ) + 1 - 2 * (1 / 2)) = 1 / 6 ∧
    ((3 : ℝ) - 1 / 2) / ((3 : ℝ) + 1 - 2 * (1 / 2)) = 5 / 6 := by
  norm_num

/-- The sample `(7, 2, 5)`. -/
abbrev sample : Fin 3 → ℕ := ![7, 2, 5]

/-- Ranking case: the ranks of `(7, 2, 5)` are `3, 1, 2`. -/
example : sampleRank sample 0 = 3 ∧ sampleRank sample 1 = 1 ∧ sampleRank sample 2 = 2 := by
  decide

/-- Distribution-function case: for `(7, 2, 5)` and `c = 3/8`, the standard normal distribution
function takes the values `21/26`, `5/26` and `1/2` at the three transformed values. -/
example : cdf (gaussianReal 0 1) (rankInverseNormal (3 / 8) sample 0) = 21 / 26 ∧
    cdf (gaussianReal 0 1) (rankInverseNormal (3 / 8) sample 1) = 5 / 26 ∧
    cdf (gaussianReal 0 1) (rankInverseNormal (3 / 8) sample 2) = 1 / 2 := by
  have h0 : sampleRank sample 0 = 3 := by decide
  have h1 : sampleRank sample 1 = 1 := by decide
  have h2 : sampleRank sample 2 = 2 := by decide
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [cdf_rankInverseNormal (by norm_num)] <;> simp only [h0, h1, h2] <;> norm_num

/-- Symmetry case: in `(7, 2, 5)` with `c = 3/8`, the observations of ranks `3` and `1` have
opposite transformed values. -/
example : rankInverseNormal (3 / 8) sample 0 = -rankInverseNormal (3 / 8) sample 1 :=
  rankInverseNormal_eq_neg_of_sampleRank_add_sampleRank_eq _ (by decide)

/-- Symmetry case: in `(7, 2, 5)` with `c = 3/8`, the observation of rank `2` has the transformed
value `0`. -/
example : rankInverseNormal (3 / 8) sample 2 = 0 := by
  have h := rankInverseNormal_eq_neg_of_sampleRank_add_sampleRank_eq (3 / 8) (W := sample)
    (i := 2) (j := 2) (by decide)
  linarith

/-- Symmetry case: the transformed values of `(7, 2, 5)` with `c = 3/8` add up to `0`. -/
example : ∑ i, rankInverseNormal (3 / 8) sample i = 0 :=
  sum_rankInverseNormal_eq_zero _ (by decide)

/-- Single-observation case: for a sample of one natural number (`n = 1`), the transformed value
of that observation is `0`, for every real offset `c`. -/
example (c : ℝ) (x : ℕ) : rankInverseNormal c (![x] : Fin 1 → ℕ) 0 = 0 := by
  have h := rankInverseNormal_eq_neg_of_sampleRank_add_sampleRank_eq c (W := (![x] : Fin 1 → ℕ))
    (i := 0) (j := 0) (by simp [sampleRank])
  linarith

/-- Empty-sample case: for `n = 0`, `sum_rankInverseNormal_eq_zero` applies to the empty sample, for
every real offset `c`. -/
example (c : ℝ) : ∑ i, rankInverseNormal c (![] : Fin 0 → ℕ) i = 0 :=
  sum_rankInverseNormal_eq_zero c fun i => i.elim0

/-- Ties case: the ranks of `(4, 4)` are `1, 1`. -/
example : sampleRank (![4, 4] : Fin 2 → ℕ) 0 = 1 ∧ sampleRank (![4, 4] : Fin 2 → ℕ) 1 = 1 := by
  decide

/-- Ties case: for `(4, 4)` and `c = 1/2`, the standard normal distribution function takes the value
`1/4` at the first transformed value. -/
example : cdf (gaussianReal 0 1) (rankInverseNormal (1 / 2) (![4, 4] : Fin 2 → ℕ) 0) = 1 / 4 := by
  have hr : sampleRank (![4, 4] : Fin 2 → ℕ) 0 = 1 := by decide
  rw [cdf_rankInverseNormal (by norm_num), hr]
  norm_num

/-- Ties case: for `(4, 4)` and `c = 1/2`, the two transformed values have a negative sum. -/
example : ∑ i, rankInverseNormal (1 / 2) (![4, 4] : Fin 2 → ℕ) i < 0 := by
  have hr : ∀ i, sampleRank (![4, 4] : Fin 2 → ℕ) i = 1 := by decide
  have hq : rankInverseNormal (1 / 2) (![4, 4] : Fin 2 → ℕ) 0 < 0 := by
    have hval : rankInverseNormal (1 / 2) (![4, 4] : Fin 2 → ℕ) 0 =
        -cdfQuantile (gaussianReal 0 1) (3 / 4) := by
      rw [rankInverseNormal_def, hr, ← cdfQuantile_gaussianReal_one_sub]
      norm_num
    rw [hval, neg_lt_zero]
    exact cdfQuantile_gaussianReal_pos ⟨by norm_num, by norm_num⟩
  have h01 : rankInverseNormal (1 / 2) (![4, 4] : Fin 2 → ℕ) 1 =
      rankInverseNormal (1 / 2) (![4, 4] : Fin 2 → ℕ) 0 := by
    rw [rankInverseNormal_def, rankInverseNormal_def, hr, hr]
  rw [Fin.sum_univ_two, h01]
  linarith

/-- Boundary offset: for `n = 3` and `c = 1`, the fractional rank `(1 - c) / (n + 1 - 2 c)` of
`r = 1` is not in `(0, 1)`. -/
example : ((1 : ℝ) - 1) / ((3 : ℝ) + 1 - 2 * 1) ∉ Ioo 0 1 := by
  norm_num

/-- Zero-denominator case: for `n = 3` and `c = 2`, every transformed value of `(7, 2, 5)` is
`0`. -/
example (i : Fin 3) : rankInverseNormal 2 sample i = 0 := by
  norm_num [rankInverseNormal_def, cdfQuantile]

end RankInverseNormalTest
