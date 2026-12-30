/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.NegativeGREML.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Deterministic sign tests and the two-eigenvalue maximum -/

open Set
open MathlibExt.Biology.StatisticalGenetics.GREMLREML

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.NegativeGREML

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The difference of two slope weights has the sign of the eigenvalue gap, on the
domain of positive relative variances. This ordering remains strict at `ψ=1`.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, Appendix A, covariance following (A1)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

The identity is obtained by subtracting the two ratios over their common denominator. -/
theorem slopeWeight_sub (d : ι → ℝ) (ψ : ℝ) (i j : ι)
    (hi : shape d ψ i ≠ 0) (hj : shape d ψ j ≠ 0) :
    slopeWeight d ψ i - slopeWeight d ψ j =
      (d i - d j) / (shape d ψ i * shape d ψ j) := by
  unfold slopeWeight
  field_simp
  unfold shape
  ring

/-- Empirical covariance equals half the mean product of pairwise differences (the
two index choices are independent and uniform).

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (4) and its covariance convention, Appendix A (A3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

Expand the pairwise product and collect the finite sums. -/
theorem covariance_pairwise [Nonempty ι] (u v : ι → ℝ) :
    covariance u v = (∑ i, ∑ j, (u i - u j) * (v i - v j)) / (2 * (Fintype.card ι : ℝ) ^ 2) := by
  let N : ℝ := Fintype.card ι
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs (i j : ι) : (u i - u j) * (v i - v j) =
      u i * v i - u i * v j - v i * u j + u j * v j := by ring
  have hsum (i : ι) : (∑ j, (u i - u j) * (v i - v j)) =
      N * (u i * v i) - u i * (∑ j, v j) - v i * (∑ j, u j) + ∑ j, u j * v j := by
    simp_rw [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [N, nsmul_eq_mul]
    ring
  simp_rw [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  unfold covariance mean
  change _ = _ / (2 * N ^ 2)
  field_simp [hN]
  ring

/-- If each pairwise phenotypic-variance contrast has slope at most `-c` relative to its
eigenvalue contrast, their empirical covariance is at most `-c` times spectral variance.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, Appendix A (A3) and Appendix B](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

This is the quantitative finite-sample form of the opposite-order covariance argument. -/
theorem covariance_le_neg_variance [Nonempty ι] (d f : ι → ℝ) (c : ℝ)
    (h : ∀ i j, (f i - f j) * (d i - d j) ≤ -c * (d i - d j) ^ 2) :
    covariance f d ≤ -c * covariance d d := by
  rw [covariance_pairwise f d, covariance_pairwise d d]
  have hsum : (∑ i, ∑ j, (f i - f j) * (d i - d j)) ≤
      ∑ i, ∑ j, -c * (d i - d j) ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  simp_rw [pow_two, ← Finset.mul_sum] at hsum
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsum (by positivity)

/-- Diagonal-inclusive spectral Haseman–Elston slope, with the trace-normalized
denominator `mean(d²)-1`. This is not the off-diagonal-only regression.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, Appendix B](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def heSlope (d z : ι → ℝ) : ℝ :=
  mean (fun i => (d i - 1) * z i ^ 2) / (mean (fun i => d i ^ 2) - 1)

/-- The population version of the diagonal-inclusive HE slope is bounded by the
negative pairwise slope. A positive spread is essential; identity is not covered by
an interpretation of the totalized zero denominator.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, Appendix A (A3), Appendix B](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

This quantifies the finite population ratio by dividing the covariance bound by positive spread. -/
theorem populationSlope_le [Nonempty ι] (d f : ι → ℝ) (c : ℝ)
    (hvar : 0 < covariance d d)
    (h : ∀ i j, (f i - f j) * (d i - d j) ≤ -c * (d i - d j) ^ 2) :
    covariance f d / covariance d d ≤ -c :=
  (div_le_iff₀ hvar).2 (covariance_le_neg_variance d f c h)

/-- The closed-form two-level estimate gives a negative signed GREML maximum when the
higher-eigenvalue class has lower positive mean squared phenotype, and the trace reference
`1` lies strictly between the two levels. The existing two-level likelihood maximization
is reused; the result converts it into the positive-total-scale parametrization.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equations (2)–(4) and Proposition 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

This finite special case is derived by solving the two class variance equations. -/
theorem twoLevel_negative_fit (d z : ι → ℝ) (a b : ℝ) (ha : a < 1) (hb : 1 < b)
    (hd : ∀ i, d i = a ∨ d i = b) (hA : 0 < groupMean d z a) (hB : 0 < groupMean d z b)
    (hfall : groupMean d z b < groupMean d z a) :
    let θ := twoLevelREML d z a b
    let s := θ.1 + θ.2
    let ψ := θ.1 / s
    IsFit d z (s, ψ) ∧ ψ < 0 := by
  let θ := twoLevelREML d z a b
  let s := θ.1 + θ.2
  let ψ := θ.1 / s
  have hab : a ≠ b := by linarith
  have hs' : s = ((b - 1) * groupMean d z a + (1 - a) * groupMean d z b) / (b - a) := by
    unfold s θ twoLevelREML
    have h₁ : a - b ≠ 0 := sub_ne_zero.mpr hab
    have h₂ : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    field_simp
    ring
  have hs : 0 < s := by
    rw [hs']
    exact div_pos (add_pos (mul_pos (sub_pos.mpr hb) hA) (mul_pos (sub_pos.mpr ha) hB))
      (sub_pos.mpr (lt_trans ha hb))
  have hθ : θ.1 < 0 := div_neg_of_pos_of_neg (sub_pos.mpr hfall) (sub_neg.mpr (lt_trans ha hb))
  have hψ : ψ < 0 := div_neg_of_neg_of_pos hθ hs
  have hc : components s ψ = θ := by
    apply Prod.ext
    · unfold components ψ
      dsimp only
      field_simp
    · unfold components ψ
      dsimp only
      field_simp
      unfold s
      ring
  have hpos (i : ι) : 0 < contrastVar d θ i := by
    rcases hd i with hi | hi
    · simpa [(contrastVar_twoLevelREML (d := d) (w := z) hab i).1 hi, θ] using hA
    · simpa [(contrastVar_twoLevelREML (d := d) (w := z) hab i).2 hi, θ] using hB
  have hshape (i : ι) : 0 < shape d ψ i := by
    have h := hpos i
    rw [← hc, contrastVar_components] at h
    exact pos_of_mul_pos_right h hs.le
  refine ⟨⟨⟨hs, hψ.le.trans zero_le_one, hshape⟩, ?_⟩, hψ⟩
  intro q hq
  change Admissible d q at hq
  have hqv (i : ι) : 0 < contrastVar d (components q.1 q.2) i := by
    rw [contrastVar_components]
    exact mul_pos hq.1 (hq.2.2 i)
  unfold logLikelihood
  change spectralLogLik d z (components q.1 q.2) ≤ spectralLogLik d z (components s ψ)
  rw [hc]
  exact (isMaxOn_spectralLogLik_twoLevelREML hab hd hA hB hqv).1

end Domains.Biology.StatisticalGenetics.NegativeGREML
