/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.GenomicPrediction
public import MathlibExt.Probability.Statistics.ContingencyTrend
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order-restricted genotype risks and the MAX3 trend test

Columns `0,1,2` represent `AA,Aa,aa`, respectively. Population case and control masses give
penetrances and relative risks; observed case and control counts give the signed trend statistics.
The ordering theorem concerns the population contrast, not the sign in every observed table.
The three components of MAX3 are not the three allele-selection contrasts of Chen's Theorem 1.
-/

@[expose] public section

namespace StatisticalGenetics.GeneticTrend

open ContingencyTable
open MathlibExt.Biology.StatisticalGenetics.GenomicPrediction

/-- At genotype `i` the risk relative to `AA` is its case fraction `rᵢ/(rᵢ+sᵢ)` divided by
`r₀/(r₀+s₀)`. For the population interpretation `r,s` are joint case and control masses, both
conditioning genotypes have positive mass, and the baseline case risk is positive. The formula
extends to arbitrary real rows by `a / 0 = 0`; observed case-control sampling fractions need
not be population penetrances.

Sources:
- Z. Chen, *BMC Genomics* 15:358 (2014), Methods, Eq. (1). -/
noncomputable def relativeRisk (r s : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (r i / (r i + s i)) / (r 0 / (r 0 + s 0))

/-- The generalized genetic alternative consists of the two orders `1 ≤ λ₁ ≤ λ₂` and
`λ₂ ≤ λ₁ ≤ 1`, each with at least one strict step, for the two real relative risks of `Aa`
and `aa` against `AA`. The first order designates `a`, the second `A`, as the risk allele.

Sources:
- Z. Chen, *BMC Genomics* 15:358 (2014), Methods, paragraph after Eq. (1). -/
def OrderRestricted (l₁ l₂ : ℝ) : Prop :=
  (1 ≤ l₁ ∧ l₁ ≤ l₂ ∧ 1 < l₂) ∨ (l₁ ≤ 1 ∧ l₂ ≤ l₁ ∧ l₂ < 1)

/-- For any real relative-risk parameters the order-restricted alternative holds precisely when
`λ₂ ≠ 1` and `λ₁ = (1 − x) + x λ₂` for some `0 ≤ x ≤ 1`. For the coded allele `a`, `x = 0`
is recessive (`Aa` matches `AA`), `x = 1/2` is additive, and `x = 1` is dominant (`Aa` matches
`aa`). These labels refer to `a` whether it raises or lowers risk.

Sources:
- Derived here from Chen, *BMC Genomics* 15:358 (2014), Methods, after Eq. (1). -/
theorem orderRestricted_iff_interpolation (l₁ l₂ : ℝ) :
    OrderRestricted l₁ l₂ ↔ l₂ ≠ 1 ∧ ∃ x ∈ Set.Icc (0 : ℝ) 1, l₁ = (1 - x) + x * l₂ := by
  constructor
  · rintro (⟨h₁, h₂, h⟩ | ⟨h₁, h₂, h⟩)
    · have hd : 0 < l₂ - 1 := sub_pos.mpr h
      refine ⟨h.ne', (l₁ - 1) / (l₂ - 1), ⟨div_nonneg (sub_nonneg.mpr h₁) hd.le,
        (div_le_one hd).2 (by linarith)⟩, ?_⟩
      field_simp
      ring
    · have hd : 0 < 1 - l₂ := sub_pos.mpr h
      refine ⟨h.ne, (1 - l₁) / (1 - l₂), ⟨div_nonneg (sub_nonneg.mpr h₁) hd.le,
        (div_le_one hd).2 (by linarith)⟩, ?_⟩
      field_simp
      ring
  · rintro ⟨hne, x, ⟨hx, hx'⟩, rfl⟩
    rcases lt_or_gt_of_ne hne with h | h
    · right
      exact ⟨by nlinarith [mul_nonneg hx (sub_nonneg.mpr h.le)],
        by nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr h.le)], h⟩
    · left
      exact ⟨by nlinarith [mul_nonneg hx (sub_nonneg.mpr h.le)],
        by nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr h.le)], h⟩

/-- For real case and control mass vectors with positive row totals, all three column totals
positive and positive baseline case fraction, unit relative risks in every genotype are
equivalent to equal conditional genotype frequencies in cases and controls. In column zero
the relative risk is already one under these hypotheses.

Sources:
- Z. Chen, *BMC Genomics* 15:358 (2014), Methods, Eq. (1) and the no-association null.
  The converse, that equal conditional genotype frequencies imply unit risks, is derived here. -/
theorem unit_risks_iff_equal_frequencies {r s : Fin 3 → ℝ}
    (hR : 0 < ∑ i, r i) (hS : 0 < ∑ i, s i) (hn : ∀ i, 0 < r i + s i)
    (hb : 0 < r 0 / (r 0 + s 0)) :
    (∀ i, relativeRisk r s i = 1) ↔ ∀ i, r i / (∑ j, r j) = s i / (∑ j, s j) := by
  let b := r 0 / (r 0 + s 0)
  constructor
  · intro h
    have hi (i : Fin 3) : r i = b * (r i + s i) :=
      (div_eq_iff (hn i).ne').1 ((div_eq_one_iff_eq hb.ne').1 (h i))
    have ht : (∑ i, r i) = b * ((∑ i, r i) + ∑ i, s i) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hi i
    intro i
    apply (div_eq_div_iff hR.ne' hS.ne').2
    linear_combination ((∑ j, r j) + ∑ j, s j) * hi i - (r i + s i) * ht
  · intro h
    have ht := add_pos hR hS
    have hi (i : Fin 3) : r i / (r i + s i) = (∑ j, r j) / ((∑ j, r j) + ∑ j, s j) := by
      apply (div_eq_div_iff (hn i).ne' ht.ne').2
      linear_combination (div_eq_div_iff hR.ne' hS.ne').1 (h i)
    intro i
    rw [relativeRisk, hi i, hi 0, div_self (div_pos hR ht).ne']

/-- The signed genotype trend statistic uses the scores `0,x,1` on `AA,Aa,aa`. For real case
and control rows, with totals `R,S,N=R+S`, it is `√N ∑ wᵢ(Srᵢ−Rsᵢ) / √(R S V)`, where
`V = N ∑ nᵢ wᵢ² − (∑ nᵢ wᵢ)²` and `n = r+s`. A zero denominator gives zero. As a test
statistic its inputs are counts and its classical denominator is positive.

Sources:
- Z. Chen, *BMC Genomics* 15:358 (2014), Methods, CATT display. -/
noncomputable def genotypeZ (r s : Fin 3 → ℝ) (x : ℝ) : ℝ := trendZ r s ![0, x, 1]

/-- **MAX3** for real case and control rows is the largest absolute signed trend statistic
for three codings of allele `a`. With `AA` scored `0` and `aa` scored `1`, the heterozygote
`Aa` scores are `0` (recessive for `a`), `1/2` (additive), and `1` (dominant for `a`).
A component with zero denominator is extended by zero.

Sources:
- Z. Chen, *BMC Genomics* 15:358 (2014), Methods, MAX3 display; Freidlin et al. (2002). -/
noncomputable def max3 (r s : Fin 3 → ℝ) : ℝ :=
  max |genotypeZ r s 0| (max |genotypeZ r s (1 / 2)| |genotypeZ r s 1|)

/-- For any real case and control rows and threshold `c`, MAX3 is at most `c` exactly when
all three absolute component statistics are at most `c`, including ties.

Sources:
- Derived here from Chen, *BMC Genomics* 15:358 (2014), Methods, MAX3 display. -/
theorem max3_le_iff (r s : Fin 3 → ℝ) (c : ℝ) :
    max3 r s ≤ c ↔ |genotypeZ r s 0| ≤ c ∧ |genotypeZ r s (1 / 2)| ≤ c ∧
      |genotypeZ r s 1| ≤ c := by simp only [max3, max_le_iff]

/-- For any real rows and real `x`, the trend numerator at `x` is `(1−x)U₀ + xU₁`, the
interpolation of the recessive and dominant numerators (not of their standardized statistics).

Sources:
- Derived here from Chen, *BMC Genomics* 15:358 (2014), Methods, CATT display. -/
theorem trendContrast_interpolate (r s : Fin 3 → ℝ) (x : ℝ) :
    trendContrast r s ![0, x, 1] = (1 - x) * trendContrast r s ![0, 0, 1] +
      x * trendContrast r s ![0, 1, 1] := by
  simp [trendContrast, Fin.sum_univ_three]
  ring

/-- For real masses `n` in the three genotype columns and any real heterozygote score `x`, the
pooled score variance numerator is `n₀ n₁ x² + n₀ n₂ + n₁ n₂ (1−x)²`. For nonnegative counts
of positive total `N`, dividing by `N²` gives the empirical variance.

Sources:
- Derived here from Chen, *BMC Genomics* 15:358 (2014), Methods, CATT denominator. -/
theorem genotype_scoreProduct (n : Fin 3 → ℝ) (x : ℝ) :
    scoreProduct n ![0, x, 1] ![0, x, 1] =
      n 0 * n 1 * x ^ 2 + n 0 * n 2 + n 1 * n 2 * (1 - x) ^ 2 := by
  simp [scoreProduct_three, sq, mul_assoc]

/-- For nonnegative real pooled counts the score correlation between the recessive and dominant
codings is `√(n₀n₂) / √((n₀+n₁)(n₁+n₂))`. Both sides use zero for an undefined correlation.

Sources:
- Z. Chen, *BMC Genomics* 15:358 (2014), Methods, MERT display for `ρ̂₀₁`. -/
theorem endpoint_scoreCorrelation {n : Fin 3 → ℝ} (hn : ∀ i, 0 ≤ n i) :
    scoreCorrelation n ![0, 0, 1] ![0, 1, 1] =
      √(n 0 * n 2) / √((n 0 + n 1) * (n 1 + n 2)) := by
  have hcross : scoreProduct n ![0, 0, 1] ![0, 1, 1] = n 0 * n 2 := by
    simp [scoreProduct_three]
  rw [scoreCorrelation, hcross, genotype_scoreProduct, genotype_scoreProduct]
  have hd : (n 0 * n 1 * 0 ^ 2 + n 0 * n 2 + n 1 * n 2 * (1 - 0) ^ 2) *
      (n 0 * n 1 * 1 ^ 2 + n 0 * n 2 + n 1 * n 2 * (1 - 1) ^ 2) =
      n 0 * n 2 * ((n 0 + n 1) * (n 1 + n 2)) := by ring
  rw [hd, Real.sqrt_mul (mul_nonneg (hn 0) (hn 2))]
  generalize he : √(n 0 * n 2) = t
  have ht : n 0 * n 2 = t * t := by rw [← he, Real.mul_self_sqrt (mul_nonneg (hn 0) (hn 2))]
  rw [ht]
  rcases eq_or_ne t 0 with h | h
  · simp [h]
  · exact mul_div_mul_left _ _ h

private theorem relativeRisk_le_iff {r s : Fin 3 → ℝ} (hn : ∀ i, 0 < r i + s i)
    (hb : 0 < r 0 / (r 0 + s 0)) (i j : Fin 3) :
    relativeRisk r s i ≤ relativeRisk r s j ↔ r i * s j ≤ r j * s i := by
  simp only [relativeRisk, div_le_div_iff_of_pos_right hb, div_le_div_iff₀ (hn i) (hn j)]
  constructor <;> intro h <;> nlinarith only [h]

/-- For real population case and control rows with every column total positive and positive
baseline case fraction, suppose the relative risks form one of the two strict alternatives. For
any heterozygote score `0 ≤ x ≤ 1`, the population contrast has the strict sign of `λ₂ − 1`.
This concerns the population rows, not a sign restriction on a finite random observation.

Sources:
- Derived here from Chen, *BMC Genomics* 15:358 (2014), Methods, Eq. (1) and CATT. -/
theorem trendContrast_risk_direction {r s : Fin 3 → ℝ} (hn : ∀ i, 0 < r i + s i)
    (hb : 0 < r 0 / (r 0 + s 0)) (h : OrderRestricted (relativeRisk r s 1) (relativeRisk r s 2))
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 < (relativeRisk r s 2 - 1) * trendContrast r s ![0, x, 1] := by
  have h₀ : relativeRisk r s 0 = 1 := div_self hb.ne'
  have hp (i j : Fin 3) := relativeRisk_le_iff hn hb i j
  have hs (i j : Fin 3) : relativeRisk r s i < relativeRisk r s j ↔ r i * s j < r j * s i :=
    by rw [lt_iff_not_ge, hp j i, not_le]
  have hu : trendContrast r s ![0, x, 1] = x * (r 1 * s 0 - r 0 * s 1) +
      (r 2 * s 0 - r 0 * s 2) + (1 - x) * (r 2 * s 1 - r 1 * s 2) := by
    simp [trendContrast_three]
  rw [hu]
  rcases h with ⟨ha, hb', hc⟩ | ⟨ha, hb', hc⟩
  · apply mul_pos (sub_pos.mpr hc)
    rw [← h₀] at ha hc
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (mul_nonneg hx.1 (sub_nonneg.mpr ((hp 0 1).1 ha)))
        (sub_pos.mpr ((hs 0 2).1 hc)))
      (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr ((hp 1 2).1 hb')))
  · apply mul_pos_of_neg_of_neg (sub_neg.mpr hc)
    rw [← h₀] at ha hc
    exact add_neg_of_neg_of_nonpos
      (add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos hx.1 (sub_nonpos.mpr ((hp 1 0).1 ha)))
        (sub_neg.mpr ((hs 2 0).1 hc)))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.2) (sub_nonpos.mpr ((hp 2 1).1 hb')))

/-- For nonnegative real cases and controls in each genotype, squaring the additive MAX3
component (`x = 1/2`) recovers the Cochran–Armitage statistic with scores `0,1,2`, also when
a row total or the pooled score variance vanishes (both conventions return zero).

Sources:
- Chen, *BMC Genomics* 15:358 (2014), CATT display; Armitage, *Biometrics* 11 (1955).
  The zero-denominator case is derived here using the convention `a / 0 = 0`. -/
theorem additive_genotypeZ_sq {r s : Fin 3 → ℝ} (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i) :
    genotypeZ r s (1 / 2) ^ 2 =
      MathlibExt.Biology.StatisticalGenetics.GenomicPrediction.ArmitageTrend.trendStat r s := by
  rw [genotypeZ, trendZ_sq hr hs, ← mul_div_mul_right _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  unfold MathlibExt.Biology.StatisticalGenetics.GenomicPrediction.ArmitageTrend.trendStat
  congr 1 <;>
    norm_num [MathlibExt.Biology.StatisticalGenetics.GenomicPrediction.ArmitageTrend.total,
      MathlibExt.Biology.StatisticalGenetics.GenomicPrediction.ArmitageTrend.numer,
      trendContrast, scoreProduct, Fin.sum_univ_three, Pi.add_apply] <;> ring

end StatisticalGenetics.GeneticTrend
