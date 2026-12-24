/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.ExponentiallyScaledOdds
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Points-based Bayesian odds of pathogenicity

A sequence variant has prior probability of pathogenicity `π₀`. Each evidence item is worth a
number of points `x`, and multiplies the odds of pathogenicity by `c ^ x` for a base odds factor
`c > 1`, the odds of one piece of supporting evidence. With the items conditionally independent
given the variant's true status (a naive Bayes classifier), the combined odds of a variant with
total points `S` are `c ^ S`, and Bayes' rule in odds form gives the posterior probability
`c ^ S * π₀ / ((c ^ S - 1) * π₀ + 1)`. The posterior is strictly increasing in `S`, so a
posterior threshold is a threshold on the points. At the calibration `π₀ = 0.102`, `c = 2.08`,
six points give a likely-pathogenic and ten points a pathogenic posterior, while five or fewer
give neither.

## Main result

`points_based_bayesian_odds` proves the combined odds, the posterior odds and probability, the
monotonicity and threshold characterization of the posterior, and the calibrated values. It
reuses `WantedExt.Biology.ExponentiallyScaledOddsWanted.likelihoodRatio` for the odds of an
evidence event and `WantedExt.Biology.ExponentiallyScaledOddsWanted.classify` for the posterior
classes.

Source: L. G. Biesecker, A. B. Byrne, S. M. Harrison et al., "ClinGen guidance for use of the
PP1/BS4 co-segregation and PP4 phenotype specificity criteria for sequence variants", The
American Journal of Human Genetics 111 (2024), 24–38, Material and methods, Results and
Discussion, <https://doi.org/10.1016/j.ajhg.2023.11.009>. The monotonicity and threshold
characterization are derived here.
-/

public section

namespace Domains.Biology.StatisticalGenetics.PointsBasedPathogenicityOdds

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.ExponentiallyScaledOddsWanted (likelihoodRatio classify)

/-- The posterior `o * π₀ / ((o - 1) * π₀ + 1)` of odds `o > 0` has a positive denominator. -/
private lemma posterior_den_pos {π₀ o : ℝ} (hπ₀ : 0 < π₀) (hπ₀1 : π₀ < 1) (ho : 0 < o) :
    0 < (o - 1) * π₀ + 1 := by
  nlinarith

/-- The posterior `c ^ s * π₀ / ((c ^ s - 1) * π₀ + 1)` is strictly increasing in `s`. -/
private lemma posterior_strictMono {π₀ c : ℝ} (hπ₀ : 0 < π₀) (hπ₀1 : π₀ < 1) (hc : 1 < c) :
    StrictMono fun s : ℝ => c ^ s * π₀ / ((c ^ s - 1) * π₀ + 1) := by
  intro s t hst
  have hc0 : 0 < c := lt_trans zero_lt_one hc
  have hs : 0 < c ^ s := Real.rpow_pos_of_pos hc0 s
  have ht : 0 < c ^ t := Real.rpow_pos_of_pos hc0 t
  have hlt : c ^ s < c ^ t := Real.rpow_lt_rpow_of_exponent_lt hc hst
  have hDs := posterior_den_pos hπ₀ hπ₀1 hs
  have hDt := posterior_den_pos hπ₀ hπ₀1 ht
  simp only
  rw [div_lt_div_iff₀ hDs hDt]
  have h1 : 0 < 1 - π₀ := by linarith
  nlinarith [mul_pos (mul_pos hπ₀ h1) (sub_pos.mpr hlt)]

/-- The posterior reaches a threshold `p ∈ (0, 1)` exactly when the points reach
`logb c (p * (1 - π₀) / ((1 - p) * π₀))`. -/
private lemma le_posterior_iff {π₀ c p s : ℝ} (hπ₀ : 0 < π₀) (hπ₀1 : π₀ < 1) (hc : 1 < c)
    (hp : 0 < p) (hp1 : p < 1) :
    p ≤ c ^ s * π₀ / ((c ^ s - 1) * π₀ + 1) ↔
      Real.logb c (p * (1 - π₀) / ((1 - p) * π₀)) ≤ s := by
  have hc0 : 0 < c := lt_trans zero_lt_one hc
  have hs : 0 < c ^ s := Real.rpow_pos_of_pos hc0 s
  have hD := posterior_den_pos hπ₀ hπ₀1 hs
  have h1 : 0 < 1 - π₀ := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hq : 0 < (1 - p) * π₀ := mul_pos h1p hπ₀
  have hT : 0 < p * (1 - π₀) / ((1 - p) * π₀) := div_pos (mul_pos hp h1) hq
  rw [Real.logb_le_iff_le_rpow hc hT, le_div_iff₀ hD, div_le_iff₀ hq]
  constructor <;> intro h <;> nlinarith

/-- A posterior in `(0.9, 0.99]` is classed likely pathogenic. -/
private lemma classify_eq_likelyPathogenic {p : ℝ} (h1 : 9 / 10 < p) (h2 : p ≤ 99 / 100) :
    classify p = .likelyPathogenic := by
  unfold classify
  split_ifs <;> first | rfl | (exfalso; linarith)

/-- A posterior above `0.99` is classed pathogenic. -/
private lemma classify_eq_pathogenic {p : ℝ} (h : 99 / 100 < p) :
    classify p = .pathogenic := by
  unfold classify
  simp [h]

/-- A posterior of at most `0.9` is classed neither likely pathogenic nor pathogenic. -/
private lemma classify_ne_of_le {p : ℝ} (h : p ≤ 9 / 10) :
    classify p ≠ .likelyPathogenic ∧ classify p ≠ .pathogenic := by
  unfold classify
  split_ifs <;> first | (exfalso; linarith) | exact ⟨by decide, by decide⟩

/-- **Points-based Bayesian odds of pathogenicity.** Let `μ` be a probability measure, `P` the
measurable event that a variant is pathogenic, with prior probability `π₀ ∈ (0, 1)`, and let
`c > 1` be the base odds factor. Finitely many measurable evidence events `E i` are
independent under `μ` conditioned on `P` and under `μ` conditioned on its complement, and each
is worth `x i` points: its likelihood ratio, its conditional probability given `P` divided by
that given the complement, is `c ^ x i`. With the convention `a / 0 = 0` of the likelihood ratio,
this forces each `E i` to have positive conditional probability given the complement. Write
`S = ∑ i, x i` for the total points and `posterior s = c ^ s * π₀ / ((c ^ s - 1) * π₀ + 1)`.
Then:

* the likelihood ratio of the joint evidence `⋂ i, E i` is `c ^ S`;
* the posterior odds `Post / (1 - Post)` of `Post`, the probability of `P` given the joint
  evidence, are `c ^ S` times the prior odds `π₀ / (1 - π₀)`;
* `Post = posterior S`;
* `posterior` is strictly increasing;
* for every threshold `p ∈ (0, 1)` and every real `s`, `p ≤ posterior s` exactly when
  `logb c (p * (1 - π₀) / ((1 - p) * π₀)) ≤ s`;
* at `π₀ = 0.102` and `c = 2.08`: `|c ^ 6 - 81.0| < 0.05` and `|posterior 6 - 0.90| < 0.005`,
  with `posterior 6` classed likely pathogenic; `|c ^ 10 - 1516| < 0.5`,
  `|posterior 10 - 0.994| < 0.0005` and `0.99 ≤ posterior 10`, classed pathogenic;
  `|posterior 7 - 0.95| < 0.005`; `|c ^ 5 - 38.9| < 0.05`; and every point total `s ≤ 5` has
  `posterior s < 0.9`, so it is classed neither likely pathogenic nor pathogenic. The classes
  are those of `WantedExt.Biology.ExponentiallyScaledOddsWanted.classify`: pathogenic above
  `0.99`, likely pathogenic above `0.9` up to `0.99`.

The tolerances say that the displayed values are the exact values rounded to the digits shown.

Source: L. G. Biesecker, A. B. Byrne, S. M. Harrison et al., "ClinGen guidance for use of the
PP1/BS4 co-segregation and PP4 phenotype specificity criteria for sequence variants", The
American Journal of Human Genetics 111 (2024), 24–38, Material and methods (prior `0.102`,
naive Bayes combination), Results (the cap on locus evidence at `+5` points, the odds `38.9`,
`81.0` and `1,516`, and the posteriors of Table 2) and Discussion (odds `2.08:1` of supporting
evidence), https://doi.org/10.1016/j.ajhg.2023.11.009; the Bayesian framework is that of
Tavtigian et al. (2018, 2020), cited there. The monotonicity and threshold clauses are derived
here. -/
public theorem points_based_bayesian_odds
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Set Ω) (E : ι → Set Ω)
    (x : ι → ℝ) (π₀ c : ℝ)
    (hP : MeasurableSet P) (hE : ∀ i, MeasurableSet (E i))
    (hprior : μ.real P = π₀) (hprior_pos : 0 < π₀) (hprior_lt_one : π₀ < 1) (hc : 1 < c)
    (hindep_P : iIndepSet E μ[|P]) (hindep_B : iIndepSet E μ[|Pᶜ])
    (hpoints : ∀ i, likelihoodRatio μ P (E i) = c ^ x i) :
    let S := ∑ i, x i
    let posterior : ℝ → ℝ := fun s => c ^ s * π₀ / ((c ^ s - 1) * π₀ + 1)
    let Post := (μ[|⋂ i, E i]).real P
    likelihoodRatio μ P (⋂ i, E i) = c ^ S ∧
    Post / (1 - Post) = c ^ S * (π₀ / (1 - π₀)) ∧
    Post = posterior S ∧
    StrictMono posterior ∧
    (∀ p s : ℝ, 0 < p → p < 1 →
      (p ≤ posterior s ↔ Real.logb c (p * (1 - π₀) / ((1 - p) * π₀)) ≤ s)) ∧
    (π₀ = 0.102 → c = 2.08 →
      |c ^ (6 : ℝ) - 81.0| < 0.05 ∧ |posterior 6 - 0.90| < 0.005 ∧
        classify (posterior 6) = .likelyPathogenic ∧
      |c ^ (10 : ℝ) - 1516| < 0.5 ∧ |posterior 10 - 0.994| < 0.0005 ∧
        0.99 ≤ posterior 10 ∧ classify (posterior 10) = .pathogenic ∧
      |posterior 7 - 0.95| < 0.005 ∧
      |c ^ (5 : ℝ) - 38.9| < 0.05 ∧
      ∀ s ≤ 5, posterior s < 0.9 ∧ classify (posterior s) ≠ .likelyPathogenic ∧
        classify (posterior s) ≠ .pathogenic) := by
  intro S posterior Post
  have hc0 : 0 < c := lt_trans zero_lt_one hc
  have hJmeas : MeasurableSet (⋂ i, E i) := MeasurableSet.iInter hE
  have hpositive : ∀ i, 0 < (μ[|Pᶜ]).real (E i) := by
    intro i
    rcases (measureReal_nonneg : 0 ≤ (μ[|Pᶜ]).real (E i)).lt_or_eq with h | h
    · exact h
    · have hrat := hpoints i
      simp only [likelihoodRatio, ← h, div_zero] at hrat
      exact absurd hrat (ne_of_lt (Real.rpow_pos_of_pos hc0 _))
  have hnum_pos : ∀ i, 0 < (μ[|P]).real (E i) := by
    intro i
    have hden_ne : (μ[|Pᶜ]).real (E i) ≠ 0 := ne_of_gt (hpositive i)
    have hrat := hpoints i
    simp only [likelihoodRatio] at hrat
    rw [div_eq_iff hden_ne] at hrat
    rw [hrat]
    exact mul_pos (Real.rpow_pos_of_pos hc0 _) (hpositive i)
  have hjoint_P : (μ[|P]).real (⋂ i, E i) = ∏ i, (μ[|P]).real (E i) := by
    have h := hindep_P.meas_biInter Finset.univ
    have hbridge : (⋂ i, E i) = ⋂ i ∈ Finset.univ, E i := by simp
    simp only [measureReal_def]
    rw [hbridge, h, ENNReal.toReal_prod]
  have hjoint_B : (μ[|Pᶜ]).real (⋂ i, E i) = ∏ i, (μ[|Pᶜ]).real (E i) := by
    have h := hindep_B.meas_biInter Finset.univ
    have hbridge : (⋂ i, E i) = ⋂ i ∈ Finset.univ, E i := by simp
    simp only [measureReal_def]
    rw [hbridge, h, ENNReal.toReal_prod]
  have hse_pos : 0 < (μ[|P]).real (⋂ i, E i) := by
    rw [hjoint_P]
    exact Finset.prod_pos fun i _ => hnum_pos i
  have hsf_pos : 0 < (μ[|Pᶜ]).real (⋂ i, E i) := by
    rw [hjoint_B]
    exact Finset.prod_pos fun i _ => hpositive i
  have hOP : likelihoodRatio μ P (⋂ i, E i) = c ^ S := by
    have h1 : likelihoodRatio μ P (⋂ i, E i)
        = (μ[|P]).real (⋂ i, E i) / (μ[|Pᶜ]).real (⋂ i, E i) := rfl
    rw [h1, hjoint_P, hjoint_B, ← Finset.prod_div_distrib]
    rw [show S = ∑ i, x i from rfl, Real.rpow_sum_of_pos hc0]
    exact Finset.prod_congr rfl fun i _ => hpoints i
  have hPc : μ.real Pᶜ = 1 - π₀ := by
    rw [probReal_compl_eq_one_sub hP, hprior]
  have hP0 : π₀ ≠ 0 := ne_of_gt hprior_pos
  have h1P0 : (0 : ℝ) < 1 - π₀ := by linarith
  have hJP : μ.real ((⋂ i, E i) ∩ P) = π₀ * (μ[|P]).real (⋂ i, E i) := by
    have h1 : (μ[|P]).real (⋂ i, E i)
        = (μ P).toReal⁻¹ * (μ (P ∩ ⋂ i, E i)).toReal := by
      rw [measureReal_def, cond_apply hP, ENNReal.toReal_mul, ENNReal.toReal_inv]
    simp only [← measureReal_def] at h1
    rw [hprior] at h1
    have h2 : π₀ * (μ[|P]).real (⋂ i, E i) = μ.real (P ∩ ⋂ i, E i) := by
      rw [h1, ← mul_assoc, mul_inv_cancel₀ hP0, one_mul]
    rw [Set.inter_comm]
    exact h2.symm
  have hJB : μ.real ((⋂ i, E i) ∩ Pᶜ) = (1 - π₀) * (μ[|Pᶜ]).real (⋂ i, E i) := by
    have h1 : (μ[|Pᶜ]).real (⋂ i, E i)
        = (μ Pᶜ).toReal⁻¹ * (μ (Pᶜ ∩ ⋂ i, E i)).toReal := by
      rw [measureReal_def, cond_apply hP.compl, ENNReal.toReal_mul, ENNReal.toReal_inv]
    simp only [← measureReal_def] at h1
    rw [hPc] at h1
    have h2 : (1 - π₀) * (μ[|Pᶜ]).real (⋂ i, E i) = μ.real (Pᶜ ∩ ⋂ i, E i) := by
      rw [h1, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt h1P0), one_mul]
    rw [Set.inter_comm]
    exact h2.symm
  have hJmass : μ.real (⋂ i, E i)
      = π₀ * (μ[|P]).real (⋂ i, E i) + (1 - π₀) * (μ[|Pᶜ]).real (⋂ i, E i) := by
    have hunion : (⋂ i, E i) = ((⋂ i, E i) ∩ P) ∪ ((⋂ i, E i) ∩ Pᶜ) :=
      (Set.inter_union_compl _ _).symm
    have hdisj : Disjoint ((⋂ i, E i) ∩ P) ((⋂ i, E i) ∩ Pᶜ) :=
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right
    have hmeas : MeasurableSet ((⋂ i, E i) ∩ Pᶜ) := hJmeas.inter hP.compl
    have hμ : μ (⋂ i, E i) = μ ((⋂ i, E i) ∩ P) + μ ((⋂ i, E i) ∩ Pᶜ) := by
      conv_lhs => rw [hunion]
      rw [measure_union hdisj hmeas]
    have hfin1 : μ ((⋂ i, E i) ∩ P) ≠ ⊤ := measure_ne_top _ _
    have hfin2 : μ ((⋂ i, E i) ∩ Pᶜ) ≠ ⊤ := measure_ne_top _ _
    rw [measureReal_def, hμ, ENNReal.toReal_add hfin1 hfin2]
    simp only [← measureReal_def]
    rw [hJP, hJB]
  have hA : 0 < π₀ * (μ[|P]).real (⋂ i, E i) := mul_pos hprior_pos hse_pos
  have hB : 0 < (1 - π₀) * (μ[|Pᶜ]).real (⋂ i, E i) := mul_pos h1P0 hsf_pos
  have hcore : (μ[|⋂ i, E i]).real P
      = π₀ * (μ[|P]).real (⋂ i, E i)
        / (π₀ * (μ[|P]).real (⋂ i, E i) + (1 - π₀) * (μ[|Pᶜ]).real (⋂ i, E i)) := by
    have h1 : (μ[|⋂ i, E i]).real P
        = (μ (⋂ i, E i)).toReal⁻¹ * (μ ((⋂ i, E i) ∩ P)).toReal := by
      rw [measureReal_def, cond_apply hJmeas, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rw [h1]
    simp only [← measureReal_def]
    rw [hJP, hJmass, div_eq_mul_inv]
    exact mul_comm _ _
  have hbayes : Post = posterior S := by
    have hO : c ^ S = (μ[|P]).real (⋂ i, E i) / (μ[|Pᶜ]).real (⋂ i, E i) := by
      rw [← hOP]
      rfl
    change (μ[|⋂ i, E i]).real P = c ^ S * π₀ / ((c ^ S - 1) * π₀ + 1)
    rw [hO, hcore]
    have hsf_ne : (μ[|Pᶜ]).real (⋂ i, E i) ≠ 0 := ne_of_gt hsf_pos
    have hD_ne : π₀ * (μ[|P]).real (⋂ i, E i)
        + (1 - π₀) * (μ[|Pᶜ]).real (⋂ i, E i) ≠ 0 := ne_of_gt (by linarith)
    have hden : (((μ[|P]).real (⋂ i, E i) / (μ[|Pᶜ]).real (⋂ i, E i)) - 1) * π₀ + 1
        = (π₀ * (μ[|P]).real (⋂ i, E i)
          + (1 - π₀) * (μ[|Pᶜ]).real (⋂ i, E i)) / (μ[|Pᶜ]).real (⋂ i, E i) := by
      field_simp
      ring
    rw [hden]
    have hDf : (π₀ * (μ[|P]).real (⋂ i, E i)
        + (1 - π₀) * (μ[|Pᶜ]).real (⋂ i, E i)) / (μ[|Pᶜ]).real (⋂ i, E i) ≠ 0 :=
      div_ne_zero hD_ne hsf_ne
    field_simp
  have hS_pos : 0 < c ^ S := Real.rpow_pos_of_pos hc0 S
  have hDS := posterior_den_pos hprior_pos hprior_lt_one hS_pos
  have hodds : Post / (1 - Post) = c ^ S * (π₀ / (1 - π₀)) := by
    rw [hbayes]
    change c ^ S * π₀ / ((c ^ S - 1) * π₀ + 1) / (1 - c ^ S * π₀ / ((c ^ S - 1) * π₀ + 1))
      = c ^ S * (π₀ / (1 - π₀))
    have hDne : (c ^ S - 1) * π₀ + 1 ≠ 0 := ne_of_gt hDS
    have hone : 1 - c ^ S * π₀ / ((c ^ S - 1) * π₀ + 1)
        = (1 - π₀) / ((c ^ S - 1) * π₀ + 1) := by
      rw [eq_div_iff hDne, sub_mul, div_mul_cancel₀ _ hDne]
      ring
    rw [hone, div_div_div_cancel_right₀ hDne, mul_div_assoc]
  have hmono : StrictMono posterior := posterior_strictMono hprior_pos hprior_lt_one hc
  have hthreshold : ∀ p s : ℝ, 0 < p → p < 1 →
      (p ≤ posterior s ↔ Real.logb c (p * (1 - π₀) / ((1 - p) * π₀)) ≤ s) :=
    fun p s hp hp1 => le_posterior_iff hprior_pos hprior_lt_one hc hp hp1
  have hcalib : π₀ = 0.102 → c = 2.08 →
      |c ^ (6 : ℝ) - 81.0| < 0.05 ∧ |posterior 6 - 0.90| < 0.005 ∧
        classify (posterior 6) = .likelyPathogenic ∧
      |c ^ (10 : ℝ) - 1516| < 0.5 ∧ |posterior 10 - 0.994| < 0.0005 ∧
        0.99 ≤ posterior 10 ∧ classify (posterior 10) = .pathogenic ∧
      |posterior 7 - 0.95| < 0.005 ∧
      |c ^ (5 : ℝ) - 38.9| < 0.05 ∧
      ∀ s ≤ 5, posterior s < 0.9 ∧ classify (posterior s) ≠ .likelyPathogenic ∧
        classify (posterior s) ≠ .pathogenic := by
    intro hπ hc'
    have hpow : ∀ n : ℕ, c ^ (n : ℝ) = (2.08 : ℝ) ^ n := by
      intro n
      rw [hc', Real.rpow_natCast]
    have hpost : ∀ n : ℕ, posterior n
        = (2.08 : ℝ) ^ n * 0.102 / (((2.08 : ℝ) ^ n - 1) * 0.102 + 1) := by
      intro n
      change c ^ (n : ℝ) * π₀ / ((c ^ (n : ℝ) - 1) * π₀ + 1) = _
      rw [hpow, hπ]
    have h5 : posterior 5 = (2.08 : ℝ) ^ 5 * 0.102 / (((2.08 : ℝ) ^ 5 - 1) * 0.102 + 1) := by
      exact_mod_cast hpost 5
    have h6 : posterior 6 = (2.08 : ℝ) ^ 6 * 0.102 / (((2.08 : ℝ) ^ 6 - 1) * 0.102 + 1) := by
      exact_mod_cast hpost 6
    have h7 : posterior 7 = (2.08 : ℝ) ^ 7 * 0.102 / (((2.08 : ℝ) ^ 7 - 1) * 0.102 + 1) := by
      exact_mod_cast hpost 7
    have h10 : posterior 10
        = (2.08 : ℝ) ^ 10 * 0.102 / (((2.08 : ℝ) ^ 10 - 1) * 0.102 + 1) := by
      exact_mod_cast hpost 10
    have c5 : c ^ (5 : ℝ) = (2.08 : ℝ) ^ 5 := by exact_mod_cast hpow 5
    have c6 : c ^ (6 : ℝ) = (2.08 : ℝ) ^ 6 := by exact_mod_cast hpow 6
    have c10 : c ^ (10 : ℝ) = (2.08 : ℝ) ^ 10 := by exact_mod_cast hpow 10
    have hp5 : posterior 5 < 9 / 10 := by
      rw [h5, div_lt_iff₀ (by norm_num)]
      norm_num
    have hp6lo : 9 / 10 < posterior 6 := by
      rw [h6, lt_div_iff₀ (by norm_num)]
      norm_num
    have hp6hi : posterior 6 < 905 / 1000 := by
      rw [h6, div_lt_iff₀ (by norm_num)]
      norm_num
    have hp10lo : 9937 / 10000 < posterior 10 := by
      rw [h10, lt_div_iff₀ (by norm_num)]
      norm_num
    have hp10hi : posterior 10 < 9945 / 10000 := by
      rw [h10, div_lt_iff₀ (by norm_num)]
      norm_num
    have hp7lo : 945 / 1000 < posterior 7 := by
      rw [h7, lt_div_iff₀ (by norm_num)]
      norm_num
    have hp7hi : posterior 7 < 955 / 1000 := by
      rw [h7, div_lt_iff₀ (by norm_num)]
      norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [c6, abs_sub_lt_iff]
      norm_num
    · rw [abs_sub_lt_iff]
      constructor <;> norm_num <;> linarith
    · exact classify_eq_likelyPathogenic hp6lo (by linarith)
    · rw [c10, abs_sub_lt_iff]
      norm_num
    · rw [abs_sub_lt_iff]
      constructor <;> norm_num <;> linarith
    · norm_num
      linarith
    · exact classify_eq_pathogenic (by linarith)
    · rw [abs_sub_lt_iff]
      constructor <;> norm_num <;> linarith
    · rw [c5, abs_sub_lt_iff]
      norm_num
    · intro s hs
      have hle : posterior s ≤ posterior 5 := hmono.monotone hs
      have hlt : posterior s < 9 / 10 := lt_of_le_of_lt hle hp5
      refine ⟨by norm_num; linarith, classify_ne_of_le hlt.le⟩
  exact ⟨hOP, hodds, hbayes, hmono, hthreshold, hcalib⟩

end Domains.Biology.StatisticalGenetics.PointsBasedPathogenicityOdds
