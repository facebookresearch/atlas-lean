/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.ExponentiallyScaledOdds
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bayesian consistency of the ACMG/AMP combining rules

`WantedExt.Biology.ACMGAMPCombiningRulesWanted.combiningRules` enumerates the seventeen
modeled evidence combinations. `WantedExt.Biology.ACMGAMPCombiningRulesWanted.combinedExponent`,
`WantedExt.Biology.ACMGAMPCombiningRulesWanted.combinedOdds`, and
`WantedExt.Biology.ACMGAMPCombiningRulesWanted.posterior` give their calibrated Bayesian values.
`WantedExt.Biology.ACMGAMPCombiningRulesWanted.roundThree`,
`WantedExt.Biology.ACMGAMPCombiningRulesWanted.inBand`, and
`WantedExt.Biology.ACMGAMPCombiningRulesWanted.consistent` specify rounding and classification.

## Main results

`WantedExt.Biology.ACMGAMPCombiningRulesWanted.bayesian_consistency` proves the numerical
bounds, classification bands, and exhaustive characterization of the two inconsistent rules.

Source: S. V. Tavtigian, M. S. Greenblatt, S. M. Harrison et al.,
"Modeling the ACMG/AMP variant classification guidelines as a Bayesian
classification framework", Genetics in Medicine (2018), Results and Table 1,
https://doi.org/10.1038/gim.2017.210.
-/

@[expose] public section

namespace WantedExt.Biology.ACMGAMPCombiningRulesWanted

open WantedExt.Biology.ExponentiallyScaledOddsWanted

def combiningRules : Fin 17 → Classification × (EvidenceKind → ℕ) :=
  ![(.pathogenic, evidenceCount 0 0 1 1 0 0),
    (.pathogenic, evidenceCount 0 2 0 1 0 0),
    (.pathogenic, evidenceCount 1 1 0 1 0 0),
    (.pathogenic, evidenceCount 2 0 0 1 0 0),
    (.pathogenic, evidenceCount 0 0 2 0 0 0),
    (.pathogenic, evidenceCount 0 3 1 0 0 0),
    (.pathogenic, evidenceCount 2 2 1 0 0 0),
    (.pathogenic, evidenceCount 4 1 1 0 0 0),
    (.likelyPathogenic, evidenceCount 0 1 0 1 0 0),
    (.likelyPathogenic, evidenceCount 0 1 1 0 0 0),
    (.likelyPathogenic, evidenceCount 2 0 1 0 0 0),
    (.likelyPathogenic, evidenceCount 0 3 0 0 0 0),
    (.likelyPathogenic, evidenceCount 2 2 0 0 0 0),
    (.likelyPathogenic, evidenceCount 4 1 0 0 0 0),
    (.benign, evidenceCount 0 0 0 0 0 2),
    (.likelyBenign, evidenceCount 0 0 0 0 1 1),
    (.likelyBenign, evidenceCount 0 0 0 0 2 0)]

noncomputable def combinedExponent (r : Fin 17) : ℝ :=
  let N := (combiningRules r).2
  (N .supporting : ℝ) / 8 + (N .moderate : ℝ) / 4 +
    (N .strong : ℝ) / 2 + (N .veryStrong : ℝ) -
    (N .benignSupporting : ℝ) / 8 - (N .benignStrong : ℝ) / 2

noncomputable def combinedOdds (r : Fin 17) : ℝ :=
  (350 : ℝ) ^ combinedExponent r

noncomputable def posterior (r : Fin 17) : ℝ :=
  combinedOdds r * (1 / 10) / ((combinedOdds r - 1) * (1 / 10) + 1)

noncomputable def roundThree (p : ℝ) : ℝ :=
  (⌊1000 * p + 1 / 2⌋ : ℤ) / (1000 : ℝ)

def inBand : Classification → ℝ → Prop
  | .pathogenic, p => 99 / 100 < p
  | .likelyPathogenic, p => 9 / 10 ≤ p ∧ p ≤ 99 / 100
  | .likelyBenign, p => 1 / 1000 ≤ p ∧ p < 1 / 10
  | .benign, p => p < 1 / 1000
  | .uncertainSignificance, _ => False

def consistent (r : Fin 17) : Prop :=
  inBand (combiningRules r).1 (posterior r) ∨
    ((combiningRules r).1 = .likelyPathogenic ∧
      inBand .likelyPathogenic (roundThree (posterior r)))

private lemma posterior_eq (r : Fin 17) :
    posterior r = combinedOdds r / (combinedOdds r + 9) := by
  have hpos : 0 < combinedOdds r := Real.rpow_pos_of_pos (by norm_num) _
  unfold posterior
  have hden : (combinedOdds r - 1) * (1 / 10) + 1 ≠ 0 := by linarith
  have hden' : combinedOdds r + 9 ≠ 0 := by linarith
  apply (div_eq_div_iff hden hden').mpr
  ring

private lemma posterior_bounds (r : Fin 17) (l u : ℝ)
    (hl : l * (combinedOdds r + 9) < combinedOdds r)
    (hu : combinedOdds r < u * (combinedOdds r + 9)) :
    l < posterior r ∧ posterior r < u := by
  have hden : 0 < combinedOdds r + 9 := by
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 350) (combinedExponent r)
    change 0 < combinedOdds r at this
    linarith
  rw [posterior_eq]
  exact ⟨(lt_div_iff₀ hden).mpr hl, (div_lt_iff₀ hden).mpr hu⟩

private lemma five_fourths_bounds :
    1513.8 < (350 : ℝ) ^ (5 / 4 : ℝ) ∧
    (350 : ℝ) ^ (5 / 4 : ℝ) < 1513.9 := by
  have hp : 0 ≤ (350 : ℝ) ^ (5 / 4 : ℝ) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have he : ((350 : ℝ) ^ (5 / 4 : ℝ)) ^ (4 : ℕ) =
      (350 : ℝ) ^ (5 : ℤ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  constructor
  · apply lt_of_pow_lt_pow_left₀ 4 hp
    rw [he]
    norm_num
  · apply lt_of_pow_lt_pow_left₀ 4 (by norm_num)
    rw [he]
    norm_num

private lemma three_fourths_bounds :
    80.919 < (350 : ℝ) ^ (3 / 4 : ℝ) ∧
    (350 : ℝ) ^ (3 / 4 : ℝ) < 80.920 := by
  have hp : 0 ≤ (350 : ℝ) ^ (3 / 4 : ℝ) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have he : ((350 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) =
      (350 : ℝ) ^ (3 : ℤ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  constructor
  · apply lt_of_pow_lt_pow_left₀ 4 hp
    rw [he]
    norm_num
  · apply lt_of_pow_lt_pow_left₀ 4 (by norm_num)
    rw [he]
    norm_num

private lemma neg_five_eighths_bounds :
    0.02570 < (350 : ℝ) ^ (-5 / 8 : ℝ) ∧
    (350 : ℝ) ^ (-5 / 8 : ℝ) < 0.02571 := by
  have hp : 0 ≤ (350 : ℝ) ^ (-5 / 8 : ℝ) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have he : ((350 : ℝ) ^ (-5 / 8 : ℝ)) ^ (8 : ℕ) =
      (350 : ℝ) ^ (-5 : ℤ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  constructor
  · apply lt_of_pow_lt_pow_left₀ 8 hp
    rw [he]
    norm_num
  · apply lt_of_pow_lt_pow_left₀ 8 (by norm_num)
    rw [he]
    norm_num

private lemma neg_one_fourth_bounds :
    0.23119 < (350 : ℝ) ^ (-1 / 4 : ℝ) ∧
    (350 : ℝ) ^ (-1 / 4 : ℝ) < 0.23120 := by
  have hp : 0 ≤ (350 : ℝ) ^ (-1 / 4 : ℝ) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have he : ((350 : ℝ) ^ (-1 / 4 : ℝ)) ^ (4 : ℕ) =
      (350 : ℝ) ^ (-1 : ℤ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  constructor
  · apply lt_of_pow_lt_pow_left₀ 4 hp
    rw [he]
    norm_num
  · apply lt_of_pow_lt_pow_left₀ 4 (by norm_num)
    rw [he]
    norm_num

private lemma rounded_band (p : ℝ) (hl : 0.89985 < p) (hu : p < 0.89995) :
    roundThree p = 0.900 ∧ inBand .likelyPathogenic (roundThree p) := by
  have hf : ⌊1000 * p + 1 / 2⌋ = (900 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    constructor <;> norm_num <;> linarith
  have hr : roundThree p = 0.900 := by
    unfold roundThree
    rw [hf]
    norm_num
  exact ⟨hr, by rw [hr]; norm_num [inBand]⟩

private lemma rounded_not_likely (p : ℝ) (hp : 0.994 < p) :
    ¬ inBand .likelyPathogenic (roundThree p) := by
  have hf : (994 : ℤ) ≤ ⌊1000 * p + 1 / 2⌋ :=
    Int.le_floor.mpr (by norm_num; linarith)
  have hcast : (994 : ℝ) ≤ (⌊1000 * p + 1 / 2⌋ : ℤ) := by exact_mod_cast hf
  rintro ⟨_, hu⟩
  change (⌊1000 * p + 1 / 2⌋ : ℤ) / (1000 : ℝ) ≤ 99 / 100 at hu
  linarith

private lemma rounded_exponent (r : Fin 17) (hl : 9 ≤ r.val) (hu : r.val ≤ 13) :
    combinedExponent r = 3 / 4 ∧ (combiningRules r).1 = .likelyPathogenic := by
  fin_cases r <;> norm_num [combinedExponent, combiningRules, evidenceCount] at *

private lemma pathogenic_exponent (r : Fin 17) (hu : r.val < 8) (hne : r ≠ 4) :
    5 / 4 ≤ combinedExponent r ∧ (combiningRules r).1 = .pathogenic := by
  fin_cases r <;> norm_num [combinedExponent, combiningRules, evidenceCount] at *

/-- **Bayesian consistency of the ACMG/AMP combining rules.** At exponential scale
`X = 2`, very-strong pathogenic odds `350`, and prior `0.10`, exactly two of the
seventeen modeled combinations are inconsistent: pathogenic rule (ii), two strong
items, and likely-pathogenic rule (i), one very strong and one moderate item.

The table uses the minimum evidence counts of the eight pathogenic, six likely
pathogenic, one benign, and two likely-benign combinations in that order. Indices
`0–3` are pathogenic (i)(a–d), `4` is pathogenic (ii), `5–7` are pathogenic
(iii)(a–c), `8–13` are likely pathogenic (i–vi), and `14–16` are the three benign
combinations. The eighteenth criterion, stand-alone BA1, has no index in this model.
Counts are in the prerequisite's six evidence categories; benign counts contribute
negative exponents. Combined odds and posterior are the calibrated model formulas.

Consistency uses the page's bands, including the closed lower likely-pathogenic
endpoint `0.900`. A likely-pathogenic combination is also counted as consistent
when its posterior rounded to three decimals lies in that band. Rounding means
`floor (1000 * p + 1/2) / 1000`; the five exponent-`3/4` combinations have exact
posterior below `0.900` but rounded posterior `0.900`. All decimal approximations
below are specified by explicit absolute-error bounds.

Source: S. V. Tavtigian, M. S. Greenblatt, S. M. Harrison et al.,
"Modeling the ACMG/AMP variant classification guidelines as a Bayesian
classification framework", Genetics in Medicine (2018), Results and Table 1,
https://doi.org/10.1038/gim.2017.210. -/
public theorem bayesian_consistency :
    (∀ r : Fin 17, posterior r = combinedOdds r / (combinedOdds r + 9)) ∧
    (combinedExponent 4 = 1 ∧ combinedOdds 4 = 350 ∧
      posterior 4 = 35 / 35.9 ∧ |posterior 4 - 0.975| < 0.0005 ∧
      inBand .likelyPathogenic (posterior 4) ∧
      ¬ inBand .pathogenic (posterior 4)) ∧
    (combinedExponent 8 = 5 / 4 ∧
      combinedOdds 8 = (350 : ℝ) ^ (5 / 4 : ℝ) ∧
      |combinedOdds 8 - 1514| < 0.5 ∧ |posterior 8 - 0.994| < 0.0005 ∧
      inBand .pathogenic (posterior 8) ∧
      ¬ inBand .likelyPathogenic (posterior 8)) ∧
    (∀ r : Fin 17, 9 ≤ r.val → r.val ≤ 13 →
      combinedExponent r = 3 / 4 ∧
      combinedOdds r = (350 : ℝ) ^ (3 / 4 : ℝ) ∧
      |combinedOdds r - 80.92| < 0.005 ∧
      |posterior r - 0.8999| < 0.00005 ∧ posterior r < 0.9 ∧
      roundThree (posterior r) = 0.900 ∧
      inBand .likelyPathogenic (roundThree (posterior r)) ∧ consistent r) ∧
    (combinedExponent 0 = 3 / 2 ∧
      ∀ r : Fin 17, r.val < 8 → r ≠ 4 →
        0.994 ≤ posterior r ∧ inBand .pathogenic (posterior r) ∧ consistent r) ∧
    (combinedExponent 14 = -1 ∧
      |posterior 14 - 0.00032| < 0.000005 ∧
      inBand .benign (posterior 14) ∧ consistent 14) ∧
    (combinedExponent 15 = -5 / 8 ∧
      |posterior 15 - 0.0028| < 0.00005 ∧
      inBand .likelyBenign (posterior 15) ∧ consistent 15) ∧
    (combinedExponent 16 = -1 / 4 ∧
      combinedOdds 16 = (350 : ℝ) ^ (-1 / 4 : ℝ) ∧
      |combinedOdds 16 - 0.23| < 0.005 ∧ |posterior 16 - 0.025| < 0.0005 ∧
      inBand .likelyBenign (posterior 16) ∧ consistent 16) ∧
    (∀ r : Fin 17, ¬ consistent r ↔ r = 4 ∨ r = 8)
    := by
  have h4e : combinedExponent 4 = 1 := by
    norm_num [combinedExponent, combiningRules, evidenceCount]
  have h4o : combinedOdds 4 = 350 := by
    rw [combinedOdds, h4e, Real.rpow_one]
  have h4p : posterior 4 = 35 / 35.9 := by rw [posterior_eq, h4o]; norm_num
  have h4l : inBand .likelyPathogenic (posterior 4) := by rw [h4p]; norm_num [inBand]
  have h4n : ¬ inBand .pathogenic (posterior 4) := by rw [h4p]; norm_num [inBand]
  have h4 : combinedExponent 4 = 1 ∧ combinedOdds 4 = 350 ∧
      posterior 4 = 35 / 35.9 ∧ |posterior 4 - 0.975| < 0.0005 ∧
      inBand .likelyPathogenic (posterior 4) ∧ ¬ inBand .pathogenic (posterior 4) :=
    ⟨h4e, h4o, h4p, by rw [h4p]; norm_num, h4l, h4n⟩
  have h8e : combinedExponent 8 = 5 / 4 := by
    norm_num [combinedExponent, combiningRules, evidenceCount]
  have h8o : combinedOdds 8 = (350 : ℝ) ^ (5 / 4 : ℝ) := by rw [combinedOdds, h8e]
  have h8b : 1513.8 < combinedOdds 8 ∧ combinedOdds 8 < 1513.9 := by
    rw [h8o]
    exact five_fourths_bounds
  have h8p : 0.994 < posterior 8 ∧ posterior 8 < 0.9942 :=
    posterior_bounds 8 _ _ (by linarith [h8b.1]) (by linarith [h8b.2])
  have h8n : ¬ inBand .likelyPathogenic (posterior 8) := by
    rintro ⟨_, hu⟩
    linarith [h8p.1]
  have h8 : combinedExponent 8 = 5 / 4 ∧
      combinedOdds 8 = (350 : ℝ) ^ (5 / 4 : ℝ) ∧
      |combinedOdds 8 - 1514| < 0.5 ∧ |posterior 8 - 0.994| < 0.0005 ∧
      inBand .pathogenic (posterior 8) ∧ ¬ inBand .likelyPathogenic (posterior 8) :=
    ⟨h8e, h8o, by rw [abs_sub_lt_iff]; constructor <;> linarith [h8b.1, h8b.2],
      by rw [abs_sub_lt_iff]; constructor <;> linarith [h8p.1, h8p.2],
      by dsimp [inBand]; linarith [h8p.1], h8n⟩
  have hround : ∀ r : Fin 17, 9 ≤ r.val → r.val ≤ 13 →
      combinedExponent r = 3 / 4 ∧ combinedOdds r = (350 : ℝ) ^ (3 / 4 : ℝ) ∧
      |combinedOdds r - 80.92| < 0.005 ∧ |posterior r - 0.8999| < 0.00005 ∧
      posterior r < 0.9 ∧ roundThree (posterior r) = 0.900 ∧
      inBand .likelyPathogenic (roundThree (posterior r)) ∧ consistent r := by
    intro r hl hu
    obtain ⟨he, hc⟩ := rounded_exponent r hl hu
    have ho : combinedOdds r = (350 : ℝ) ^ (3 / 4 : ℝ) := by rw [combinedOdds, he]
    have hb : 80.919 < combinedOdds r ∧ combinedOdds r < 80.920 := by
      rw [ho]
      exact three_fourths_bounds
    have hp : 0.89985 < posterior r ∧ posterior r < 0.89995 :=
      posterior_bounds r _ _ (by linarith [hb.1]) (by linarith [hb.2])
    obtain ⟨hr, hband⟩ := rounded_band (posterior r) hp.1 hp.2
    exact ⟨he, ho, by rw [abs_sub_lt_iff]; constructor <;> linarith [hb.1, hb.2],
      by rw [abs_sub_lt_iff]; constructor <;> linarith [hp.1, hp.2],
      by linarith [hp.2], hr, hband, Or.inr ⟨hc, hband⟩⟩
  have hpath : ∀ r : Fin 17, r.val < 8 → r ≠ 4 →
      0.994 ≤ posterior r ∧ inBand .pathogenic (posterior r) ∧ consistent r := by
    intro r hu hne
    obtain ⟨he, hc⟩ := pathogenic_exponent r hu hne
    have ho : (350 : ℝ) ^ (5 / 4 : ℝ) ≤ combinedOdds r :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    have hb : 1513.8 < combinedOdds r := lt_of_lt_of_le five_fourths_bounds.1 ho
    have hp : 0.994 < posterior r := by
      rw [posterior_eq]
      apply (lt_div_iff₀ (by linarith : 0 < combinedOdds r + 9)).mpr
      linarith
    have hband : inBand .pathogenic (posterior r) := by dsimp [inBand]; linarith
    exact ⟨hp.le, hband, Or.inl (by rw [hc]; exact hband)⟩
  have h0 : combinedExponent 0 = 3 / 2 := by
    norm_num [combinedExponent, combiningRules, evidenceCount]
  have h14e : combinedExponent 14 = -1 := by
    norm_num [combinedExponent, combiningRules, evidenceCount]
  have h14o : combinedOdds 14 = 1 / 350 := by
    rw [combinedOdds, h14e]
    norm_num
  have h14p : posterior 14 = 1 / 3151 := by rw [posterior_eq, h14o]; norm_num
  have h14band : inBand .benign (posterior 14) := by rw [h14p]; norm_num [inBand]
  have h14c : consistent 14 := by
    apply Or.inl
    change inBand .benign (posterior 14)
    exact h14band
  have h14 : combinedExponent 14 = -1 ∧ |posterior 14 - 0.00032| < 0.000005 ∧
      inBand .benign (posterior 14) ∧ consistent 14 :=
    ⟨h14e, by rw [h14p]; norm_num, h14band, h14c⟩
  have h15e : combinedExponent 15 = -5 / 8 := by
    norm_num [combinedExponent, combiningRules, evidenceCount]
  have h15b : 0.02570 < combinedOdds 15 ∧ combinedOdds 15 < 0.02571 := by
    rw [combinedOdds, h15e]
    exact neg_five_eighths_bounds
  have h15p : 0.00275 < posterior 15 ∧ posterior 15 < 0.00285 :=
    posterior_bounds 15 _ _ (by linarith [h15b.1]) (by linarith [h15b.2])
  have h15band : inBand .likelyBenign (posterior 15) := by
    constructor <;> linarith [h15p.1, h15p.2]
  have h15c : consistent 15 := by
    apply Or.inl
    change inBand .likelyBenign (posterior 15)
    exact h15band
  have h15 : combinedExponent 15 = -5 / 8 ∧ |posterior 15 - 0.0028| < 0.00005 ∧
      inBand .likelyBenign (posterior 15) ∧ consistent 15 :=
    ⟨h15e, by rw [abs_sub_lt_iff]; constructor <;> linarith [h15p.1, h15p.2],
      h15band, h15c⟩
  have h16e : combinedExponent 16 = -1 / 4 := by
    norm_num [combinedExponent, combiningRules, evidenceCount]
  have h16o : combinedOdds 16 = (350 : ℝ) ^ (-1 / 4 : ℝ) := by rw [combinedOdds, h16e]
  have h16b : 0.23119 < combinedOdds 16 ∧ combinedOdds 16 < 0.23120 := by
    rw [h16o]
    exact neg_one_fourth_bounds
  have h16p : 0.0245 < posterior 16 ∧ posterior 16 < 0.0255 :=
    posterior_bounds 16 _ _ (by linarith [h16b.1]) (by linarith [h16b.2])
  have h16band : inBand .likelyBenign (posterior 16) := by
    constructor <;> linarith [h16p.1, h16p.2]
  have h16c : consistent 16 := by
    apply Or.inl
    change inBand .likelyBenign (posterior 16)
    exact h16band
  have h16 : combinedExponent 16 = -1 / 4 ∧
      combinedOdds 16 = (350 : ℝ) ^ (-1 / 4 : ℝ) ∧
      |combinedOdds 16 - 0.23| < 0.005 ∧ |posterior 16 - 0.025| < 0.0005 ∧
      inBand .likelyBenign (posterior 16) ∧ consistent 16 :=
    ⟨h16e, h16o, by rw [abs_sub_lt_iff]; constructor <;> linarith [h16b.1, h16b.2],
      by rw [abs_sub_lt_iff]; constructor <;> linarith [h16p.1, h16p.2], h16band, h16c⟩
  have hn4 : ¬ consistent 4 := by
    change ¬ (inBand .pathogenic (posterior 4) ∨
      (Classification.pathogenic = .likelyPathogenic ∧ _))
    simpa using h4n
  have hn8 : ¬ consistent 8 := by
    change ¬ (inBand .likelyPathogenic (posterior 8) ∨
      (Classification.likelyPathogenic = .likelyPathogenic ∧ _))
    simpa [h8n] using rounded_not_likely (posterior 8) h8p.1
  refine ⟨posterior_eq, h4, h8, hround, ⟨h0, hpath⟩, h14, h15, h16, ?_⟩
  intro r
  by_cases hr4 : r = 4
  · subst r
    simp [hn4]
  by_cases hr8 : r = 8
  · subst r
    simp [hn8]
  have hc : consistent r := by
    by_cases hu : r.val < 8
    · exact (hpath r hu hr4).2.2
    by_cases hl : r.val ≤ 13
    · have hne : r.val ≠ 8 := by
        intro he
        apply hr8
        apply Fin.ext
        exact he
      exact (hround r (by omega) hl).2.2.2.2.2.2.2
    fin_cases r <;> norm_num at hu <;> norm_num at hl
    · exact h14c
    · exact h15c
    · exact h16c
  simp [hc, hr4, hr8]

end WantedExt.Biology.ACMGAMPCombiningRulesWanted
