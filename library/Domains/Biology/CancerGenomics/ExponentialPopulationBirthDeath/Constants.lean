/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.DiscountedMarks
public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Kendall
import Mathlib.Tactic

/-!
# Coefficients for the spectrum and mutation burden

Apply the size law inside the discounted mark integrals and evaluate them
using the spectrum and burden identities for Kendall's probabilities.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a ν : ℝ} {u : PMF ℕ}

private lemma positive_test (a t : ℝ) (u : PMF ℕ) :
    testProb a u (0 < ·) t = 1 - sizeProb a u t 0 := by
  have hm : Measurable (fun ω ↦ popSize a ω t) :=
    (measurable_popSize a).comp (measurable_const.prodMk measurable_id)
  have he : {ω | 0 < popSize a ω t} = {ω | popSize a ω t = 0}ᶜ := by
    ext ω
    simp [Nat.pos_iff_ne_zero]
  rw [testProb_eq, he, measureReal_compl (measurableSet_eq_fun hm measurable_const),
    probReal_univ]
  rfl

/-- For positive rates, binary offspring favoring a split, and clone size
`j ≥ 1`, the spectrum coefficient is the birth–death series times the
mutation rate and survival probability, divided by the growth rate. -/
public theorem spectrum_coefficient (ha : 0 < a) (hν : 0 < ν) (hu : u 0 + u 2 = 1)
    (hlt : u 0 < u 2) {j : ℕ} (hj : 1 ≤ j) :
    coefficient a u (markToll a ν (· = j)) =
      ν * (1 - (u 0).toReal / (u 2).toReal) / growthRate a u *
        bdSfsConstant ((u 0).toReal / (u 2).toReal) j := by
  have hd : 0 ≤ a * (u 0).toReal := by positivity
  have hdb := mul_lt_mul_of_pos_left
    ((ENNReal.toReal_lt_toReal (u.apply_ne_top _) (u.apply_ne_top _)).mpr hlt) ha
  have hp : (u 0).toReal / (u 2).toReal < 1 := by
    rw [← mul_div_mul_left _ _ ha.ne']
    exact (div_lt_one (hd.trans_lt hdb)).mpr hdb
  have hk := sfsConstant_kendall hd hdb hj
  rw [mul_div_mul_left _ _ ha.ne', ← growthRate_binary hu,
    ← (hasSum_bdSfsConstant (by positivity) hp hj).tsum_eq] at hk
  rw [coefficient_markToll ha hν hu (growth_pos ha hu hlt)]
  trans ν * sfsConstant (growthRate a u)
    (MathlibExt.Probability.LinearBirthDeath.prob (a * (u 2).toReal) (a * (u 0).toReal)) j
  · congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [← sizeProb_eq_kendall ha hu hlt (le_of_lt ht), testProb_eq]
    rfl
  · rw [hk, bdSfsConstant]
    ring

/-- For positive rates and a supercritical binary law, the coefficient of
all marks still carried by living individuals is the explicit birth–death
burden constant times the ratio of the mutation rate to growth. -/
public theorem burden_coefficient (ha : 0 < a) (hν : 0 < ν) (hu : u 0 + u 2 = 1)
    (hlt : u 0 < u 2) :
    coefficient a u (markToll a ν (0 < ·)) =
      ν / growthRate a u * bdBurdenConstant ((u 0).toReal / (u 2).toReal) := by
  have hd : 0 ≤ a * (u 0).toReal := by positivity
  have hdb := mul_lt_mul_of_pos_left
    ((ENNReal.toReal_lt_toReal (u.apply_ne_top _) (u.apply_ne_top _)).mpr hlt) ha
  have hk := burdenConstant_kendall hd hdb
  rw [mul_div_mul_left _ _ ha.ne', ← growthRate_binary hu] at hk
  rw [coefficient_markToll ha hν hu (growth_pos ha hu hlt)]
  trans ν * burdenConstant (growthRate a u)
    (MathlibExt.Probability.LinearBirthDeath.prob (a * (u 2).toReal) (a * (u 0).toReal))
  · congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [← sizeProb_eq_kendall ha hu hlt (le_of_lt ht), positive_test]
  · rw [hk]
    ring

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
