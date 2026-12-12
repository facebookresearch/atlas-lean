/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PassengerMutationFraction

/-! # Tests for the eventual fraction of a surviving passenger mutation -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open Domains.Biology.CancerGenomics.PassengerMutationFraction

-- One competitor: half of the probability is an atom, half is uniform.
example : (fractionLaw 1 (1/2)).real (Iic (1/2)) = 1/4 := by
  rw [fractionLaw_cdf _ (by constructor <;> norm_num) (by constructor <;> norm_num)]
  norm_num

example : (∫ x, x ∂fractionLaw 1 (1/2)) = 3/4 := by
  rw [expectation_fractionLaw _ (by constructor <;> norm_num)]
  norm_num

-- Two competitors: weights 1/4, 1/2, 1/4; the zero-survivor term is absent from the interior CDF.
example : survivorWeight 2 (1/2) 0 = 1/4 ∧ survivorWeight 2 (1/2) 1 = 1/2 ∧
    survivorWeight 2 (1/2) 2 = 1/4 := by norm_num [survivorWeight, Nat.choose]

example : (∑ i ∈ Finset.Ico 1 3, survivorWeight 2 (1/2) i * (1 - (1 - 1/2) ^ i)) = 7/16 := by
  rw [binomial_cdf_identity 2]
  norm_num

example : (fractionLaw 2 (1/2)).real (Ioi (1/2)) = 9/16 := by
  rw [fractionLaw_tail _ (by constructor <;> norm_num) (by constructor <;> norm_num)]
  norm_num

example : HasDerivAt (fun x ↦ (fractionLaw 2 (1/2)).real (Iic x)) (3/4) (1/2) := by
  convert hasDerivAt_fractionLaw_cdf 2 (δ := 1/2) (α := 1/2)
    (by constructor <;> norm_num) (by constructor <;> norm_num) using 1
  norm_num [density]

example : (∫ x, x ∂fractionLaw 2 (1/2)) = 7/12 := by
  rw [expectation_fractionLaw _ (by constructor <;> norm_num)]
  norm_num

-- At exactly one the CDF includes the atom; the strict tail there is zero, not 1/4.
example : (fractionLaw 2 (1/2)).real {1} = 1/4 ∧ (fractionLaw 2 (1/2)).real (Iic 1) = 1 ∧
    (fractionLaw 2 (1/2)).real (Ioi 1) = 0 := by
  have hd : (1/2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  let := isProbabilityMeasure_fractionLaw 2 hd
  rw [fractionLaw_atom _ hd.1, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    fractionLaw_Iic_one _ hd]
  norm_num

-- The pure-birth CDF has no atom and yields the usual Beta probabilities.
example (z : ℕ) {α : ℝ} (ha : α ∈ Ico 0 1) :
    (fractionLaw z 0).real (Iic α) = 1 - (1 - α) ^ z := by
  simpa using fractionLaw_cdf z (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) ha

example : (fractionLaw 2 0).real {1} = 0 ∧ (∫ x, x ∂fractionLaw 2 0) = 1/3 := by
  rw [fractionLaw_atom _ le_rfl, expectation_pure_birth]
  norm_num

example : (betaMeasure 1 2).real (Iic (1/2)) = 3/4 := by
  have h : fractionLaw 2 0 = betaMeasure 1 2 := by
    simpa using fractionLaw_pure_birth_eq_beta (i := 2) (by decide)
  rw [← h]
  rw [fractionLaw_cdf _ (by constructor <;> norm_num) (by constructor <;> norm_num)]
  norm_num

-- The binomial draw followed by a conditional ratio has the correct law on a non-CDF event.
example : ((binomial 2 ⟨1 - 1/2, by norm_num, by norm_num⟩).bind
    (conditionalFractionLaw (1/2))).real {1} = 1/4 := by
  have hd : (1/2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  rw [binomial_bind_conditionalFractionLaw 2 hd (by norm_num), fractionLaw_atom 2 hd.1]
  norm_num

-- At zero deaths both competitors survive, so the complete two-stage measure reduces to Beta.
example : (binomial 2 ⟨1 - 0, by norm_num, by norm_num⟩).bind (conditionalFractionLaw 1) =
    betaMeasure 1 2 := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  rw [binomial_bind_conditionalFractionLaw 2 h0 zero_lt_one]
  simpa using fractionLaw_pure_birth_eq_beta (i := 2) (by decide)

-- With zero surviving competitors the conditional measure is exactly the atom, on every event.
example (r : ℝ) : conditionalFractionLaw r 0 = Measure.dirac 1 := by simp [conditionalFractionLaw]

-- No competitors gives fixation even at zero death rate (the zero exponent is intentional).
example : (fractionLaw 0 0).real {1} = 1 := by simp [fractionLaw_atom _ le_rfl]

-- For q = 3/4 the integer likelihood ties at counts 3 and 4.
example : density 3 (1/2) (1/2) = density 4 (1/2) (1/2) := by norm_num [density]

example : Tendsto (fun t ↦ MathlibExt.Probability.LinearBirthDeath.extinctionProb 2 1 t ^ 2)
    atTop (𝓝 (1/4 : ℝ)) := by
  convert tendsto_extinctionProb_pow (b := 2) (d := 1) (by norm_num) (by norm_num) 2 using 2
  norm_num

example {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) : d / b ∈ Ico 0 1 :=
  death_div_birth_mem_Ico hd hdb

-- Two competing lineages at birth rate 4 and death rate 1: extinction probability 1/4 but
-- exponential rate 3/4. Test both stages of the sampler, not only its closed-form law.
example : let μ := (binomial 2 ⟨3/4, by norm_num, by norm_num⟩).bind (conditionalFractionLaw (3/4))
    (∫ x, x ∂expMeasure (3/4)) = 4/3 ∧ conditionalFractionLaw (3/4) 2 = betaMeasure 1 2 ∧
    μ.real (Iic (1/2)) = 39/64 ∧ μ.real {1} = 1/16 ∧ (∫ x, x ∂μ) = 7/16 := by
  have h := eventual_passenger_fraction (b := 4) (d := 1) (z := 2)
    (by norm_num) (by norm_num) (by decide)
  obtain ⟨_, he, _, hβ, _, _, hc, ha, _, _, _, hm, _⟩ := h
  specialize hβ 2 (by decide)
  specialize hc (1/2) (by constructor <;> norm_num)
  norm_num at he hβ hc ha hm ⊢
  exact ⟨he, hβ, hc, ha, hm⟩
