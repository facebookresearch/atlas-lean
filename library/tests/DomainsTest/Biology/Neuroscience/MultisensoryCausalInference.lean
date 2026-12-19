/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.MultisensoryCausalInference
import Mathlib.Tactic.NormNum

/-!
# Tests for multisensory causal inference

Unequal measurements and sensory variances, a nonzero prior mean, and a strictly
interior cause prior exercise both source models, both coordinate estimates,
normalization, mixture means, and squared-error optimality.

Source: K. P. Körding, U. Beierholm, W. J. Ma, S. Quartz, J. B. Tenenbaum and
L. Shams, "Causal inference in multisensory perception", PLoS ONE 2(9) (2007),
e943, https://doi.org/10.1371/journal.pone.0000943.
-/

namespace DomainsTest.Biology.MultisensoryCausalInference

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.MultisensoryCausalInferenceWanted

example :
    let P₁ := sourcePosterior true 3 1 2 3 (5, -1)
    let P₂ := sourcePosterior false 3 1 2 3 (5, -1)
    IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
    Integrable (fun s => s.1) P₁ ∧ Integrable (fun s => s.2) P₁ ∧
    Integrable (fun s => s.1) P₂ ∧ Integrable (fun s => s.2) P₂ ∧
    (∫ s, s.1 ∂P₁) = 183 / 49 ∧ (∫ s, s.2 ∂P₁) = 183 / 49 ∧
    (∫ s, s.1 ∂P₂) = 24 / 5 ∧ (∫ s, s.2 ∂P₂) = 3 / 13 := by
  obtain ⟨_, _, _, _, _, _, _, _, hn₁, hn₂, _, hi₁V, hi₁A, hi₂V, hi₂A,
    hm₁V, hm₁A, hm₂V, hm₂A, _⟩ :=
    causal_inference_likelihoods_and_estimates 3 1 2 3 (2 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 5 (-1)
  norm_num at hm₁V hm₁A hm₂V hm₂A
  exact ⟨hn₁, hn₂, hi₁V, hi₁A, hi₂V, hi₂A, hm₁V, hm₁A, hm₂V, hm₂A⟩

example :
    likelihood true 3 1 2 3 (5, -1) =
      1 / (2 * Real.pi * 7) * Real.exp (-(356 : ℝ) / 98) ∧
    likelihood false 3 1 2 3 (5, -1) =
      gaussianPDFReal 3 10 5 * gaussianPDFReal 3 13 (-1) ∧
    0 < likelihood true 3 1 2 3 (5, -1) ∧
    0 < likelihood false 3 1 2 3 (5, -1) := by
  obtain ⟨_, _, _, h₁, h₂, hp₁, hp₂, _⟩ :=
    causal_inference_likelihoods_and_estimates 3 1 2 3 (2 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 5 (-1)
  have hs : Real.sqrt (49 : ℝ) = 7 := by
    simpa only [show (7 : ℝ) ^ 2 = 49 by norm_num] using
      Real.sqrt_sq (show (0 : ℝ) ≤ 7 by norm_num)
  norm_num [hs] at h₁ h₂
  refine ⟨?_, h₂, hp₁, hp₂⟩
  convert h₁ using 1
  norm_num

example :
    let P := jointPosterior 3 1 2 3 (2 / 5) (5, -1)
    let q := (P {z | z.1 = true}).toReal
    let mV := ∫ z, z.2.1 ∂P
    let mA := ∫ z, z.2.2 ∂P
    IsProbabilityMeasure P ∧ Integrable (fun z => z.2.1) P ∧
    Integrable (fun z => z.2.2) P ∧
    q = (2 / 5) * likelihood true 3 1 2 3 (5, -1) /
      ((2 / 5) * likelihood true 3 1 2 3 (5, -1) +
        (1 - 2 / 5) * likelihood false 3 1 2 3 (5, -1)) ∧
    mV = q * (183 / 49) + (1 - q) * (24 / 5) ∧
    mA = q * (183 / 49) + (1 - q) * (3 / 13) ∧
    Integrable (fun z => (z.2.1 - 2) ^ 2) P ∧
    Integrable (fun z => (z.2.2 + 2) ^ 2) P ∧
    (∫ z, (z.2.1 - mV) ^ 2 ∂P) ≤ ∫ z, (z.2.1 - 2) ^ 2 ∂P ∧
    (∫ z, (z.2.2 - mA) ^ 2 ∂P) ≤ ∫ z, (z.2.2 + 2) ^ 2 ∂P := by
  obtain ⟨_, _, _, _, _, _, _, hq, _, _, hn, _, _, _, _, _, _, _, _,
    hiV, hiA, hmV, hmA, hsq, hminV, hminA⟩ :=
    causal_inference_likelihoods_and_estimates 3 1 2 3 (2 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 5 (-1)
  norm_num at hmV hmA
  refine ⟨hn, hiV, hiA, hq, hmV, hmA, (hsq 2).1, ?_, hminV 2, ?_⟩
  · simpa only [sub_neg_eq_add] using (hsq (-2)).2
  · simpa only [sub_neg_eq_add] using hminA (-2)

example : IsProbabilityMeasure (jointPrior 3 3 (2 / 5)) ∧
    ((jointPrior 3 3 (2 / 5)) {z | z.1 = true}).toReal = 2 / 5 ∧
    observationLaw 1 2 (7, -4) = volume.withDensity
      (fun y => ENNReal.ofReal (observationDensity 1 2 (7, -4) y)) := by
  obtain ⟨hobs, hprob, hmass, _⟩ :=
    causal_inference_likelihoods_and_estimates 3 1 2 3 (2 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 5 (-1)
  exact ⟨hprob, hmass, hobs (7, -4)⟩

end DomainsTest.Biology.MultisensoryCausalInference
