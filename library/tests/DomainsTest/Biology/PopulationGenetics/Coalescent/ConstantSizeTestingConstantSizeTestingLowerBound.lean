/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.ConstantSizeTestingConstantSizeTestingLowerBound
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Constant population testing bounds on positive samples

These tests use three sampled gene copies, two independent trees, population sizes ten and
fifteen, and a common fair two-point randomization law. They check a threshold classifier,
both distance bounds, and the necessary number of events for mean error at most one quarter.

Kim, Mossel, Rácz and Ross, *Can one hear the shape of a population history?*,
Theoretical Population Biology 100 (2015), 26–38, Section 3.2, Theorem 3.2
(arXiv:1402.2424v2; doi:10.1016/j.tpb.2014.12.002).
-/

open MeasureTheory
open Domains.Biology.PopulationGenetics.Coalescent.ConstantSizeTesting
open MathlibExt.Probability.TotalVariationDistance
open Domains.Biology.PopulationGenetics.Coalescent.ConstantSizeTestingConstantSizeTestingLowerBound

namespace DomainsTest.Biology.PopulationGenetics.Coalescent
namespace ConstantSizeTestingConstantSizeTestingLowerBound

private noncomputable def randomization : Measure ℝ :=
  ProbabilityTheory.bernoulliMeasure 0 1 ⟨1 / 2, by constructor <;> norm_num⟩

private instance : IsProbabilityMeasure randomization := by
  unfold randomization
  infer_instance

private lemma classifier_threshold :
    let μ := (sampleLaw 3 2 10).prod randomization
    let ν := (sampleLaw 3 2 15).prod randomization
    let A : Set (WaitingTimes 3 2 × ℝ) := {z | 10 + z.2 ≤ z.1 0 ⟨2, by decide⟩}
    (1 - totalVariationDist μ ν) / 2 ≤ (μ.real A + ν.real Aᶜ) / 2 := by
  have h := constantSize_testing_lowerBound randomization 3 2 (by norm_num) (by norm_num)
    10 (1 / 2) (by norm_num) (by norm_num)
  norm_num only at h
  apply h.1
  exact measurableSet_le (measurable_const.add measurable_snd)
    ((measurable_pi_apply (⟨2, by decide⟩ : (Finset.Icc 2 3 : Finset ℕ))).comp
      ((measurable_pi_apply (0 : Fin 2)).comp measurable_fst))

private lemma distance_bound :
    totalVariationDist ((sampleLaw 3 2 10).prod randomization)
        ((sampleLaw 3 2 15).prod randomization) ^ 2 ≤
      4 * (1 - (2 * Real.sqrt (3 / 2) / (5 / 2)) ^ 2) := by
  have h := constantSize_testing_lowerBound randomization 3 2 (by norm_num) (by norm_num)
    10 (1 / 2) (by norm_num) (by norm_num)
  norm_num only at h
  simpa using h.2.1

private lemma affinity_estimate :
    4 * (1 - (2 * Real.sqrt (3 / 2) / (5 / 2)) ^ 2) ≤ (1 / 4 : ℝ) := by
  have h := constantSize_testing_lowerBound randomization 3 2 (by norm_num) (by norm_num)
    10 (1 / 2) (by norm_num) (by norm_num)
  norm_num only at h
  simpa using h.2.2

private lemma events_needed (n L : ℕ) (hn : 2 ≤ n) (hL : 0 < L)
    (η : ℝ) (hη : 0 < η) (A : Set (WaitingTimes n L × ℝ)) (hA : MeasurableSet A)
    (herror : (((sampleLaw n L 10).prod randomization).real A +
      ((sampleLaw n L ((1 + η) * 10)).prod randomization).real Aᶜ) / 2 ≤ 1 / 4) :
    1 ≤ (L : ℝ) * (n - 1 : ℕ) * η ^ 2 := by
  have h := constantSize_testing_lowerBound randomization n L hn hL 10 η (by norm_num) hη
  have htest := h.1 A hA
  have hnonneg := totalVariationDist_nonneg
    (μ := (sampleLaw n L 10).prod randomization)
    (ν := (sampleLaw n L ((1 + η) * 10)).prod randomization)
  have hbound := h.2.1.trans h.2.2
  nlinarith

end ConstantSizeTestingConstantSizeTestingLowerBound
end DomainsTest.Biology.PopulationGenetics.Coalescent
