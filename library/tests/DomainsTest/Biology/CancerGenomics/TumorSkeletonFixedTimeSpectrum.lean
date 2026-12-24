/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.TumorSkeletonFixedTimeSpectrum

/-! # Tests for the expected skeleton spectrum at a fixed time -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum
open WantedExt.Biology.CancerGenomics.TumorSiteFrequencySpectrumWanted

namespace DomainsTest.Biology.CancerGenomics.TumorSkeletonFixedTimeSpectrum

-- Division at rate two, death at rate one: the survival probability is one half.
private noncomputable def rates : BirthDeathParams := ⟨2, 1, by norm_num, by norm_num⟩

-- One mutation per daughter: at log 2 the expected number of skeleton singletons is three.
example : ∫⁻ ω, rates.skeletonSiteFrequencySpectrum ω (rates.skeletonFixedTime 2) 1
    ∂(noiseLaw (Measure.dirac 1))[|rates.survivalEvent] = 3 := by
  rw [lintegral_skeletonSiteFrequencySpectrum_skeletonFixedTime rates (Measure.dirac 1) 2
    (by norm_num) (by decide) (by decide), skeletonSpectrumIntegral_eq 2 (by decide : 1 ≤ 1)]
  norm_num [BirthDeathParams.survivalProb, BirthDeathParams.extinctionProb, rates]

-- Three mutations per daughter: at the same horizon the expected number of doubletons is two.
example : ∫⁻ ω, rates.skeletonSiteFrequencySpectrum ω (rates.skeletonFixedTime 2) 2
    ∂(noiseLaw (Measure.dirac 3))[|rates.survivalEvent] = 2 := by
  rw [lintegral_skeletonSiteFrequencySpectrum_skeletonFixedTime rates (Measure.dirac 3) 6
    (by norm_num) (by decide) (by decide), skeletonSpectrumIntegral_eq 2 (by decide : 1 ≤ 2)]
  norm_num [BirthDeathParams.survivalProb, BirthDeathParams.extinctionProb, rates]

-- The initial founder contributes no new mutations, even when every daughter receives three.
example : ∫⁻ ω, rates.skeletonSiteFrequencySpectrum ω (rates.skeletonFixedTime 1) 1
    ∂(noiseLaw (Measure.dirac 3))[|rates.survivalEvent] = 0 := by
  rw [lintegral_skeletonSiteFrequencySpectrum_skeletonFixedTime rates (Measure.dirac 3) 6
    (by norm_num) (by decide) (by decide)]
  simp [skeletonSpectrumIntegral]

end DomainsTest.Biology.CancerGenomics.TumorSkeletonFixedTimeSpectrum
