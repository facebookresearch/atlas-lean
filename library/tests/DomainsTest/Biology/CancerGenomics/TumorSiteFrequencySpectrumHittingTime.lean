/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrumHittingTime

/-!
# Tests for the expected fixed-size site frequency spectrum

Whatever the death rate, the expected number of mutations carried by exactly one cell is `w` when
the tumour first has two cells, no mutation is then carried by both, and the expected number of
mutations carried by exactly two cells is `w / 2` when the tumour first has three cells. Without cell
death, and with one new mutation in each daughter cell, the expected number of mutations carried by
exactly `j` of `N` cells is `2 N / (j (j + 1))` for `1 ≤ j ≤ N - 1`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum
open WantedExt.Biology.CancerGenomics.TumorSiteFrequencySpectrumWanted

namespace DomainsTest.Biology.CancerGenomics.TumorSiteFrequencySpectrumHittingTime

section General

variable (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ] (w : ℝ)
  (hμ : ∫⁻ n, (n : ℝ≥0∞) ∂μ = ENNReal.ofReal (w / 2))
include hμ

example : ∫⁻ ω, P.siteFrequencySpectrum ω (P.hittingTime ω 2) 1 ∂(noiseLaw μ)[|P.reachesSize 2] =
    ENNReal.ofReal w := by
  have h : absorptionProb 2 P.extinctionProb 1 1 1 1 = 1 := by
    simpa using (absorptionProb_spec 2 P.extinctionProb_mem_Ico.1 1 1).diagonal 1 le_rfl le_rfl
  have hq : 1 - P.extinctionProb ≠ 0 := P.survivalProb_mem_Ioc.1.ne'
  rw [lintegral_siteFrequencySpectrum_hittingTime P μ w hμ le_rfl le_rfl one_le_two,
    BirthDeathParams.survivalProb]
  simp [fixedSizeSpectrum, h, hq]

example : ∫⁻ ω, P.siteFrequencySpectrum ω (P.hittingTime ω 2) 2 ∂(noiseLaw μ)[|P.reachesSize 2] =
    0 := by
  have h : absorptionProb 2 P.extinctionProb 2 0 1 1 = 0 := by
    simpa using (absorptionProb_spec 2 P.extinctionProb_mem_Ico.1 2 0).diagonal 1 le_rfl le_rfl
  rw [lintegral_siteFrequencySpectrum_hittingTime P μ w hμ le_rfl one_le_two le_rfl]
  simp [fixedSizeSpectrum, h]

example : ∫⁻ ω, P.siteFrequencySpectrum ω (P.hittingTime ω 3) 2 ∂(noiseLaw μ)[|P.reachesSize 3] =
    ENNReal.ofReal (w / 2) := by
  have hp0 : 0 ≤ P.extinctionProb := P.extinctionProb_mem_Ico.1
  have hq : 1 - P.extinctionProb ≠ 0 := P.survivalProb_mem_Ioc.1.ne'
  have hs := absorptionProb_spec 3 hp0 2 1
  have h12 : absorptionProb 3 P.extinctionProb 2 1 1 2 = 0 := by
    simpa using hs.diagonal 1 le_rfl (by norm_num)
  have h11 : 2 * (1 + P.extinctionProb) * absorptionProb 3 P.extinctionProb 2 1 1 1 = 1 := by
    have h := hs.interior 1 1 le_rfl le_rfl (by norm_num)
    have h21 : absorptionProb 3 P.extinctionProb 2 1 2 1 = 1 := by
      simpa using hs.diagonal 2 (by norm_num) le_rfl
    have h01 : absorptionProb 3 P.extinctionProb 2 1 0 1 = 0 := by
      simpa using hs.left 1 (by norm_num)
    have h10 : absorptionProb 3 P.extinctionProb 2 1 1 0 = 0 := by
      simpa using hs.bottom 1 (by norm_num)
    simp only [Nat.cast_one, Nat.reduceAdd, Nat.sub_self, h21, h12, h01, h10] at h
    linarith
  rw [lintegral_siteFrequencySpectrum_hittingTime P μ w hμ (by norm_num) one_le_two (by norm_num),
    BirthDeathParams.survivalProb]
  congr 1
  rw [fixedSizeSpectrum, show Finset.Icc 1 (3 - 1) = {1, 2} by decide,
    Finset.sum_pair (by norm_num), show 3 - 2 = 1 by rfl, h12, div_mul_eq_mul_div,
    div_eq_div_iff hq two_ne_zero]
  linear_combination w * (1 - P.extinctionProb) * h11

end General

/-- Pure birth: division rate `1`, death rate `0`. -/
def pureBirth : BirthDeathParams := ⟨1, 0, le_rfl, one_pos⟩

example {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N - 1) :
    ∫⁻ ω, pureBirth.siteFrequencySpectrum ω (pureBirth.hittingTime ω N) j
        ∂(noiseLaw (Measure.dirac 1))[|pureBirth.reachesSize N] =
      ENNReal.ofReal (2 * N / (j * (j + 1))) := by
  have hp : pureBirth.extinctionProb = 0 := by simp [BirthDeathParams.extinctionProb, pureBirth]
  rw [lintegral_siteFrequencySpectrum_hittingTime pureBirth _ 2 (by simp) (by omega) hj (by omega),
    BirthDeathParams.survivalProb, hp, fixedSizeSpectrum_zero hj hjN]
  congr 1
  ring

end DomainsTest.Biology.CancerGenomics.TumorSiteFrequencySpectrumHittingTime
