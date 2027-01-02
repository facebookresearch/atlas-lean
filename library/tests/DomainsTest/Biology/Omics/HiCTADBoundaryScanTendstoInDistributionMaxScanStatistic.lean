/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.HiCTADBoundaryScanTendstoInDistributionMaxScanStatistic

/-! # Twice the maximal TAD boundary scan with one-quarter trimming -/

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.Omics.HiCTADBoundaryScan
open WantedExt.Biology.HiCTADBoundaryScanWanted

namespace DomainsTest.Biology.Omics.HiCTADBoundaryScanTendstoInDistributionMaxScanStatistic

private noncomputable def quarterTrim (n : ℕ) : ℕ := ⌊(1 / 4 : ℝ) * n⌋₊

private lemma tendsto_quarterTrim :
    Tendsto (fun n => (quarterTrim n : ℝ) / n) atTop (𝓝 (1 / 4)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (by norm_num : (0 : ℝ) ≤ 1 / 4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  change Tendsto (fun n : ℕ => (quarterTrim n : ℝ) / n) atTop (𝓝 (1 / 4)) at h
  exact h

example
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : ℕ × ℕ → Ω → ℝ) (hX : ∀ p, Measurable (X p))
    (hind : iIndepFun X P) (hident : ∀ p, IdentDistrib (X p) (X (1, 1)) P P)
    (hL2 : MemLp (X (1, 1)) 2 P) (hvar : 0 < variance (X (1, 1)) P)
    (W : Set (ℝ × ℝ) → Ω' → ℝ)
    (hW : IsGaussianProcess
      (fun D : {D : Set (ℝ × ℝ) // MeasurableSet D ∧ D ⊆ limitTriangle} => W D.1) Q)
    (hmean : ∀ D, MeasurableSet D → D ⊆ limitTriangle → ∫ ω, W D ω ∂Q = 0)
    (hcov : ∀ D D', MeasurableSet D → D ⊆ limitTriangle → MeasurableSet D' →
      D' ⊆ limitTriangle → covariance (W D) (W D') Q = volume.real (D ∩ D'))
    (hc₁ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s) ω) (Set.Icc 0 1))
    (hc₂ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s ∪ limitCrossRect s) ω)
      (Set.Icc 0 1)) :
    TendstoInDistribution
      (fun n ω => 2 * maxScanStatistic (fun p => X p ω) n (quarterTrim n)
        (variance (X (1, 1)) P)) atTop
      (fun ω => 2 * sSup ((fun s => limitScan (fun D => W D ω) s) '' Set.Ioo (1 / 4) (3 / 4)))
      (fun _ => P) Q := by
  have h := tendstoInDistribution_maxScanStatistic P
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) X hX hind hident hL2 hvar
    quarterTrim tendsto_quarterTrim Q W hW hmean hcov hc₁ hc₂
  have hright : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  simpa only [Function.comp_def, Pi.mul_apply, hright] using
    h.continuous_comp (continuous_const.mul continuous_id : Continuous (fun x : ℝ => 2 * x))

end DomainsTest.Biology.Omics.HiCTADBoundaryScanTendstoInDistributionMaxScanStatistic
