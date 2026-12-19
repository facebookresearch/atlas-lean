/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.SequentialMutantsAeTendstoApproxCount

/-!
# Tests for the approximate population limits
-/

open MeasureTheory Filter Topology Real
open Domains.Biology.CancerGenomics.SequentialMutants
open WantedExt.Biology.CancerGenomics.SequentialMutantsWanted

example (p : Rates) (h : p.β 1 < p.α 1) :
    ∀ᵐ ω ∂approxMeasure p, 0 < ω.1 ∧
      Tendsto (fun t : ℝ => approxCount p 1 ω t / exp (netRate p 1 * t)) atTop (𝓝 ω.1) := by
  have hc : maxCount p 1 = 1 := by simp [maxCount, runMax_one, Finset.filter_singleton]
  simpa [hc, runMax_one, approxAmplitude] using
    ae_tendsto_approxCount p h 1 le_rfl (by intros; omega)

example (p : Rates) (h : p.β 1 < p.α 1) (hν : 0 < p.ν 1)
    (he : netRate p 2 = netRate p 1) :
    ∀ᵐ ω ∂approxMeasure p, 0 < approxAmplitude p 2 ω ∧
      Tendsto (fun t : ℝ => approxCount p 2 ω t / (t * exp (netRate p 1 * t)))
        atTop (𝓝 (approxAmplitude p 2 ω)) := by
  have hc : maxCount p 1 = 1 := by simp [maxCount, runMax_one, Finset.filter_singleton]
  have he' : netRate p (1 + 1) = runMax p 1 := he.trans (runMax_one p).symm
  have hm : ∀ i, 1 ≤ i → i < 2 → 0 < p.ν i := by
    intro i hi hi'
    rwa [show i = 1 by omega]
  have hc2 : maxCount p 2 = 2 := by rw [maxCount_succ_of_eq p he', hc]
  have hr : runMax p 2 = netRate p 1 := by rw [runMax_succ, he', max_self, runMax_one]
  simpa [hc2, hr] using
    ae_tendsto_approxCount p h (1 + 1) (by decide) hm

example (p : Rates) (h : p.β 1 < p.α 1) (hν : 0 < p.ν 1)
    (hg : netRate p 1 < netRate p 2) :
    ∀ᵐ ω ∂approxMeasure p, 0 < approxAmplitude p 2 ω ∧
      Tendsto (fun t : ℝ => approxCount p 2 ω t / exp (netRate p 2 * t))
        atTop (𝓝 (approxAmplitude p 2 ω)) := by
  have hg' : runMax p 1 < netRate p (1 + 1) := by rwa [runMax_one]
  have hc : maxCount p 2 = 1 := maxCount_succ_of_gt p hg'
  have hr : runMax p 2 = netRate p 2 := max_eq_right hg'.le
  have hm : ∀ i, 1 ≤ i → i < 2 → 0 < p.ν i := by
    intro i hi hi'
    rwa [show i = 1 by omega]
  simpa [hc, hr] using ae_tendsto_approxCount p h 2 (by decide) hm

example (p : Rates) (h : p.β 1 < p.α 1) (hν : 0 < p.ν 1)
    (hl : netRate p 2 < netRate p 1) :
    ∀ᵐ ω ∂approxMeasure p, 0 < approxAmplitude p 2 ω ∧
      Tendsto (fun t : ℝ => approxCount p 2 ω t / exp (netRate p 1 * t))
        atTop (𝓝 (approxAmplitude p 2 ω)) := by
  have hl' : netRate p (1 + 1) < runMax p 1 := by rwa [runMax_one]
  have hc : maxCount p 2 = 1 := by
    rw [maxCount_succ_of_lt p hl']
    simp [maxCount, runMax_one, Finset.filter_singleton]
  have hr : runMax p 2 = netRate p 1 := (max_eq_left hl'.le).trans (runMax_one p)
  have hm : ∀ i, 1 ≤ i → i < 2 → 0 < p.ν i := by
    intro i hi hi'
    rwa [show i = 1 by omega]
  simpa [hc, hr] using ae_tendsto_approxCount p h 2 (by decide) hm
