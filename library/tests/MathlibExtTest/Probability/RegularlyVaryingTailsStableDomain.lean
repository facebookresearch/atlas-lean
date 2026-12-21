/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RegularlyVaryingTailsStableDomain

/-!
# Tests for the stable-domain normalizations

A point mass at the origin exercises the positive fallback when the tail quantile is zero.
The centering also vanishes at order zero, irrespective of the law.
-/

open MeasureTheory MathlibExt.Probability.RegularVariation
open WantedExt.Probability.RegularlyVaryingTailsStableDomain

-- At order zero even the zero measure has a convolution power with characteristic function one.
example (t : ℝ) : charFun (Measure.convPow (0 : Measure ℝ) 0) t = 1 := by
  rw [Measure.charFun_convPow, pow_zero]

example (n : ℕ) : stableDomainNormalizer (Measure.dirac 0) n = 1 := by
  have h : combinedTail (Measure.dirac 0) 0 = 0 := by
    simp [combinedTail, rightTail, leftTail]
  let S := {x : ℝ | 0 ≤ x ∧ combinedTail (Measure.dirac 0) x ≤ 1 / (n : ℝ)}
  have h0 : 0 ∈ S := ⟨le_rfl, h.trans_le (by positivity)⟩
  have hinf : sInf S = 0 := le_antisymm (csInf_le ⟨0, fun _ hx => hx.1⟩ h0)
    (le_csInf ⟨0, h0⟩ fun _ hx => hx.1)
  change (if 0 < sInf S then sInf S else 1) = 1
  simp [hinf]

example (μ : Measure ℝ) : stableDomainCentering μ 0 = 0 := by
  simp [stableDomainCentering]

-- Tail balance includes the one-sided endpoint; neither tail weight must be strictly between
-- zero and one to obtain the indexed domain-of-attraction conclusion.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) (hα' : α < 2)
    (hRV : IsRegularlyVarying (combinedTail μ) (-α)) (hTB : HasTailBalance μ 1) :
    MathlibExt.Probability.StableDistribution.InDomainOfAttractionIndex μ α := by
  obtain ⟨_, _, _, _, _, h⟩ := stableDomainOfAttraction_of_regularlyVaryingTails μ α hα hα' hRV
    ⟨1, hTB⟩
  exact h
