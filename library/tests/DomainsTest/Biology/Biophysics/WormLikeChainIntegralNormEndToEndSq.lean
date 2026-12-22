/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.WormLikeChainIntegralNormEndToEndSq
import Mathlib.Tactic.Ring

/-!
# Tests for mean-square end-to-end distance

## Main results

* `DomainsTest.Biology.Biophysics.WormLikeChainIntegralNormEndToEndSq.unit_lengths` specializes
  the formula to positive persistence and contour lengths equal to one, for a jointly
  measurable unit tangent field on a probability space with the prescribed correlation.
* `DomainsTest.Biology.Biophysics.WormLikeChainIntegralNormEndToEndSq.unit_lengths_pos`
  derives strict positivity of its mean-square end-to-end distance under the same hypotheses.

Sources: O. Kratky and G. Porod, "Röntgenuntersuchung gelöster Fadenmoleküle", Recl. Trav.
Chim. Pays-Bas 68 (1949) 1106–1122; the derivation as stated in A. Tokmakoff, *Concepts in
Biophysical Chemistry* (open textbook, University of Chicago), Section 9.2.
-/

@[expose] public section

namespace DomainsTest.Biology.Biophysics.WormLikeChainIntegralNormEndToEndSq

open MeasureTheory
open scoped RealInnerProductSpace
open WantedExt.Biology.Biophysics.WormLikeChainWanted
open Domains.Biology.Biophysics.WormLikeChainIntegralNormEndToEndSq

/-- `DomainsTest.Biology.Biophysics.WormLikeChainIntegralNormEndToEndSq.unit_lengths` evaluates
mean-square end-to-end distance at persistence and contour lengths equal to one for a jointly
measurable unit tangent field on a probability space with exponential correlation. -/
public theorem unit_lengths {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (u : Ω → ℝ → EuclideanSpace ℝ (Fin 3))
    (hmeas : Measurable (Function.uncurry u)) (hunit : ∀ ω s, ‖u ω s‖ = 1)
    (hcorr : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      ∫ ω, ⟪u ω s, u ω s'⟫ ∂P = Real.exp (-|s - s'| / 1)) :
    ∫ ω, ‖∫ s in (0 : ℝ)..1, u ω s‖ ^ 2 ∂P = 2 * Real.exp (-1) := by
  calc
    _ = meanSquareEndToEnd 1 1 :=
      integral_norm_endToEnd_sq P 1 1 zero_lt_one zero_le_one u hmeas hunit hcorr
    _ = 2 * Real.exp (-1) := by
      simp only [meanSquareEndToEnd, mul_one, one_pow, div_one]
      ring

/-- `DomainsTest.Biology.Biophysics.WormLikeChainIntegralNormEndToEndSq.unit_lengths_pos`
proves strict positivity at persistence and contour lengths equal to one for a jointly
measurable unit tangent field on a probability space with exponential correlation. -/
public theorem unit_lengths_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (u : Ω → ℝ → EuclideanSpace ℝ (Fin 3))
    (hmeas : Measurable (Function.uncurry u)) (hunit : ∀ ω s, ‖u ω s‖ = 1)
    (hcorr : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      ∫ ω, ⟪u ω s, u ω s'⟫ ∂P = Real.exp (-|s - s'| / 1)) :
    0 < ∫ ω, ‖∫ s in (0 : ℝ)..1, u ω s‖ ^ 2 ∂P := by
  rw [unit_lengths P u hmeas hunit hcorr]
  exact mul_pos zero_lt_two (Real.exp_pos _)

end DomainsTest.Biology.Biophysics.WormLikeChainIntegralNormEndToEndSq
