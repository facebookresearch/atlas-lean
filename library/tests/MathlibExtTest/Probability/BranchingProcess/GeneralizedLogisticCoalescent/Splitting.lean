/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Splitting

open MeasureTheory ProbabilityTheory ProbabilityTheory.SizeDependentBranching
open scoped ENNReal

example (q : ℝ) (hq : 0 < q) :
    ∫⁻ e, (if 0 < e / q then (1 : ℝ≥0∞) else 0) ∂expMeasure 1 = 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  simpa using lintegral_held hq le_rfl (f := fun _ ↦ 1) measurable_const

open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped NNReal

example (L : ℕ → ℕ → ℝ≥0) (ω : Steps) (t : ℝ≥0) :
    Splitting.atTime L {[]} ω t = population L ω t := by
  simp [Splitting.atTime, population]

-- With no previous observations this gives the two-time transition identity.
example (L : ℕ → ℕ → ℝ≥0) (A : Finset (List ℕ))
    (hne : ∀ B, ∀ᵐ ω ∂stepLaw L, Filter.Tendsto (JumpHold.jumpTime (holdRate L) B ω)
      Filter.atTop Filter.atTop) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (f : Finset (List ℕ) → ℝ≥0∞) :
    ∫⁻ ω, f (Splitting.atTime L A ω (s + t)) ∂stepLaw L =
      ∫⁻ ω, Splitting.value L (Splitting.atTime L A ω s) t f ∂stepLaw L :=
  Splitting.markov L A hne (r := 0) (fun _ ↦ 0) hs (fun _ ↦ hs) ht (fun _ _ ↦ f)
