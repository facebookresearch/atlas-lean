/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHoldNonExplosion

/-! Tests for non-explosion of countable-state jump–hold chains from a finite invariant measure. -/

open MeasureTheory Filter ProbabilityTheory
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHoldNonExplosion

namespace MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.JumpHoldNonExplosion

/-- Invariant-measure non-explosion on a one-state space with invariant measure `1`. -/
example (q : ℝ) (hq : 0 < q) :
    ∀ᵐ ω ∂JumpHold.inputMeasure (fun _ : Unit => PMF.pure ()),
      Tendsto (JumpHold.jumpTime (fun _ => q) () ω) atTop atTop :=
  ae_tendsto_jumpTime_of_invariant (μ := fun _ => 1) (fun _ => hq)
    (fun _ => by simp) (by simp) one_ne_zero

/-- The stationary-rate criterion on a one-state absorbing space (general form, no column bound). -/
example :
    ∀ᵐ ω ∂JumpHold.inputMeasure (fun _ : Unit => PMF.pure ()),
      Tendsto (JumpHold.jumpTime (holdRate (fun _ _ : Unit => (0 : ℝ))) () ω) atTop atTop :=
  ae_tendsto_jumpTime_of_stationary_general (q := fun _ _ : Unit => (0 : ℝ))
    (fun _ _ => le_rfl)
    (fun _ => Summable.of_finite)
    (π := fun _ => 1) (fun _ => zero_le_one) (by simp)
    (fun _ => by simp [totalRate])
    Summable.of_finite
    (fun _ _ => by simp [jumpProb, totalRate])
    one_ne_zero

/-- The stationary-rate criterion keeping the source's column bound (`_hbdd`). -/
example :
    ∀ᵐ ω ∂JumpHold.inputMeasure (fun _ : Unit => PMF.pure ()),
      Tendsto (JumpHold.jumpTime (holdRate (fun _ _ : Unit => (0 : ℝ))) () ω) atTop atTop :=
  ae_tendsto_jumpTime_of_stationary (q := fun _ _ : Unit => (0 : ℝ))
    (fun _ _ => le_rfl)
    (fun _ => Summable.of_finite)
    (fun _ => ⟨0, by simp [upperBounds]⟩)
    (π := fun _ => 1) (fun _ => zero_le_one) (by simp)
    (fun _ => by simp [totalRate])
    Summable.of_finite
    (fun _ _ => by simp [jumpProb, totalRate])
    one_ne_zero

#print axioms lintegral_discount_succ
#print axioms ae_tendsto_jumpTime_of_invariant
#print axioms ae_tendsto_jumpTime_of_stationary_general
#print axioms ae_tendsto_jumpTime_of_stationary

end MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.JumpHoldNonExplosion
