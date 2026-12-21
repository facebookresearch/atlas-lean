/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.TrackAndStopPlugin

open Cslib.MachineLearning.Bandit ProbabilityTheory MeasureTheory

namespace CSLibExtTest.MachineLearning.Bandit.TrackAndStopPluginTests

-- Even if the supplied allocation always favors arm one, tied/unobserved and boundary
-- empirical vectors must not be passed to the optimizer on the open parameter space.
example (W : BernoulliIdentificationInstance 2 → PMF (Fin 2)) :
    BernoulliIdentificationInstance.completeAllocation W (fun _ ↦ (0 : ℝ)) = PMF.pure 0 := by
  apply Function.extend_apply'
  rintro ⟨μ,hμ⟩
  have h := congrFun hμ 0
  exact (μ.interior 0).1.ne' h

example (W : BernoulliIdentificationInstance 2 → PMF (Fin 2)) :
    BernoulliIdentificationInstance.completeAllocation W (fun _ ↦ (1/2 : ℝ)) = PMF.pure 0 := by
  apply Function.extend_apply'
  rintro ⟨μ,hμ⟩
  have hi : ∃ i : Fin 2, i ≠ μ.best := exists_ne _
  obtain ⟨i,hi⟩ := hi
  have hlt : (μ.prob i : ℝ) < (μ.prob μ.best : ℝ) := μ.uniqueBest i hi
  simp only [lt_self_iff_false, show (μ.prob i : ℝ) = 1/2 from congrFun hμ i,
    show (μ.prob μ.best : ℝ) = 1/2 from congrFun hμ μ.best] at hlt

-- On every separated two-arm Bernoulli instance, both arms eventually have a strictly
-- positive sample fraction, not just unbounded sample counts.
example (μ : BernoulliIdentificationInstance 2) (a : Fin 2) :
    ∀ᵐ ω ∂trajectoryLaw μ.bandit (BernoulliIdentificationInstance.optimalTrackingPolicy 2),
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in Filter.atTop,
        c ≤ (pullCount a (Trajectory.prefix t ω) : ℝ) / t := by
  have hp := ENNReal.toReal_pos (μ.optimalAllocation_pos a).ne' (μ.optimalAllocation.apply_ne_top a)
  filter_upwards [μ.ae_proportions_tendsto_optimalAllocation] with ω hω
  exact ⟨_, half_pos hp, (hω a).eventually_const_le (half_lt_self hp)⟩

private noncomputable def interiorPair : BernoulliIdentificationInstance 2 where
  prob := ![⟨3 / 4, by constructor <;> norm_num⟩, ⟨1 / 4, by constructor <;> norm_num⟩]
  interior i := by fin_cases i <;> norm_num
  best := 0
  uniqueBest i hi := by fin_cases i <;> norm_num at *

-- This completion is not a constant function: regular estimates target arm one, but an
-- invalid estimate (as tested above) targets arm zero.
private noncomputable def targetOne (_ : BernoulliIdentificationInstance 2) := PMF.pure (1 : Fin 2)
private lemma targetContinuous (μ : BernoulliIdentificationInstance 2) (a : Fin 2) :
    Filter.Tendsto (fun v ↦ (targetOne v a).toReal)
      (Filter.comap (fun v i ↦ (v.prob i : ℝ)) (nhds (fun i ↦ (μ.prob i : ℝ))))
      (nhds (targetOne μ a).toReal) := by
  unfold targetOne; exact tendsto_const_nhds

example : BernoulliIdentificationInstance.completeAllocation targetOne interiorPair.bandit.mean =
    PMF.pure (1 : Fin 2) := BernoulliIdentificationInstance.completeAllocation_mean _ _

example : Measurable fun x ↦
    (BernoulliIdentificationInstance.completeAllocation targetOne x 1).toReal :=
  BernoulliIdentificationInstance.measurable_completeAllocation targetOne targetContinuous 1

example : ContinuousAt (fun x ↦ (BernoulliIdentificationInstance.completeAllocation
    BernoulliIdentificationInstance.optimalAllocation x (1 : Fin 2)).toReal)
    (fun i ↦ (interiorPair.prob i : ℝ)) :=
  interiorPair.continuousAt_completeAllocation_optimalAllocation 1

example : Filter.Tendsto
    (fun v : BernoulliIdentificationInstance 2 ↦ (v.optimalAllocation 1).toReal)
    (Filter.comap (fun v i ↦ (v.prob i : ℝ)) (nhds (fun i ↦ (interiorPair.prob i : ℝ))))
    (nhds (interiorPair.optimalAllocation 1).toReal) :=
  interiorPair.tendsto_toReal_optimalAllocation 1

example : ∀ᵐ ω ∂trajectoryLaw interiorPair.bandit
    (BernoulliIdentificationInstance.pluginTrackingPolicy targetOne targetContinuous),
    Filter.Tendsto (fun t ↦ (pullCount 1 (Trajectory.prefix t ω) : ℝ) / t) Filter.atTop
      (nhds 1) := by
  filter_upwards [BernoulliIdentificationInstance.ae_pluginTrackingPolicy_proportions
    targetOne targetContinuous interiorPair] with ω hw
  simpa [targetOne] using hw 1

example : ∀ᵐ ω ∂trajectoryLaw interiorPair.bandit
    (BernoulliIdentificationInstance.optimalTrackingPolicy 2),
    Filter.Tendsto (fun t ↦ (pullCount 0 (Trajectory.prefix t ω) : ℝ) / t) Filter.atTop
      (nhds (interiorPair.optimalAllocation 0).toReal) := by
  filter_upwards [interiorPair.ae_proportions_tendsto_optimalAllocation] with ω hw; exact hw 0

end CSLibExtTest.MachineLearning.Bandit.TrackAndStopPluginTests
