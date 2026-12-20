/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.TrackAndStopTail
import Mathlib.Tactic

/-! # Two-arm tests of the Bernoulli Chernoff time and its summable tail -/

open MeasureTheory ProbabilityTheory Filter
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.Bandit.TrackAndStop
open Cslib.MachineLearning.Bandit.BernoulliIdentificationInstance
open scoped ENNReal Topology

namespace CSLibExtTest.TrackAndStopTailTests

private noncomputable def twoVariants : BernoulliIdentificationInstance 2 where
  prob := ![⟨1 / 3, by norm_num, by norm_num⟩, ⟨2 / 3, by norm_num, by norm_num⟩]
  interior a := by fin_cases a <;> norm_num
  best := 1
  uniqueBest a ha := by
    fin_cases a
    · change (⟨1 / 3, _⟩ : unitInterval) < ⟨2 / 3, _⟩
      exact Subtype.mk_lt_mk.2 (by norm_num)
    · exact absurd rfl ha

-- At 5% risk the set of trajectories on which no recommendation is ever made is measurable.
example : MeasurableSet {ω : Trajectory 2 | chernoffTime 2 (1 / 20) ω = ⊤} :=
  (measurable_chernoffTime (k := 2) (1 / 20)) (measurableSet_singleton ⊤)

-- Half the optimal rate is strictly subcritical. Specialize the uniform bound to 5% risk
-- and retain the summable envelope as the horizon varies.
example : ∃ b : ℕ → ℝ, Summable b ∧ ∀ᶠ t : ℕ in atTop,
    bernoulliThreshold 2 t (1 / 20) < (t : ℝ) * (twoVariants.characteristicTime.toReal⁻¹ / 2) →
    (trajectoryLaw twoVariants.bandit (optimalTrackingPolicy 2)).real
      {ω | (t : WithTop ℕ) < chernoffTime 2 (1 / 20) ω} ≤ b t := by
  have hpos : 0 < twoVariants.characteristicTime.toReal :=
    ENNReal.toReal_pos twoVariants.characteristicTime_pos.ne' twoVariants.characteristicTime_ne_top
  obtain ⟨b, -, hs, h⟩ := optimalTracking_summable_stopTail twoVariants
    (r := twoVariants.characteristicTime.toReal⁻¹ / 2) (half_lt_self (inv_pos.mpr hpos))
  refine ⟨b, hs, ?_⟩
  filter_upwards [h] with t ht
  exact ht (1 / 20) (by constructor <;> norm_num)

end CSLibExtTest.TrackAndStopTailTests
