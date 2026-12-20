/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.TrackAndStopDeviation

/-! # Tests for the deviations of the empirical means under direct tracking -/

open Cslib.MachineLearning.Bandit Filter
open scoped Topology

/-- Two Bernoulli arms with success probabilities `1/3` and `2/3`; arm `1` is the best. -/
noncomputable def twoArmInstance : BernoulliIdentificationInstance 2 where
  prob := ![⟨1 / 3, by norm_num, by norm_num⟩, ⟨2 / 3, by norm_num, by norm_num⟩]
  interior a := by fin_cases a <;> norm_num
  best := 1
  uniqueBest a ha := by
    fin_cases a
    · change (⟨1 / 3, _⟩ : unitInterval) < ⟨2 / 3, _⟩
      exact Subtype.mk_lt_mk.2 (by norm_num)
    · exact absurd rfl ha

/-- Direct tracking of the constant target that puts all mass on arm `0`. -/
noncomputable abbrev twoArmLaw :=
  trajectoryLaw twoArmInstance.bandit
    (dTrackingPolicy (fun _ _ ↦ PMF.pure (0 : Fin 2)) (fun _ _ ↦ measurable_const))

-- The window bound on the two-arm instance, with `η = 1/2` and `ξ = 1/10`.
example (t : ℕ) :
    twoArmLaw.real {ω | ∃ s : ℕ, (1 / 2 : ℝ) * (t : ℝ) ≤ s ∧ s ≤ t ∧
        ∃ a : Fin 2, (1 / 10 : ℝ) ≤
          |empiricalArmMeans (Trajectory.prefix s ω) a - (twoArmInstance.prob a : ℝ)|} ≤
      2 * ((2 : ℕ) : ℝ) * ((t : ℝ) + 1) ^ 2 *
        Real.exp (-(2 * (1 / 10 : ℝ) ^ 2 *
          (Real.sqrt ((1 / 2 : ℝ) * t) - ((2 : ℕ) : ℝ) / 2 - 1))) :=
  dTracking_real_badEstimateWindow_le twoArmInstance _ _ (1 / 2) (by norm_num) t

-- On the two-arm instance the window probabilities are summable, hence tend to zero.
example : Tendsto (fun t : ℕ ↦ twoArmLaw.real {ω | ∃ s : ℕ, (1 / 2 : ℝ) * (t : ℝ) ≤ s ∧ s ≤ t ∧
    ∃ a : Fin 2, (1 / 10 : ℝ) ≤
      |empiricalArmMeans (Trajectory.prefix s ω) a - (twoArmInstance.prob a : ℝ)|})
    atTop (𝓝 0) :=
  (summable_dTracking_badEstimateWindow twoArmInstance _ _ (by norm_num)
    (by norm_num)).tendsto_atTop_zero

/--
info: 'Cslib.MachineLearning.Bandit.dTracking_real_badEstimateWindow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dTracking_real_badEstimateWindow_le

/--
info: 'Cslib.MachineLearning.Bandit.summable_dTracking_badEstimateWindow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_dTracking_badEstimateWindow
