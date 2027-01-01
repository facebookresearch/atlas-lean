/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.QuasiStationaryDemographicNoise
import Mathlib.Tactic.NormNum

@[expose] public section

open Filter MeasureTheory PopulationDiffusion Topology
open scoped BoundedContinuousFunction NNReal

-- At the interior common zero, the demographic term acts on the log for ε > 0, but the
-- environmental-only generator annihilates every observable there.
example (f : ℝ → ℝ) : generator (fun x => x - x ^ 4) (fun x => x * (1 - x)) id 0 f 1 = 0 :=
  generator_zero_of_common_zero _ _ (by norm_num) (by norm_num)

example (ε : ℝ) : generator (fun x => x - x ^ 4) (fun x => x * (1 - x)) id ε Real.log 1 =
    -(ε ^ 2) / 2 := by
  rw [generator_log _ _ _ _ zero_lt_one]
  simp [neg_div]

-- Both right derivatives at extinction are one. The positive stochastic growth rate
-- at zero coexists with the interior common zero above.
example : Tendsto (generator (fun x => x - x ^ 4) (fun x => x * (1 - x)) id 0 Real.log)
    (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
  have hb := (hasDerivAt_id (0 : ℝ)).sub (hasDerivAt_pow 4 (0 : ℝ))
  have hσ := (hasDerivAt_id (0 : ℝ)).mul
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ)))
  norm_num [Pi.sub_def, id_def] at hb
  norm_num [Pi.mul_def, Pi.sub_def, id_def] at hσ
  have h := tendsto_environmental_logDrift (b := fun x => x - x ^ 4)
    (σ := fun x => x * (1 - x)) id (β := 1) (s := 1) (by norm_num) (by norm_num)
    hb.hasDerivWithinAt hσ.hasDerivWithinAt
  norm_num at h ⊢
  exact h

-- An interior law with a Lebesgue density cannot be the stationary atom of the example.
example (ν : Measure ℝ) (hν : ν ≪ volume) : ν ≠ Measure.dirac 1 := by
  rintro rfl
  exact interiorAbsorptionCounterexample.2.2.2.2.2.2 hν

-- Test measures need not be supported exactly at zero for the boundary to be the weak limit.
example (x : ℝ → ℝ≥0) (hx : Tendsto x (𝓝[>] 0) (𝓝 0)) :
    ∀ f : ℝ≥0 →ᵇ ℝ, f 0 = 0 →
      Tendsto (fun ε => ∫ y, f y ∂(diracProba (x ε) : Measure ℝ≥0)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_extinction_iff _).mp (continuous_diracProba.continuousAt.tendsto.comp hx)
