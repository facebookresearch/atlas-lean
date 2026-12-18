/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.MuscleRedundancy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum

/-!
# Tests for the objective and constraint operators of muscle redundancy

A problem with one muscle and one joint on `[0, 1]`, weight `2`, all laws and curves zero
and all normalization constants `1`, and a trajectory with constant excitation `1 / 2`,
constant actuator input `1 / 4` and all other functions zero. The operators give the
objective `(1 / 2) ^ 2 + 2 * (1 / 4) ^ 2 = 3 / 8`, the control bounds hold, and torque
balance fails, since the inverse-dynamics torque `0` differs from the actuator torque
`1 / 4`. A last example reads the activation dynamics off the specification for any problem.
-/

namespace DomainsTest.Biology.MuscleRedundancy

open Set MeasureTheory
open WantedExt.Biology.MuscleRedundancyWanted

/-- One muscle and one joint on `[0, 1]`, weight `2`, zero laws and curves, unit constants. -/
private noncomputable def p : ProblemData 1 1 where
  t₀ := 0
  tf := 1
  time_lt := zero_lt_one
  muscles_pos := Nat.one_pos
  joints_pos := Nat.one_pos
  inverseTorque := fun _ _ => 0
  momentArm := fun _ _ _ => 0
  actuatorStrength := 1
  weight := 2
  weight_pos := two_pos
  activationLaw := fun _ _ _ _ => 0
  tendonCurve := fun _ _ => 0
  activeCurve := fun _ _ => 0
  velocityCurve := fun _ _ => 0
  passiveCurve := fun _ _ => 0
  f₁ := fun _ _ _ _ => 0
  f₂ := fun _ _ _ _ => 0
  f₃ := fun _ _ _ _ _ => 0
  f₄ := fun _ _ _ _ _ => 0
  muscleTendonLength := fun _ _ => 0
  tendonSlackLength := fun _ => 1
  optimalFiberLength := fun _ => 1
  maxFiberVelocity := fun _ => 1
  peakForce := fun _ => 1
  optimalPennation := fun _ => 0
  tendonSlackLength_pos := fun _ => one_pos
  optimalFiberLength_pos := fun _ => one_pos
  maxFiberVelocity_pos := fun _ => one_pos
  peakForce_pos := fun _ => one_pos
  forceRateScale := 1
  forceRateScale_pos := one_pos

/-- Constant excitation `1 / 2` and actuator input `1 / 4`; every other function is zero. -/
private noncomputable def x : Trajectory p where
  excitation := fun _ _ => 1 / 2
  actuatorInput := fun _ _ => 1 / 4
  activation := fun _ _ => 0
  tendonForce := fun _ _ => 0
  muscleForce := fun _ _ => 0
  tendonLength := fun _ _ => 0
  fiberLength := fun _ _ => 0
  pennation := fun _ _ => 0
  uF := fun _ _ => 0
  uv := fun _ _ => 0
  excitation_continuous := fun _ => continuousOn_const
  actuatorInput_continuous := fun _ => continuousOn_const
  uF_continuous := fun _ => continuousOn_const
  uv_continuous := fun _ => continuousOn_const
  activation_differentiable := fun _ => differentiableOn_const _
  tendonForce_differentiable := fun _ => differentiableOn_const _
  fiberLength_differentiable := fun _ => differentiableOn_const _

/-- The objective is the integral of the cost density: `3 / 8` for the constant trajectory. -/
example : (objectiveAndConstraintOperators p).1.objective x = 3 / 8 := by
  rw [(objectiveAndConstraintOperators p).2.1 x]
  simp [costDensity, x, p]
  norm_num

/-- The cost density of every trajectory is interval-integrable on `[t₀, tf]`. -/
example : IntervalIntegrable (costDensity x) volume p.t₀ p.tf :=
  (objectiveAndConstraintOperators p).2.2.1 x

/-- The constant trajectory satisfies the control bounds. -/
example : (objectiveAndConstraintOperators p).1.controlBounds x := by
  rw [(objectiveAndConstraintOperators p).2.2.2.1 x]
  refine ⟨fun _ _ _ => ?_, fun _ _ _ => ?_⟩ <;> simp only [x] <;> norm_num

/-- Torque balance fails: the inverse-dynamics torque `0` is not the actuator torque `1 / 4`. -/
example : ¬ (objectiveAndConstraintOperators p).1.torqueBalance x := by
  rw [(objectiveAndConstraintOperators p).2.2.2.2.1 x]
  intro h
  have h0 := h 0 0 (by simp [p])
  simp [p, x] at h0

/-- For every problem, the activation-dynamics operator is the activation law along `[t₀, tf]`. -/
example {M K : ℕ} (q : ProblemData M K) (y : Trajectory q) :
    (objectiveAndConstraintOperators q).1.activationDynamics y ↔ ∀ m t, t ∈ Icc q.t₀ q.tf →
      HasDerivWithinAt (y.activation m)
        (q.activationLaw m t (y.excitation m t) (y.activation m t)) (Icc q.t₀ q.tf) t :=
  (objectiveAndConstraintOperators q).2.2.2.2.2.1 y

end DomainsTest.Biology.MuscleRedundancy
