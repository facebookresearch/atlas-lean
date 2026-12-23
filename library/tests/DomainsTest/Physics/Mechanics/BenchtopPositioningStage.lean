/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.Mechanics.BenchtopPositioningStage
import Mathlib.Tactic.NormNum

/-!
# Tests for the benchtop positioning stage model

The test stage has gear ratio `2`, unit inertias, resistance, inductance and motor constant, no
friction, no load torque, a 1024-line disk with four-edge decoding and the constant voltage `1`
on the infinite horizon. Its trajectory has motor speed `1` and no current: the motor angle is
`t`, the load angle `t / 2`, the back EMF balances the voltage and every torque vanishes. The
encoder counts with the floor convention at the levels `k Δ`, `Δ = 2π / 4096`, so the count is
`0` at the start and `1` after one spacing. The model's theorems then give the output and
gear-port torques `0` and the load angle `3 / 2` at time `3`.
-/

open Set

namespace DomainsTest.Physics.Mechanics.BenchtopPositioningStage

open Domains.Physics.Mechanics

/-- The count spacing `2π / 4096` of a 1024-line disk with four-edge decoding. -/
private noncomputable abbrev spacing : ℝ := 2 * Real.pi / (((4 : ℕ) : ℝ) * ((1024 : ℕ) : ℝ))

private theorem spacing_pos : 0 < spacing := by
  unfold spacing
  have := Real.pi_pos
  positivity

/-- The stage turning at constant motor speed `1` under the constant voltage `1`. -/
private noncomputable def uniform : BenchtopPositioningStage where
  G := 2
  Jm := 1
  JL := 1
  bm := 0
  bL := 0
  R := 1
  L := 1
  K := 1
  nLines := 1024
  decoding := 4
  Δ := spacing
  T := ⊤
  G_pos := by norm_num
  Jm_pos := by norm_num
  JL_pos := by norm_num
  bm_nonneg := le_rfl
  bL_nonneg := le_rfl
  R_pos := by norm_num
  L_pos := by norm_num
  K_pos := by norm_num
  one_le_nLines := by norm_num
  decoding_mem := Or.inr (Or.inr rfl)
  Δ_eq := rfl
  T_pos := EReal.zero_lt_top
  V := fun _ => 1
  τext := fun _ => 0
  jumps := ∅
  jumps_subset := empty_subset _
  not_continuousWithinAt_of_mem_jumps := fun _ ht => absurd ht (notMem_empty _)
  jumps_finite := fun _ _ => by simp
  V_continuousWithinAt := fun _ _ => continuousWithinAt_const
  V_rightLimit := fun _ ht => absurd ht (notMem_empty _)
  V_leftLimit := fun _ ht => absurd ht (notMem_empty _)
  τext_continuousWithinAt := fun _ _ => continuousWithinAt_const
  τext_rightLimit := fun _ ht => absurd ht (notMem_empty _)
  τext_leftLimit := fun _ ht => absurd ht (notMem_empty _)
  θm := fun t => t
  ωm := fun _ => 1
  θL := fun t => t / 2
  ωL := fun _ => 1 / 2
  i := fun _ => 0
  e := fun _ => 1
  τe := fun _ => 0
  τg := fun _ => 0
  τout := fun _ => 0
  count := fun t => ⌊t / spacing⌋
  hasDerivWithinAt_θm := fun t _ => (hasDerivAt_id t).hasDerivWithinAt
  continuousOn_ωm := continuousOn_const
  continuousOn_i := continuousOn_const
  angle_eq := fun t _ => by ring
  speed_eq := fun _ _ => by norm_num
  virtual_work := fun _ _ _ => by simp
  motor_balance := fun _ _ => ⟨0, hasDerivWithinAt_const _ _ _, by norm_num⟩
  load_balance := fun _ _ => ⟨0, hasDerivWithinAt_const _ _ _, by norm_num⟩
  armature := fun _ _ => ⟨0, hasDerivWithinAt_const _ _ _, by norm_num⟩
  back_emf := fun _ _ => by norm_num
  torque_eq := fun _ _ => by norm_num
  count_spec := ⟨0, fun t _ => by
    simp only [sub_zero]
    exact ⟨by have := Int.ceil_le_floor_add_one (t / spacing); omega, le_rfl⟩⟩

/-- Every time `t ≥ 0` belongs to the infinite horizon. -/
private theorem mem_stageTimes {t : ℝ} (ht : 0 ≤ t) : t ∈ stageTimes uniform.T :=
  ⟨ht, EReal.coe_lt_top t⟩

/-- Derivatives within the infinite horizon are unique. -/
example : UniqueDiffOn ℝ (stageTimes ⊤) := uniqueDiffOn_stageTimes EReal.zero_lt_top

/-- The count spacing is positive. -/
example : 0 < uniform.Δ := uniform.Δ_pos

/-- The count is `0` at the start and `1` after one spacing. -/
example : uniform.count 0 = 0 ∧ uniform.count uniform.Δ = 1 := by
  refine ⟨by simp [uniform], ?_⟩
  change ⌊spacing / spacing⌋ = 1
  rw [div_self spacing_pos.ne', Int.floor_one]

/-- The gear's output torque is `G τ_g = 0`. -/
example : uniform.τout 1 = 2 * 0 := uniform.outputTorque_eq (mem_stageTimes zero_le_one)

/-- The load angle at time `3` is `3 / 2`. -/
example : uniform.θL 3 = 3 / 2 := by
  rw [uniform.loadAngle_eq (mem_stageTimes (by norm_num))]
  rfl

/-- The load speed is `1 / 2`. -/
example : uniform.ωL 1 = 1 / 2 := by
  rw [uniform.loadSpeed_eq (mem_stageTimes zero_le_one)]
  rfl

/-- A stage whose inputs are continuous within `[0, T)` at every time has no jump time. -/
example (m : BenchtopPositioningStage) (hV : ∀ t, ContinuousWithinAt m.V (stageTimes m.T) t)
    (hτ : ∀ t, ContinuousWithinAt m.τext (stageTimes m.T) t) : m.jumps = ∅ :=
  eq_empty_of_forall_notMem fun t ↦ m.notMem_jumps_of_continuousWithinAt (hV t) (hτ t)

/-- So, with continuous inputs, the motor balance holds at every time of `[0, T)`. -/
example (m : BenchtopPositioningStage) (hV : ∀ t, ContinuousWithinAt m.V (stageTimes m.T) t)
    (hτ : ∀ t, ContinuousWithinAt m.τext (stageTimes m.T) t) {t : ℝ} (ht : t ∈ stageTimes m.T) :
    ∃ a, HasDerivWithinAt m.ωm a (stageTimes m.T) t ∧
      m.Jm * a = m.τe t - m.bm * m.ωm t - m.τg t :=
  m.motor_balance t ⟨ht, m.notMem_jumps_of_continuousWithinAt (hV t) (hτ t)⟩

/-- The jump times of the test stage, whose inputs are constant, are exactly the times at which an
input is not continuous: there are none. -/
example : uniform.jumps = {t ∈ stageTimes uniform.T | ¬ (ContinuousWithinAt uniform.V
    (stageTimes uniform.T) t ∧ ContinuousWithinAt uniform.τext (stageTimes uniform.T) t)} :=
  uniform.jumps_eq

/-- The gear-port torque at time `1` is the determined value
`(J_L τ_e + (J_m b_L - J_L b_m) ω_m + G J_m τ_ext) / (J_L + G² J_m) = 0`. -/
example : uniform.τg 1 = (1 * 0 + (1 * 0 - 1 * 0) * 1 + 2 * 1 * 0) / (1 + 2 ^ 2 * 1) :=
  uniform.gearTorque_eq ⟨mem_stageTimes zero_le_one, notMem_empty _⟩

end DomainsTest.Physics.Mechanics.BenchtopPositioningStage
