/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.CycleAveragedCellCyclePDE

@[expose] public section

/-!
# Tests for the cycle-averaged cell-cycle model

The cycle length at unit speeds, and the travelling density `p φ t = exp((t - φ) log 2)`, which
doubles each unit of time. At the constant speed `v ≡ 1` it satisfies every field of
`IsCellCycleSolution`, so that class is not empty.
-/

namespace DomainsTest.Biology.Dynamics.CycleAveragedCellCyclePDE

open Domains.Biology.Dynamics.CycleAveragedCellCyclePDE

example : cycleLength 1 1 = 1 := by norm_num [cycleLength]

/-- The constant speed, both phases at speed one. -/
noncomputable def unitSpeed : ℝ → ℝ := fun _ => 1

theorem isTwoPhaseSpeed_unitSpeed : IsTwoPhaseSpeed unitSpeed 1 1 :=
  { first_pos := one_pos
    second_pos := one_pos
    on_first := fun _ _ => rfl
    on_second := fun _ _ => rfl }

/-- The travelling density `p φ t = exp ((t - φ) log 2)`, which doubles each unit of time. -/
noncomputable def travelling : ℝ → ℝ → ℝ := fun φ t => Real.exp ((t - φ) * Real.log 2)

theorem travelling_hasDerivAt_time (φ t : ℝ) :
    HasDerivAt (fun s => travelling φ s) (Real.log 2 * travelling φ t) t := by
  have h : HasDerivAt (fun s : ℝ => (s - φ) * Real.log 2) (Real.log 2) t := by
    simpa using ((hasDerivAt_id t).sub_const φ).mul_const (Real.log 2)
  simpa [travelling, mul_comm] using h.exp

theorem travelling_hasDerivAt_space (φ t : ℝ) :
    HasDerivAt (fun ψ => travelling ψ t) (-(Real.log 2 * travelling φ t)) φ := by
  have h : HasDerivAt (fun ψ : ℝ => (t - ψ) * Real.log 2) (-Real.log 2) φ := by
    simpa using ((hasDerivAt_const φ t).sub (hasDerivAt_id φ)).mul_const (Real.log 2)
  have hd := h.exp
  simp only [travelling]
  convert hd using 1
  ring

theorem travelling_deriv_space (φ t : ℝ) :
    deriv (fun ψ => travelling ψ t) φ = -(Real.log 2 * travelling φ t) :=
  (travelling_hasDerivAt_space φ t).deriv

theorem travelling_continuous_time (φ : ℝ) : Continuous fun t => travelling φ t := by
  simp only [travelling]
  exact Real.continuous_exp.comp (by continuity)

theorem travelling_continuous_space (t : ℝ) : Continuous fun ψ => travelling ψ t := by
  simp only [travelling]
  exact Real.continuous_exp.comp (by continuity)

/-- The travelling density doubles over one unit of time, which is the cycle length at unit
speeds, so it satisfies the mitosis boundary condition. -/
theorem travelling_mitosis (t : ℝ) : 1 * travelling 0 t = 2 * (1 * travelling 1 t) := by
  simp only [travelling, one_mul]
  rw [show (t - 1) * Real.log 2 = (t - 0) * Real.log 2 - Real.log 2 by ring, Real.exp_sub,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  field_simp

/-- The travelling density is a solution of the transport model at unit speed: the class
`IsCellCycleSolution` is not empty. -/
theorem isCellCycleSolution_travelling :
    IsCellCycleSolution travelling unitSpeed 1 1 (fun φ => travelling φ 0) where
  initial := fun _ _ => rfl
  continuous_time := fun φ _ => (travelling_continuous_time φ).continuousOn
  continuous_first := fun t _ => (travelling_continuous_space t).continuousOn
  continuous_second := fun t _ => (travelling_continuous_space t).continuousOn
  smooth_first := by
    apply ContDiff.contDiffOn
    simp only [travelling]
    exact Real.contDiff_exp.comp (by fun_prop)
  smooth_second := by
    apply ContDiff.contDiffOn
    simp only [travelling]
    exact Real.contDiff_exp.comp (by fun_prop)
  transport := fun t _ φ _ _ => by
    rw [travelling_deriv_space, unitSpeed]
    simpa using travelling_hasDerivAt_time φ t
  flux_interface := fun t _ => by
    simp only [one_mul]
    exact (travelling_continuous_space t).continuousWithinAt
  mitosis := fun t _ => travelling_mitosis t

end DomainsTest.Biology.Dynamics.CycleAveragedCellCyclePDE
