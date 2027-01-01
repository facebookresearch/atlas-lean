/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ImpulsiveCTLDosing
import Mathlib.Tactic.NormNum

/-!
# Tests for the periodic CTL orbit under impulsive dosing

* The periodic orbit with `d = τ = 1` is a solution, positive, and periodic.
* Its value just before a dose is `C_min`, and its right limit after the first dose time is
  `C_max`.
* A periodic solution equals the orbit.
* Starting from no CTLs, the level after the first dose is `ω`.
-/

namespace DomainsTest.Biology.Epidemiology.ImpulsiveCTLDosing

open Domains.Biology.Epidemiology.ImpulsiveCTLDosing
open Filter Set Topology

/-- With `d = τ = 1` and `ω = 2` the periodic orbit is a positive solution. -/
example : IsSolution 1 2 1 (periodicSolution 1 2 1) ∧ ∀ t, 0 < periodicSolution 1 2 1 t :=
  ⟨isSolution_periodicSolution one_pos one_pos,
    fun t ↦ periodicSolution_pos one_pos two_pos one_pos t⟩

/-- It is `1`-periodic. -/
example (t : ℝ) : periodicSolution 1 2 1 (t + 1) = periodicSolution 1 2 1 t :=
  periodicSolution_add_period one_pos t

/-- Just before the dose at `t = 1` it equals `2 e^{-1} / (1 - e^{-1})`. -/
example : periodicSolution 1 2 1 1 = 2 * Real.exp (-(1 * 1)) / (1 - Real.exp (-(1 * 1))) := by
  simpa using periodicSolution_dose (d := 1) (ω := 2) one_pos 0

/-- Just after it, the level is `2 / (1 - e^{-1})`. -/
example : Tendsto (periodicSolution 1 2 1) (𝓝[>] 1) (𝓝 (2 / (1 - Real.exp (-(1 * 1))))) := by
  simpa using tendsto_periodicSolution_nhdsGT (d := 1) (ω := 2) one_pos 1

/-- A `1`-periodic solution equals the orbit at every positive time. -/
example (P : ℝ → ℝ) (hP : IsSolution 1 2 1 P) (hper : ∀ t, 0 < t → P (t + 1) = P t) :
    P 3 = periodicSolution 1 2 1 3 :=
  eq_periodicSolution_of_periodic one_pos one_pos hP hper (by norm_num)

/-- From no CTLs, the level just after the first dose is `ω`. -/
example (C : ℝ → ℝ) (hC : IsSolution 1 2 1 C) (h0 : Tendsto C (𝓝[>] 0) (𝓝 0)) :
    Tendsto C (𝓝[>] 1) (𝓝 2) := by
  have h := tendsto_nhdsGT_dose_of_zero one_pos one_pos hC h0 (k := 1) le_rfl
  simp only [Nat.cast_one, mul_one] at h
  have h1 : (1 : ℝ) - Real.exp (-1) ≠ 0 := by
    have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    linarith
  rwa [mul_div_assoc, div_self h1, mul_one] at h

end DomainsTest.Biology.Epidemiology.ImpulsiveCTLDosing
