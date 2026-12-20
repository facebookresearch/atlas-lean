/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SEIRIntervalPredictor
import Mathlib.Tactic.NormNum

/-! Tests for the interval predictor of the discrete-time SEIR model. -/

namespace DomainsTest.Biology.Epidemiology.SEIRIntervalPredictor

open Domains.Biology.Epidemiology.SEIRIntervalPredictor

/-- Rates for the tests. -/
private noncomputable def ρ₀ : Rates := ⟨1 / 4, 1 / 7, 1 / 10, 1 / 100⟩

/-- Lower rate bounds. -/
private noncomputable def ρLo : Rates := ⟨1 / 5, 1 / 8, 1 / 12, 1 / 200⟩

/-- Upper rate bounds. -/
private noncomputable def ρHi : Rates := ⟨1 / 3, 1 / 6, 1 / 8, 1 / 50⟩

/-- An initial state with total population `1`. -/
private noncomputable def x₀ : State := ⟨9 / 10, 1 / 20, 1 / 20, 0, 0⟩

/-- A trajectory with constant rates and contact numbers `p = 1 / 2`, `r = 1`. -/
private noncomputable def traj (t : ℕ) : State :=
  (fun s => step 1 (1 / 10) ρ₀ (1 / 2) 1 s)^[t] x₀

/-- One day of the model, computed by hand. -/
example : step 1 (1 / 10) ρ₀ (1 / 2) 1 x₀ =
    ⟨9 / 10 - 1 / 4 * (1 / 40 + 1 / 20) * (9 / 10),
      (1 - 11 / 10 * (1 / 7)) * (1 / 20) + 1 / 4 * (1 / 40 + 1 / 20) * (9 / 10),
      (1 - 1 / 10 - 1 / 100) * (1 / 20) + 1 / 7 * (1 / 20),
      1 / 10 * (1 / 20) + 1 / 10 * (1 / 7) * (1 / 20), 1 / 100 * (1 / 20)⟩ := by
  simp only [step, ρ₀, x₀, State.mk.injEq]
  norm_num

/-- The population stays `1` along the trajectory. -/
example (t : ℕ) : (traj t).total = 1 := by
  induction t with
  | zero => norm_num [traj, x₀, State.total]
  | succ t ih => rw [traj, Function.iterate_succ_apply', ← traj, step_total, ih]

/-- The hypotheses of `predictor_encloses` hold for a nondegenerate instance, with genuine intervals
for every rate, contact number and initial compartment, so the theorem applies to it: on every
day the predicted bounds enclose the trajectory and lie in `[0, 1]`. -/
example (t : ℕ) :
    let q := predictor 1 (1 / 10) 3 2 ρLo ρHi (fun _ => 1 / 4) (fun _ => 1) (fun _ => 1 / 2)
      (fun _ => 3 / 2) ⟨4 / 5, 0, 0, 0, 0⟩ ⟨1, 1 / 10, 1 / 10, 1 / 10, 1 / 10⟩ t
    q.1 ≤ traj t ∧ traj t ≤ q.2 ∧ State.const 0 ≤ q.1 ∧ q.1 ≤ State.const 1 ∧
      State.const 0 ≤ q.2 ∧ q.2 ≤ State.const 1 := by
  refine predictor_encloses (ρ := fun _ => ρ₀) (p := fun _ => 1 / 2) (r := fun _ => 1)
    one_pos (by norm_num) (fun t => ?_) ?_ (fun _ => ?_) ?_ (fun _ => ?_) (fun _ => ?_)
    (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) ?_ (fun _ => ?_) ?_ ?_ t
  · rw [traj, Function.iterate_succ_apply', ← traj]
  · norm_num [traj, x₀, State.total]
  · simp only [Rates.le_def, ρLo, ρHi, ρ₀]
    norm_num
  · simp only [ρLo]
    norm_num
  all_goals
    try simp only [ρHi, State.le_def, State.const, traj, x₀, Function.iterate_zero_apply]
    norm_num

/-- Rates of the counterexample below, all positive: `b = 1 / 2`, `σ = γ = 1 / 10`,
`μ = 1 / 100`. -/
private noncomputable def ρ₁ : Rates := ⟨1 / 2, 1 / 10, 1 / 10, 1 / 100⟩

/-- Initial state of the counterexample below, with total population `1`. -/
private noncomputable def y₀ : State := ⟨1 / 2, 0, 1 / 2, 0, 0⟩

/-- The trajectory of the counterexample below: `N = 1`, `κ = 1 / 10`, rates `ρ₁` and contact
numbers `p = r = 1 / 2`. -/
private noncomputable def badTraj (t : ℕ) : State :=
  (fun s => step 1 (1 / 10) ρ₁ (1 / 2) (1 / 2) s)^[t] y₀

/-- The interval predictor of the counterexample below: delays `τp = τr = 1`, exact rate bounds
`ρ₁`, contact bounds `pLo = rLo = rHi = 1 / 2` and `pHi = 20`, and exact initial bounds. -/
private noncomputable def badPredictor : ℕ → State × State :=
  predictor 1 (1 / 10) 1 1 ρ₁ ρ₁ (fun _ => 1 / 2) (fun _ => 20) (fun _ => 1 / 2) (fun _ => 1 / 2)
    y₀ y₀

/-- The data of the counterexample below satisfy conditions (10), the initial population is `1`,
the trajectory follows the model, and the upper contact bounds are not ordered. -/
example : 2 * ρ₁.b * (1 / 2) ≤ 1 ∧ ρ₁.σ ≤ 1 / (1 + 1 / 10) ∧ ρ₁.γ + ρ₁.μ ≤ 1 ∧
    (badTraj 0).total = 1 ∧
    (∀ t, badTraj (t + 1) = step 1 (1 / 10) ρ₁ (1 / 2) (1 / 2) (badTraj t)) ∧
    ¬ (20 : ℝ) ≤ 1 / 2 := by
  refine ⟨by norm_num [ρ₁], by norm_num [ρ₁], by norm_num [ρ₁], by
    norm_num [badTraj, y₀, State.total], fun t => ?_, by norm_num⟩
  rw [badTraj, Function.iterate_succ_apply', ← badTraj]

/-- Without the ordering `pHi t ≤ rHi t` of the upper contact bounds, the conclusion of
`predictor_encloses` fails, although every other hypothesis holds for `badPredictor` and
`badTraj`: the rates are positive with exact bounds, `κ` and the delays are positive, the contact
numbers satisfy `p = r = 1 / 2` with positive lower bounds, conditions (10) hold
(`2 * (1 / 2) * (1 / 2) ≤ 1`, `1 / 10 ≤ 1 / (1 + 1 / 10)`, `1 / 10 + 1 / 100 ≤ 1`), and the initial
bounds are exact in `[0, 1]`; only the upper bound `pHi = 20` exceeds `rHi = 1 / 2`. The lower
susceptible prediction is negative on day 1 and exceeds the actual susceptible compartment on
day 2. -/
example : (badPredictor 1).1.S = -2 ∧ (badPredictor 2).1.S = 37 / 5 ∧
    (badTraj 2).S < (badPredictor 2).1.S := by
  have h₁ : (badPredictor 1).1.S = -2 := by
    norm_num [badPredictor, predictor, lowerStep, ρ₁, y₀]
  have h₂ : (badPredictor 2).1.S = 37 / 5 := by
    norm_num [badPredictor, predictor, lowerStep, upperStep, ρ₁, y₀]
  refine ⟨h₁, h₂, ?_⟩
  rw [h₂]
  norm_num [badTraj, step, ρ₁, y₀]

/-- The remaining hypotheses of `predictor_encloses` for the counterexample: exact rate bounds with
nonnegative lower bounds, the contact numbers within their bounds with nonnegative lower bounds,
`p ≤ r`, and exact initial bounds in `[0, 1]`. -/
example : (ρ₁ ≤ ρ₁ ∧ ρ₁ ≤ ρ₁) ∧ (0 ≤ ρ₁.b ∧ 0 ≤ ρ₁.σ ∧ 0 ≤ ρ₁.γ ∧ 0 ≤ ρ₁.μ) ∧
    ((1 / 2 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 20) ∧ (0 : ℝ) ≤ 1 / 2 ∧
    (State.const 0 ≤ y₀ ∧ y₀ ≤ badTraj 0 ∧ badTraj 0 ≤ y₀ ∧ y₀ ≤ State.const 1) := by
  refine ⟨⟨?_, ?_⟩, ?_, by norm_num, by norm_num, ?_⟩
  · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · norm_num [ρ₁]
  · simp only [State.le_def, State.const, badTraj, y₀, Function.iterate_zero_apply]
    norm_num

/-- The conclusion of `predictor_encloses` fails for the counterexample. -/
example : ¬ ∀ t, (badPredictor t).1 ≤ badTraj t ∧ badTraj t ≤ (badPredictor t).2 ∧
    State.const 0 ≤ (badPredictor t).1 ∧ (badPredictor t).1 ≤ State.const 1 ∧
    State.const 0 ≤ (badPredictor t).2 ∧ (badPredictor t).2 ≤ State.const 1 := by
  intro h
  have h₂ := (State.le_def.mp (h 2).1).1
  have hL : (badPredictor 2).1.S = 37 / 5 := by
    norm_num [badPredictor, predictor, lowerStep, upperStep, ρ₁, y₀]
  rw [hL] at h₂
  have : (badTraj 2).S < 37 / 5 := by norm_num [badTraj, step, ρ₁, y₀]
  exact (not_le.mpr this) h₂

end DomainsTest.Biology.Epidemiology.SEIRIntervalPredictor
