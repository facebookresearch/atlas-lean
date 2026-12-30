/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PreferenceGames.NashMirrorDescent
import Mathlib.Tactic

/-!
# Tests for Nash mirror descent

* The geometric mixture of `μ` with itself is `μ`, with weight `0` it is `π`, and with weight `1`
  it is `μ`.
* With the indifferent preference `P ≡ 1/2`, Nash mirror descent started at `μ`, the Nash
  equilibrium, stays at `μ`.
* The one-step bound and the last-iterate bound, instantiated: with step `η = 0` the divergence
  does not grow, and the rate bound holds at `T = 1`.
-/

open Cslib.MachineLearning Cslib.MachineLearning.PreferenceGame InformationTheory

namespace CSLibExtTest.MachineLearning.PreferenceGames.NashMirrorDescent

variable {Y : Type*} [Fintype Y]

private theorem sum_toReal (p : PMF Y) : ∑ y, (p y).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ => p.apply_ne_top y, h, ENNReal.toReal_one]

omit [Fintype Y] in
private theorem ext_toReal {p q : PMF Y} (h : ∀ y, (p y).toReal = (q y).toReal) : p = q :=
  PMF.ext fun y => (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)).1 (h y)

/-! ### The geometric mixture -/

-- With weight `0`, the mixture of `π` and `μ` is `π`.
example {μ π : PMF Y} (hμ : ∀ y, μ y ≠ 0) (hπ : ∀ y, π y ≠ 0) :
    geometricMixture μ 0 π = π := by
  refine ext_toReal fun y => ?_
  rw [geometricMixture_toReal hμ hπ]
  simp [sum_toReal]

-- With weight `1`, the mixture of `π` and `μ` is `μ`.
example {μ π : PMF Y} (hμ : ∀ y, μ y ≠ 0) (hπ : ∀ y, π y ≠ 0) :
    geometricMixture μ 1 π = μ := by
  refine ext_toReal fun y => ?_
  rw [geometricMixture_toReal hμ hπ]
  simp [sum_toReal]

-- The mixture of `μ` with itself is `μ`, whatever the weight.
private theorem geometricMixture_self {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) (α : ℝ) :
    geometricMixture μ α μ = μ := by
  refine ext_toReal fun y => ?_
  have hw : ∀ y, (μ y).toReal ^ (1 - α) * (μ y).toReal ^ α = (μ y).toReal := fun y => by
    rw [← Real.rpow_add (ENNReal.toReal_pos (hμ y) (PMF.apply_ne_top _ _)), sub_add_cancel,
      Real.rpow_one]
  rw [geometricMixture_toReal hμ hμ, hw y, Finset.sum_congr rfl fun y _ => hw y, sum_toReal,
    div_one]

/-! ### The indifferent preference -/

omit [Fintype Y] in
private theorem indifferent : ∀ _y _y' : Y, (1 / 2 : ℝ) + 1 / 2 = 1 := fun _ _ => by norm_num

-- With `P ≡ 1/2`, the step from `μ` is `μ`.
private theorem nashMDStep_indifferent {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) (τ η : ℝ) :
    nashMDStep (fun _ _ => (1 / 2 : ℝ)) μ τ η μ = μ := by
  refine ext_toReal fun y => ?_
  have hpa : ∀ y, preferenceAgainst (fun _ _ => (1 / 2 : ℝ)) μ y = 1 / 2 := fun y => by
    simp only [preferenceAgainst, ← Finset.sum_mul, sum_toReal, one_mul]
  rw [nashMDStep_toReal, geometricMixture_self hμ]
  simp only [hpa, ← Finset.sum_mul, sum_toReal, one_mul]
  rw [mul_div_assoc, div_self (Real.exp_pos _).ne', mul_one]

-- With `P ≡ 1/2`, Nash mirror descent started at `μ` stays at `μ`.
example {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) (τ η : ℝ) (t : ℕ) :
    nashMirrorDescent (fun _ _ => (1 / 2 : ℝ)) μ τ η μ t = μ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change nashMDStep _ μ τ η (nashMirrorDescent _ μ τ η μ t) = μ
    rw [ih, nashMDStep_indifferent hμ]

/-! ### The bounds -/

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

-- With step `0`, the divergence from the equilibrium does not grow in one step.
example {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1) (hP0 : ∀ y y', 0 ≤ P y y')
    {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {τ : ℝ} (hτ : 0 < τ) {πstar : PMF Y}
    (hstar : bestResponse P μ τ πstar = πstar) {π : PMF Y} (hπ : ∀ y, π y ≠ 0) :
    (klDiv πstar.toMeasure (nashMDStep P μ τ 0 π).toMeasure).toReal ≤
      (klDiv πstar.toMeasure π.toMeasure).toReal := by
  have h := (klDiv_nashMDStep_le hP hP0 hμ hτ le_rfl (by simp) hstar hπ).1
  simpa using h

-- The tuned rate at `T = 1` (where the step is `0`): `KL(π⋆ ‖ π₁) ≤ KL(π⋆ ‖ π₀)`.
example {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1) (hP0 : ∀ y y', 0 ≤ P y y')
    {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {τ : ℝ} (hτ : 0 < τ) {πstar : PMF Y}
    (hstar : bestResponse P μ τ πstar = πstar) {π₀ : PMF Y} (hπ₀ : ∀ y, π₀ y ≠ 0) :
    (klDiv πstar.toMeasure (nashMirrorDescent P μ τ (Real.log 1 / (τ * 1)) π₀ 1).toMeasure).toReal ≤
      (klDiv πstar.toMeasure π₀.toMeasure).toReal := by
  have h := (klDiv_nashMirrorDescent_le hP hP0 hμ hτ hstar hπ₀).2 1 le_rfl (by simpa using hτ.le)
  simpa using h

end CSLibExtTest.MachineLearning.PreferenceGames.NashMirrorDescent
