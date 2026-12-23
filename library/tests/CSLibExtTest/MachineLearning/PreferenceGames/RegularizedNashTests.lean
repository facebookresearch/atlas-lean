/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PreferenceGames.RegularizedNash
import Mathlib.Tactic

/-!
# Tests for the regularized preference game

* The preference of a point mass over a point mass is the preference of the two responses, and
  the preference of a point mass over itself is `1/2`.
* With the indifferent preference `P ≡ 1/2`, every best response is the reference policy `μ`, so
  the unique Nash equilibrium is the pair `(μ, μ)`, with value `1/2`, and `μ`'s regularized
  preference over every policy is at least `1/2`.
* With prompts, the pair that plays the reference policy at every prompt is a Nash equilibrium of
  the averaged indifferent game, and a pair that differs at a prompt of positive probability is
  not.
-/

open Cslib.MachineLearning Cslib.MachineLearning.PreferenceGame InformationTheory

namespace CSLibExtTest.MachineLearning.PreferenceGames.RegularizedNash

variable {Y : Type*} [Fintype Y]

/-! ### Point masses -/

section PointMasses

variable [DecidableEq Y]

-- `𝒫(δ_a ≻ δ_b) = P(a, b)`.
example (P : Y → Y → ℝ) (a b : Y) : preference P (PMF.pure a) (PMF.pure b) = P a b := by
  simp [preference, preferenceAgainst, PMF.pure_apply, apply_ite ENNReal.toReal, ite_mul]

-- `𝒫(δ_a ≻ δ_a) = 1/2` for a preference with `P(y, y') + P(y', y) = 1`.
example {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1) (a : Y) :
    preference P (PMF.pure a) (PMF.pure a) = 1 / 2 :=
  preference_self hP (PMF.pure a)

end PointMasses

/-! ### The indifferent preference -/

private theorem sum_toReal (p : PMF Y) : ∑ y, (p y).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ => p.apply_ne_top y, h, ENNReal.toReal_one]

omit [Fintype Y] in
private theorem indifferent : ∀ _y _y' : Y, (1 / 2 : ℝ) + 1 / 2 = 1 := fun _ _ => by norm_num

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

-- With `P ≡ 1/2`, every best response is the reference policy.
private theorem bestResponse_indifferent {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {τ : ℝ}
    (hτ : 0 < τ) (π' : PMF Y) : bestResponse (fun _ _ => (1 / 2 : ℝ)) μ τ π' = μ := by
  have hpa : ∀ y, preferenceAgainst (fun _ _ => (1 / 2 : ℝ)) π' y = 1 / 2 := fun y => by
    simp only [preferenceAgainst, ← Finset.sum_mul, sum_toReal, one_mul]
  ext y
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  rw [(bestResponse_spec hμ hτ π').2.1 y]
  simp only [hpa, ← Finset.sum_mul, sum_toReal, one_mul]
  rw [mul_div_assoc, div_self (Real.exp_pos _).ne', mul_one]

-- With `P ≡ 1/2`, the unique Nash equilibrium is `(μ, μ)`.
example [Nonempty Y] {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {τ : ℝ} (hτ : 0 < τ) (π π' : PMF Y) :
    (IsMaxOn (fun σ => regularizedPreference (fun _ _ => (1 / 2 : ℝ)) μ τ σ π') Set.univ π ∧
        IsMinOn (fun σ => regularizedPreference (fun _ _ => (1 / 2 : ℝ)) μ τ π σ) Set.univ π') ↔
      π = μ ∧ π' = μ := by
  obtain ⟨πstar, hnash, -, -, hfix, -, -⟩ := exists_nashEquilibrium indifferent hμ hτ
  have hμstar : μ = πstar := (hfix μ).1 (bestResponse_indifferent hμ hτ μ)
  rw [hnash, ← hμstar]

-- With `P ≡ 1/2`, the regularized preference of `μ` over itself is `1/2`, and its regularized
-- preference over every policy is at least `1/2`.
example [Nonempty Y] {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {τ : ℝ} (hτ : 0 < τ) (σ : PMF Y) :
    regularizedPreference (fun _ _ => (1 / 2 : ℝ)) μ τ μ μ = 1 / 2 ∧
      1 / 2 ≤ regularizedPreference (fun _ _ => (1 / 2 : ℝ)) μ τ μ σ := by
  obtain ⟨πstar, -, hval, -, hfix, -, hhalf⟩ := exists_nashEquilibrium indifferent hμ hτ
  have hμstar : μ = πstar := (hfix μ).1 (bestResponse_indifferent hμ hτ μ)
  subst hμstar
  exact ⟨hval, (hhalf _).2 rfl σ⟩

-- The identity of the best response: `𝒫_τ(π ≻ π') = 𝒫_τ(T(π') ≻ π') - τ KL(π ‖ T(π'))`, and
-- `T(π')` charges every response.
example (P : Y → Y → ℝ) {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {τ : ℝ} (hτ : 0 < τ) (π π' : PMF Y)
    (y : Y) :
    regularizedPreference P μ τ π π' ≤ regularizedPreference P μ τ (bestResponse P μ τ π') π' ∧
      0 < bestResponse P μ τ π' y := by
  obtain ⟨-, -, hid, -, -, hpos⟩ := bestResponse_spec (P := P) hμ hτ π'
  refine ⟨?_, hpos y⟩
  rw [hid π]
  have := mul_nonneg hτ.le
    (ENNReal.toReal_nonneg (a := klDiv π.toMeasure (bestResponse P μ τ π').toMeasure))
  linarith

/-! ### Prompts -/

-- The reference policy at every prompt is a Nash equilibrium of the averaged indifferent game.
example {X : Type*} [Fintype X] (ρ : PMF X) {μ : X → PMF Y} (hμ : ∀ x y, μ x y ≠ 0) {τ : ℝ}
    (hτ : 0 < τ) :
    IsMaxOn (fun σ => averagedRegularizedPreference ρ (fun _ _ _ => (1 / 2 : ℝ)) μ τ σ μ)
        Set.univ μ ∧
      IsMinOn (fun σ => averagedRegularizedPreference ρ (fun _ _ _ => (1 / 2 : ℝ)) μ τ μ σ)
        Set.univ μ :=
  (isMaxOn_isMinOn_averagedRegularizedPreference_iff ρ (fun _ => indifferent) hμ hτ μ μ).2
    fun x _ => ⟨rfl, bestResponse_indifferent (hμ x) hτ (μ x)⟩

-- A pair whose first policy differs from the reference at a prompt of positive probability is
-- not a Nash equilibrium of the averaged indifferent game.
example {X : Type*} [Fintype X] (ρ : PMF X) {μ : X → PMF Y} (hμ : ∀ x y, μ x y ≠ 0) {τ : ℝ}
    (hτ : 0 < τ) (π : X → PMF Y) (x : X) (hx : 0 < ρ x) (hπ : π x ≠ μ x) :
    ¬ (IsMaxOn (fun σ => averagedRegularizedPreference ρ (fun _ _ _ => (1 / 2 : ℝ)) μ τ σ π)
        Set.univ π ∧
      IsMinOn (fun σ => averagedRegularizedPreference ρ (fun _ _ _ => (1 / 2 : ℝ)) μ τ π σ)
        Set.univ π) := by
  rw [isMaxOn_isMinOn_averagedRegularizedPreference_iff ρ (fun _ => indifferent) hμ hτ π π]
  intro h
  exact hπ ((h x hx).2.symm.trans (bestResponse_indifferent (hμ x) hτ (π x)))

end CSLibExtTest.MachineLearning.PreferenceGames.RegularizedNash
