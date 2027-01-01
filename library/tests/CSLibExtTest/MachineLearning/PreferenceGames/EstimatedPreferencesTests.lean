/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PreferenceGames.EstimatedPreferences
import MathlibExt.InformationTheory.GallagerExponent

/-!
# Tests for estimated preferences

Two answers, `true` and `false`, and a temperature `τ > 0`.

* For `ε ≥ 0`, the true preference is indifferent, `P ≡ 1/2`, and the estimate has `P̂(true,
  false) = 1/2 + ε`, `P̂(false, true) = 1/2 - ε`, so the two differ by at most `ε`. With the uniform
  reference, the uniform policy is its own best response for `P`, and for `P̂` the policy that gives
  `true` the probability `e^{ε/τ}/(1 + e^{ε/τ})`. The 1-norm, divergence and exploitability bounds
  follow.
* An estimate that is not a preference, `P̂ ≡ 1`, with a reference that is a point mass, which is
  not positive: this point mass is a fixed point of both best-response maps.
* Without the penalty: for `ε = 3`, a size at which the preferences are not probabilities, the
  von Neumann winners are the two point masses; for `0 < ε ≤ 1` the preferences lie in `[0, 1]`.

Every hypothesis is proved.
-/

open Cslib.MachineLearning Cslib.MachineLearning.PreferenceGame InformationTheory
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)

namespace CSLibExtTest.MachineLearning.PreferenceGames.EstimatedPreferences

/-! ### An estimate that prefers one answer -/

-- The uniform reference on two answers.
private noncomputable def μ₀ : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

private theorem μ₀_apply (b : Bool) : (μ₀ b).toReal = 1 / 2 := by
  simp [μ₀, PMF.ofFintype_apply]

private theorem μ₀_ne_zero (b : Bool) : μ₀ b ≠ 0 := by
  simp [μ₀, PMF.ofFintype_apply]

-- The indifferent preference.
private noncomputable def P₀ : Bool → Bool → ℝ := fun _ _ => 1 / 2

-- The estimate `1/2 + ε (b(y) - b(y'))`, with `b(true) = 1` and `b(false) = 0`.
private noncomputable def Ph₀ (ε : ℝ) : Bool → Bool → ℝ :=
  fun y y' => 1 / 2 + ε * ((if y then 1 else 0) - (if y' then 1 else 0))

-- The probability of `true` under the fixed point for the estimate.
private noncomputable def s (ε τ : ℝ) : ℝ := Real.exp (ε / τ) / (1 + Real.exp (ε / τ))

private theorem s_mem (ε τ : ℝ) : 0 ≤ s ε τ ∧ s ε τ ≤ 1 := by
  have he := Real.exp_pos (ε / τ)
  refine ⟨by unfold s; positivity, ?_⟩
  rw [s, div_le_one (by positivity)]
  linarith

-- The fixed point for the estimate.
private noncomputable def πh₀ (ε τ : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then s ε τ else 1 - s ε τ)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (s_mem ε τ).1 (by linarith [(s_mem ε τ).2])]
    simp)

private theorem πh₀_apply (ε τ : ℝ) (b : Bool) :
    (πh₀ ε τ b).toReal = if b then s ε τ else 1 - s ε τ := by
  rw [πh₀, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(s_mem ε τ).2]
  · simp only [↓reduceIte]; exact (s_mem ε τ).1

-- The uniform policy is its own best response for the indifferent preference.
private theorem fixed_P₀ {τ : ℝ} (hτ : 0 < τ) : bestResponse P₀ μ₀ τ μ₀ = μ₀ := by
  have hpa : ∀ y, preferenceAgainst P₀ μ₀ y = 1 / 2 := fun y => by
    simp only [preferenceAgainst, P₀, ← Finset.sum_mul, sum_toReal_eq_one, one_mul]
  ext y
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  rw [(bestResponse_spec μ₀_ne_zero hτ μ₀).2.1 y]
  simp only [hpa, ← Finset.sum_mul, sum_toReal_eq_one, one_mul]
  rw [mul_div_assoc, div_self (Real.exp_pos _).ne', mul_one]

-- The policy giving `true` the probability `s` is its own best response for the estimate.
private theorem fixed_Ph₀ (ε : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    bestResponse (Ph₀ ε) μ₀ τ (πh₀ ε τ) = πh₀ ε τ := by
  have hpa : ∀ y, preferenceAgainst (Ph₀ ε) (πh₀ ε τ) y =
      1 / 2 + ε * ((if y then 1 else 0) - s ε τ) := fun y => by
    simp only [preferenceAgainst, Fintype.sum_bool, πh₀_apply, Ph₀]
    cases y <;> simp <;> ring
  have he : Real.exp ((1 / 2 + ε * (1 - s ε τ)) / τ) =
      Real.exp ((1 / 2 + ε * (0 - s ε τ)) / τ) * Real.exp (ε / τ) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hE := Real.exp_pos (ε / τ)
  have hF := Real.exp_pos ((1 / 2 + ε * (0 - s ε τ)) / τ)
  have key1 : ∀ F E : ℝ, 0 < F → 0 < E →
      1 / 2 * (F * E) / (1 / 2 * (F * E) + 1 / 2 * F) = E / (1 + E) := fun F E hF hE => by
    field_simp; ring
  have key2 : ∀ F E : ℝ, 0 < F → 0 < E →
      1 / 2 * F / (1 / 2 * (F * E) + 1 / 2 * F) = 1 - E / (1 + E) := fun F E hF hE => by
    field_simp; ring
  ext y
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  rw [(bestResponse_spec μ₀_ne_zero hτ (πh₀ ε τ)).2.1 y, Fintype.sum_bool]
  simp only [hpa, μ₀_apply, πh₀_apply]
  cases y
  · simp only [Bool.false_eq_true, ↓reduceIte, he]; exact key2 _ _ hF hE
  · simp only [↓reduceIte, he]; exact key1 _ _ hF hE

-- The estimate differs from the indifferent preference by at most `ε ≥ 0`.
private theorem close {ε : ℝ} (hε : 0 ≤ ε) : ∀ y y', |P₀ y y' - Ph₀ ε y y'| ≤ ε := by
  intro y y'
  cases y <;> cases y' <;> norm_num [P₀, Ph₀, abs_of_nonneg hε] <;> linarith

-- The 1-norm bound and the divergence bound.
example {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 0 < τ) :
    ∑ y, |(μ₀ y).toReal - (πh₀ ε τ y).toReal| ≤ ε / τ ∧
    (klDiv μ₀.toMeasure (πh₀ ε τ).toMeasure).toReal +
      (klDiv (πh₀ ε τ).toMeasure μ₀.toMeasure).toReal ≤ (ε / τ) ^ 2 := by
  obtain ⟨-, -, -, h1, h2⟩ := nash_estimated_close (fun _ _ => by norm_num [P₀]) hτ
    (close hε) (fixed_P₀ hτ) (fixed_Ph₀ ε hτ)
  exact ⟨h1, h2⟩

-- In the true game no policy gains more than `min (2ε, ε²/(2τ))` against the estimated policy.
example {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 0 < τ) (ρ : PMF Bool) :
    regularizedPreference P₀ μ₀ τ ρ (πh₀ ε τ) ≤ 1 / 2 + min (2 * ε) (ε ^ 2 / (2 * τ)) := by
  obtain ⟨h1, h2, h3, -⟩ := regularizedPreference_estimated_le (fun _ _ => by norm_num [P₀])
    μ₀_ne_zero hτ (close hε) (fixed_Ph₀ ε hτ)
  linarith [h1 ρ]

/-! ### An estimate that is not a preference, and a reference that is not positive -/

-- With a point mass as reference, it is a fixed point of the best-response map of every preference.
private theorem fixed_pure (Q : Bool → Bool → ℝ) (τ : ℝ) :
    bestResponse Q (PMF.pure true) τ (PMF.pure true) = PMF.pure true := by
  ext y
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  have h := KLRegularizedReward.optimalPolicy_toReal
    (fun q : Unit × Bool => preferenceAgainst Q (PMF.pure true) q.2)
    (fun _ => PMF.pure true) τ () y
  rw [show bestResponse Q (PMF.pure true) τ (PMF.pure true) = KLRegularizedReward.optimalPolicy
    (fun q : Unit × Bool => preferenceAgainst Q (PMF.pure true) q.2)
    (fun _ => PMF.pure true) τ () from rfl, h, KLRegularizedReward.partitionFunction,
    Fintype.sum_bool]
  have := Real.exp_pos (preferenceAgainst Q (PMF.pure true) true / τ)
  cases y <;> simp [PMF.pure_apply]

-- `P̂ ≡ 1` prefers every answer to every other one, and the bound still holds.
example {τ : ℝ} (hτ : 0 < τ) :
    ∑ y, |(PMF.pure true y).toReal - (PMF.pure true y).toReal| ≤ (1 / 2) / τ := by
  have hε : ∀ y y' : Bool, |P₀ y y' - (fun _ _ => (1 : ℝ)) y y'| ≤ 1 / 2 := fun y y' => by
    norm_num [P₀, abs_of_neg]
  exact (nash_estimated_close (fun _ _ => by norm_num [P₀]) hτ hε (fixed_pure P₀ τ)
    (fixed_pure _ τ)).2.2.2.1

/-! ### Without the penalty -/

-- For `ε = 3` the winners are the two point masses, at distance `2`.
example : (∀ π, Unregularized.IsVonNeumannWinner
      (fun y y' : Bool => 1 / 2 + 3 / 2 * ((if y then 1 else 0) - (if y' then 1 else 0))) π ↔
        π = PMF.pure true) ∧
    (∀ π, Unregularized.IsVonNeumannWinner
      (fun y y' : Bool => 1 / 2 - 3 / 2 * ((if y then 1 else 0) - (if y' then 1 else 0))) π ↔
        π = PMF.pure false) ∧
    ∑ y, |(PMF.pure true y).toReal - (PMF.pure false y).toReal| = 2 := by
  obtain ⟨-, h1, h2, h3⟩ := isVonNeumannWinner_jump (ε := 3) (by norm_num)
  exact ⟨h1, h2, h3⟩

-- For `0 < ε ≤ 1` both preferences take values in `[0, 1]`.
example {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (y y' : Bool) :
    0 ≤ 1 / 2 + ε / 2 * ((if y then 1 else 0) - (if y' then 1 else 0)) ∧
      1 / 2 + ε / 2 * ((if y then 1 else 0) - (if y' then 1 else 0)) ≤ 1 ∧
    0 ≤ 1 / 2 - ε / 2 * ((if y then 1 else 0) - (if y' then 1 else 0)) ∧
      1 / 2 - ε / 2 * ((if y then 1 else 0) - (if y' then 1 else 0)) ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases y <;> cases y' <;> norm_num <;> linarith

end CSLibExtTest.MachineLearning.PreferenceGames.EstimatedPreferences
