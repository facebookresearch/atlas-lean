/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.ArmsWithLimitedPlays

/-!
# Tests for arms that can be played only L times

For rewards $0$ and $1$ with probability $1/2$ each and $L = 2$, the rate is $\lambda = 2/3$: the
mean gain $(-c + 2(1 - c))/2$ vanishes at $c = 2/3$; every policy then earns on average at most
$2n/3$ in $n$ plays, among them the policy that always takes a new arm, and the threshold policy
at least $2n/3 - 1/3$. For $L = 1$ the rate is the mean $1/2$. For rewards uniform on $[0, 1]$ the
rate is $2/3$ for $L = 4$. No play earns nothing: the total of $0$ plays is $0$.
-/

@[expose] public section

namespace CSLibExtTest.MachineLearning.Bandit.ArmsWithLimitedPlays

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit.ArmsWithLimitedPlays
open scoped ENNReal

-- The law of a reward that is `0` or `1` with probability one half each.
@[nolint docBlame]
noncomputable def coin : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

-- The law of the coin is a probability measure.
@[nolint docBlame]
instance coin.instIsProbabilityMeasure : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

-- Every function is integrable for the coin.
@[nolint docBlame]
theorem integrable_coin (f : ℝ → ℝ) : Integrable f coin :=
  ((integrable_dirac eNorm_lt_top).smul_measure (by simp)).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure (by simp))

-- The mean of a function for the coin.
@[nolint docBlame]
theorem integral_coin (f : ℝ → ℝ) : ∫ x, f x ∂coin = (f 0 + f 1) / 2 := by
  rw [coin, integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]
  · simp
    ring
  · exact (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  · exact (integrable_dirac eNorm_lt_top).smul_measure (by simp)

/-- For rewards `0` and `1` with probability `1/2` each and `L = 2`, the rate is `2/3`. -/
theorem bestRate_coin_two : bestRate coin 2 = 2 / 3 := by
  refine (((bestRate_spec coin (integrable_coin id) (by norm_num : 1 ≤ 2)).2.1 (2 / 3)).1
    ?_).symm
  rw [integral_coin]
  norm_num [gain]

/-- For `L = 1` the rate of the coin is its mean `1/2`. -/
example : bestRate coin 1 = 1 / 2 := by
  rw [(bestRate_spec coin (integrable_coin id) le_rfl).2.2.2.2.2, integral_coin]
  norm_num

/-- Every policy earns on average at most `2n/3` in `n` plays of arms with rewards `0` and `1`,
each with probability `1/2`, played at most twice. -/
example (π : Policy) (n : ℕ) :
    ∫ μ, totalReward 2 π μ n ∂(Measure.infinitePi fun _ => coin) ≤ 2 / 3 * n := by
  have := integral_totalReward_le coin (integrable_coin id) (by norm_num : 1 ≤ 2) π n
  rwa [bestRate_coin_two] at this

-- The policy that never goes back to an old arm.
@[nolint docBlame]
def alwaysNew : Policy where
  choose t _ := t
  measurable_choose _ := measurable_const

/-- The policy that always takes a new arm also earns on average at most `2n/3`. -/
example (n : ℕ) :
    ∫ μ, totalReward 2 alwaysNew μ n ∂(Measure.infinitePi fun _ => coin) ≤ 2 / 3 * n := by
  have := integral_totalReward_le coin (integrable_coin id) (by norm_num : 1 ≤ 2) alwaysNew n
  rwa [bestRate_coin_two] at this

/-- The threshold policy at `2/3` earns on average at least `2n/3 - 1/3` in `n` plays of arms
with rewards `0` and `1`, each with probability `1/2`, played at most twice. -/
example (n : ℕ) :
    2 / 3 * n - 1 / 3 ≤
      ∫ μ, totalReward 2 (thresholdPolicy (2 / 3)) μ n ∂(Measure.infinitePi fun _ => coin) := by
  have h1 : ∀ᵐ x ∂coin, x ≤ 1 := by
    rw [ae_iff]
    simp [coin]
  have := (le_integral_totalReward_thresholdPolicy coin (integrable_coin id) h1
    (by norm_num : 1 ≤ 2) n).1
  rw [bestRate_coin_two] at this
  norm_num at this ⊢
  linarith

/-- For rewards uniform on `[0, 1]` and `L = 4` the rate is `2/3`. -/
example : bestRate (volume.restrict (Set.Icc (0 : ℝ) 1)) 4 = 2 / 3 := by
  rw [bestRate_uniform (by norm_num)]
  have : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]
  norm_num

/-- No play earns nothing: the total reward of `0` plays is `0`. -/
example (L : ℕ) (π : Policy) (μ : ℕ → ℝ) : totalReward L π μ 0 = 0 := by
  simp [totalReward]

end CSLibExtTest.MachineLearning.Bandit.ArmsWithLimitedPlays
