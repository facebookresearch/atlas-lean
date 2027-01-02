/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.StoppingWhenTheIntervalIsClear
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.Complex.ExponentialBounds
public import MathlibExt.Probability.Statistics.Sequential.PairedGaussianContrast

/-!
# Tests for stopping when the interval is clear

* `δ = 1/20` and `n = 1`: the width is larger than `1`, so the event at `n = 1` is empty for
  values in `[0, 1]`.
* The deterministic lemma with `r_n = 1/n`, mean `1`, reference `0` and averages `1 + 1/(2n)`.
* The explicit bound with `δ = 1`, `g = 1` and `n = 32`: `2 r_32 ≤ 1`.
* Fair coins with values `0` and `1` (the product of uniform laws on two sides), `δ = 1/20` and
  the reference `1/4`: with probability at least `19/20` every time the rule may stop it says that
  the mean lies above `1/4`, it stops, and it stops at the latest at every `n` with
  `n g² ≥ 8 log(16/(g² √δ))`, `g = 1/4`.
* Normal mixture intervals for the standardized paired contrasts of independent normal pairs plus
  `3`, `ρ = 1`, `α = 1/20` and the reference `0`: with probability at least `19/20` the rule says
  that the mean lies above `0` and stops.
-/

open Finset Filter MeasureTheory ProbabilityTheory Real

open MathlibExt.Probability.Statistics.Sequential.StoppingWhenTheIntervalIsClear

namespace MathlibExtTest.Probability.Statistics.Sequential.StoppingWhenTheIntervalIsClear

/-! ### Fair coins -/

-- The sign `±1` of a fair coin.
@[nolint docBlame]
private def sgn (b : Bool) : ℝ := if b then 1 else -1

-- The uniform law on the two sides of a coin.
private noncomputable def coin : Measure Bool :=
  (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)

-- The uniform law on the two sides of a coin is a probability measure.
private instance isProbabilityMeasure_coin : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

-- The law of independent fair coins.
private noncomputable abbrev coins : Measure (ℕ → Bool) := Measure.infinitePi fun _ ↦ coin

-- The mean of a function of one coin.
private theorem integral_coin (g : Bool → ℝ) : ∫ b, g b ∂coin = (g true + g false) / 2 := by
  rw [coin, integral_smul_measure, integral_add_measure (Integrable.of_finite)
    (Integrable.of_finite), integral_dirac, integral_dirac]
  simp
  ring

-- The mean of a function of the coordinate `i`.
private theorem integral_coins (g : Bool → ℝ) (i : ℕ) :
    ∫ ω, g (ω i) ∂coins = (g true + g false) / 2 := by
  rw [← integral_coin g, ← Measure.infinitePi_map_eval (fun _ ↦ coin) i,
    integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]

/-! ### The width at `n = 1` -/

-- For `δ = 1/20` the width at `n = 1` exceeds `1`, so two values in `[0, 1]` are always closer.
example : 1 < width (1 / 20) 1 ∧
    ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → |x - y| < width (1 / 20) 1 := by
  have h80 : (2 : ℝ) < log 80 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h := Real.exp_one_lt_three
    have : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith [Real.exp_pos 1]
  have hw : 1 < width (1 / 20) 1 := by
    rw [width, Real.lt_sqrt (by norm_num)]
    norm_num
    linarith
  refine ⟨hw, fun x y hx hy ↦ ?_⟩
  have : |x - y| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  linarith

/-! ### The deterministic lemma -/

-- With `r_n = 1/n`, mean `1`, reference `0` and averages `1 + 1/(2n)`: at `n = 1` the rule may
-- stop and says that the mean lies above `0`, and at `n = 2`, where `2 r_2 ≤ 1`, it stops.
example :
    ((1 : ℝ) / 1 ≤ |(1 + 1 / (2 * 1)) - 0| → ((0 : ℝ) < 1 + 1 / (2 * 1) ↔ (0 : ℝ) < 1)) ∧
      (2 * ((1 : ℝ) / 2) ≤ |(1 : ℝ) - 0| → (1 : ℝ) / 2 ≤ |(1 + 1 / (2 * 2)) - 0|) := by
  have h : ∀ n : ℕ, 1 ≤ n → |(1 + 1 / (2 * (n : ℝ))) - 1| < 1 / (n : ℝ) := fun n hn ↦ by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    rw [div_lt_div_iff₀ (by positivity) hn']
    linarith
  have h1 := (decides_of_forall_abs_sub_lt (m := fun n : ℕ ↦ 1 + 1 / (2 * (n : ℝ)))
    (r := fun n : ℕ ↦ 1 / (n : ℝ)) (ν := 0) h 1 le_rfl).1
  have h2 := (decides_of_forall_abs_sub_lt (m := fun n : ℕ ↦ 1 + 1 / (2 * (n : ℝ)))
    (r := fun n : ℕ ↦ 1 / (n : ℝ)) (ν := 0) h 2 (by norm_num)).2
  norm_num at h1 h2 ⊢

/-! ### The explicit bound -/

-- For `δ = 1` and the gap `g = 1`, the time `n = 32` satisfies `n g² ≥ 8 log 16`, so `2 r_32 ≤ 1`.
example : 2 * width 1 32 ≤ 1 := by
  refine two_mul_width_le one_pos one_pos (by norm_num) ?_
  have h4 : log 16 < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 : (2 : ℝ) < exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
    have h2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    exact h2
  norm_num
  linarith

/-! ### The stopping rule on a fair coin -/

-- For a fair coin with values `0` and `1`, `δ = 1/20` and the reference `1/4` (gap `g = 1/4`):
-- with probability at least `19/20`, every time the rule may stop it says that the mean lies above
-- `1/4`, it stops, and it stops at the latest at every `n` with `n g² ≥ 8 log(16/(g² √δ))`.
example : 1 - 1 / 20 ≤ coins.real {ω | (∀ n, 1 ≤ n →
      (width (1 / 20) n ≤ |(∑ i ∈ range n, (1 + sgn (ω i)) / 2) / n - 1 / 4| →
        ((1 : ℝ) / 4 < (∑ i ∈ range n, (1 + sgn (ω i)) / 2) / n ↔ (1 : ℝ) / 4 < 1 / 2)) ∧
      (2 * width (1 / 20) n ≤ |(1 : ℝ) / 2 - 1 / 4| →
        width (1 / 20) n ≤ |(∑ i ∈ range n, (1 + sgn (ω i)) / 2) / n - 1 / 4|)) ∧
      ((1 : ℝ) / 2 ≠ 1 / 4 → (∃ n, 1 ≤ n ∧
        width (1 / 20) n ≤ |(∑ i ∈ range n, (1 + sgn (ω i)) / 2) / n - 1 / 4|) ∧
        ∀ n : ℕ, 1 ≤ n →
          8 * log (16 / (|(1 : ℝ) / 2 - 1 / 4| ^ 2 * √(1 / 20))) ≤ n * |(1 : ℝ) / 2 - 1 / 4| ^ 2 →
          width (1 / 20) n ≤ |(∑ i ∈ range n, (1 + sgn (ω i)) / 2) / n - 1 / 4|) ∧
      ((1 : ℝ) / 2 = 1 / 4 → ∀ n, 1 ≤ n →
        |(∑ i ∈ range n, (1 + sgn (ω i)) / 2) / n - 1 / 4| < width (1 / 20) n)} := by
  have hind : iIndepFun (fun i (ω : ℕ → Bool) ↦ (1 + sgn (ω i)) / 2) coins :=
    iIndepFun_infinitePi (X := fun _ b ↦ (1 + sgn b) / 2) fun _ ↦ by fun_prop
  refine le_measureReal_stopping_rule hind
    (fun i ↦ ((measurable_of_finite fun b : Bool ↦ (1 + sgn b) / 2).comp
      (measurable_pi_apply i)).aemeasurable)
    (fun i ↦ ae_of_all _ fun ω ↦ ?_) (fun i ↦ ?_) (by norm_num) (1 / 4)
  · cases ω i <;> norm_num [sgn]
  · rw [integral_coins (fun b ↦ (1 + sgn b) / 2)]
    norm_num [sgn]

/-! ### The rule with normal mixture intervals -/

-- For the standardized paired contrasts of independent normal pairs plus `3`, whose centred
-- increments are conditionally `1`-sub-Gaussian, with `ρ = 1`, `α = 1/20` and the reference `0`:
-- with probability at least `19/20` the rule says that the mean lies above `0` and stops.
example (m : ℝ) :
    1 - 1 / 20 ≤ (pairedGaussianNullLaw m 1).real {ω | (∀ n, 1 ≤ n →
      (0 : ℝ) ∉ normalMixtureInterval 1 (1 / 20)
        (fun i ↦ standardizedPairedContrast 1 i ω + 3) n →
      ((0 : ℝ) < (∑ i ∈ range n, (standardizedPairedContrast 1 (i + 1) ω + 3)) / n ↔
        (0 : ℝ) < 3)) ∧
      ((3 : ℝ) ≠ 0 → ∃ n, 1 ≤ n ∧ (0 : ℝ) ∉ normalMixtureInterval 1 (1 / 20)
        (fun i ↦ standardizedPairedContrast 1 i ω + 3) n) ∧
      ((3 : ℝ) = 0 → ∀ n, 1 ≤ n → (0 : ℝ) ∈ normalMixtureInterval 1 (1 / 20)
        (fun i ↦ standardizedPairedContrast 1 i ω + 3) n)} :=
  le_measureReal_stopping_rule_normalMixture
    (Y := fun i ω ↦ standardizedPairedContrast 1 i ω + 3) 3
    ((stronglyAdapted_standardizedPairedContrast 1).add (stronglyAdapted_const _ (3 : ℝ)))
    (fun i ↦ by
      simpa only [add_sub_cancel_right] using
        hasCondSubgaussianMGF_standardizedPairedContrast m 1 i)
    one_pos (by norm_num) 0

end MathlibExtTest.Probability.Statistics.Sequential.StoppingWhenTheIntervalIsClear
