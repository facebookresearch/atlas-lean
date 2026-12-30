/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.AdamStepSizes
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Tests for the directions of Adam on one coordinate

* Scale: multiplying the gradients and `ε` by `2` changes no direction; the first direction for the
  gradient `-5` with `ε = 0` is `-1`; with `ε = 1/10` the first direction for the gradient `1/10`
  is `1/2`.
* Two steps with `β₁ = 9/10`: the gradients `1` then `-1` give the second direction `-1/19`; the
  constant gradient `3` gives `1`.
* The sharp bound: for `β₁ = 1/2`, `β₂ = 1/4`, `t = 2`, `g₁ = 2` and `g₂ = 1` the direction equals
  the bound `√10/3`; here `β₁² = β₂`, where the bound holds and the finite limit does not apply.
* The usual constants `β₁ = 9/10`, `β₂ = 999/1000`: the variance of the pure-noise direction tends
  to `1/19`; after a long silence the factor tends to `√10`; the largest absolute direction tends to
  `√(370/7)`, between `7.27` and `7.28`; after `t - 1` zero gradients, `t ≥ 1`, the direction for
  the gradient `-2` is minus the factor.
* Independent fair signs on a product space (`σ = 1`, `ρ = 0`): the second direction has mean `0`
  and variance `181/361`.

Unless otherwise specified, the direction examples use `ε = 0`, `β₁ = 9/10` and `β₂ = 999/1000`. The
scaling example allows arbitrary gradients and times; the random-sign example constructs the
probability law and proves its moments and its independence.
-/

open MeasureTheory ProbabilityTheory Filter Topology

open Cslib.MachineLearning.AdamStepSizes

namespace CSLibExtTest.MachineLearning.AdamStepSizes

/-! ### Scale -/

-- Multiplying the gradients and `ε` by `2` changes no direction.
example (g : ℕ → ℝ) (t : ℕ) :
    direction (9 / 10) (999 / 1000) (2 * (1 / 10)) (fun i ↦ 2 * g i) t =
      direction (9 / 10) (999 / 1000) (1 / 10) g t :=
  direction_mul _ _ _ g (by norm_num) t

-- The first direction with `ε = 0` is the sign of the gradient, here `-1` for the gradient `-5`.
example : direction (9 / 10) (999 / 1000) 0 (fun _ ↦ -5) 1 = -1 := by
  rw [(direction_one (by norm_num) (by norm_num) 0 _).1]
  norm_num

-- With `ε = 1/10` the first direction for the gradient `1/10` is `1/2`, not `1`.
example : direction (9 / 10) (999 / 1000) (1 / 10) (fun _ ↦ 1 / 10) 1 = 1 / 2 := by
  rw [(direction_one (by norm_num) (by norm_num) _ _).1]
  norm_num

/-! ### Two steps -/

-- The gradients `1` then `-1` (`σ = 1`, `β₁ = 9/10`): the second direction is `-1/19`.
example :
    direction (9 / 10) (999 / 1000) 0 (fun i ↦ if i = 2 then -1 else 1) 2 = -1 / 19 := by
  have h := (direction_of_abs_eq (β₁ := 9 / 10) (β₂ := 999 / 1000) (σ := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) one_pos (g := fun i ↦ if i = 2 then -1 else 1)
    (fun i _ ↦ by split_ifs <;> simp) (t := 2) (by norm_num)).2.1
  rw [h]
  simp [firstMoment]
  norm_num

-- A constant gradient `3`: the second direction is `1`.
example : direction (9 / 10) (999 / 1000) 0 (fun _ ↦ 3) 2 = 1 := by
  have h := (direction_of_abs_eq (β₁ := 9 / 10) (β₂ := 999 / 1000) (σ := 3)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (g := fun _ ↦ 3) (fun i _ ↦ by norm_num) (t := 2)
    (by norm_num)).2.1
  rw [h]
  simp [firstMoment]
  norm_num

-- The gradients `2` then `1` attain the sharp bound `√10/3` for `β₁ = 1/2`, `β₂ = 1/4`.
example : direction (1 / 2) (1 / 4) 0 (fun i ↦ if i = 1 then 2 else 1) 2 = Real.sqrt 10 / 3 ∧
    largestDirection (1 / 2) (1 / 4) 2 = Real.sqrt 10 / 3 := by
  have h2 : largestDirection (1 / 2) (1 / 4) 2 = Real.sqrt 10 / 3 := by
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h9, ← Real.sqrt_div' _ (by norm_num), largestDirection]
    congr 1
    norm_num [Finset.sum_range_succ]
  refine ⟨?_, h2⟩
  rw [← h2, ← (abs_direction_le (β₁ := 1 / 2) (β₂ := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ ↦ 0) (t := 2) (by norm_num)).2]
  norm_num [direction, firstMoment, secondMoment]

/-! ### Limits for the usual constants -/

-- Pure noise with `β₁ = 9/10`: the variance of the direction tends to `1/19`.
example : Tendsto (fun t : ℕ ↦ (1 - (0 : ℝ) ^ 2) * ((1 - 9 / 10) * (1 + (9 / 10) ^ t)) /
    ((1 + 9 / 10) * (1 - (9 / 10) ^ t))) atTop (𝓝 (1 / 19)) := by
  convert tendsto_noise_variance (β₁ := 9 / 10) (by norm_num) (by norm_num) 0 using 2
  norm_num

-- After a long silence the factor tends to `√10` for `β₁ = 9/10` and `β₂ = 999/1000`.
example : Tendsto (fun t : ℕ ↦ (1 - 9 / 10) / (1 - (9 / 10 : ℝ) ^ t) *
    Real.sqrt ((1 - (999 / 1000 : ℝ) ^ t) / (1 - 999 / 1000))) atTop (𝓝 (Real.sqrt 10)) := by
  convert tendsto_silence_factor (β₁ := 9 / 10) (β₂ := 999 / 1000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) using 2
  rw [show (1 : ℝ) - 9 / 10 = Real.sqrt ((1 / 10) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]; norm_num, ← Real.sqrt_div' _ (by norm_num)]
  norm_num

-- For the same constants the largest absolute direction tends to `√(370/7)`, between `7.27` and
-- `7.28`.
example : Tendsto (largestDirection (9 / 10) (999 / 1000)) atTop (𝓝 (Real.sqrt (370 / 7))) ∧
    (727 / 100 : ℝ) < Real.sqrt (370 / 7) ∧ Real.sqrt (370 / 7) < 728 / 100 := by
  refine ⟨?_, (Real.lt_sqrt (by norm_num)).2 (by norm_num),
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩
  convert tendsto_largestDirection (β₁ := 9 / 10) (β₂ := 999 / 1000) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2
  rw [show (1 : ℝ) - 9 / 10 = Real.sqrt ((1 / 10) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]; norm_num, ← Real.sqrt_div' _ (by norm_num)]
  norm_num

-- After `t - 1` zero gradients and the gradient `-2`, the direction is minus the factor.
example (t : ℕ) (ht : 1 ≤ t) :
    direction (9 / 10) (999 / 1000) 0 (fun i ↦ if i = t then -2 else 0) t =
      -((1 - 9 / 10) / (1 - (9 / 10) ^ t) *
        Real.sqrt ((1 - (999 / 1000 : ℝ) ^ t) / (1 - 999 / 1000))) := by
  rw [direction_after_silence (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht
    (fun i _ hi ↦ by simp [hi.ne])]
  simp

/-! ### Random signs -/

-- The fair law on `Bool`.
@[nolint docBlame]
private noncomputable abbrev fair : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

-- Independent fair signs.
@[nolint docBlame]
private noncomputable abbrev signs : Measure (ℕ → Bool) := Measure.infinitePi fun _ ↦ fair

-- The gradient `1` or `-1` with a fair sign.
@[nolint docBlame]
private noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1

-- Each sign has mean `0`.
private theorem integral_sgn (i : ℕ) : ∫ ω, sgn (ω i) ∂signs = 0 := by
  have h := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ fair) i
  change ∫ ω, sgn (Function.eval i ω) ∂signs = 0
  rw [← integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_countable sgn).aestronglyMeasurable, h.map_eq]
  have hS : MeasurableSet {b : Bool | b = true} := measurableSet_singleton true
  have hsgn : sgn = fun b ↦ 2 * {b : Bool | b = true}.indicator 1 b - 1 := by
    funext b
    cases b <;> simp [sgn]
    norm_num
  have hi : Integrable ({b : Bool | b = true}.indicator (1 : Bool → ℝ)) fair :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [hsgn, integral_sub (hi.const_mul 2) (integrable_const 1), integral_const_mul,
    integral_indicator_one hS, integral_const, probReal_univ, smul_eq_mul, mul_one, fair,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ hS rfl (by simp)]
  norm_num

-- Pure noise of size `1` with `β₁ = 9/10`: the second direction has mean `0` and variance
-- `181/361`.
example :
    ∫ ω, direction (9 / 10) (999 / 1000) 0 (fun i ↦ sgn (ω i)) 2 ∂signs = 0 ∧
      Var[fun ω ↦ direction (9 / 10) (999 / 1000) 0 (fun i ↦ sgn (ω i)) 2; signs] =
        181 / 361 := by
  have hind : iIndepFun (fun i (ω : ℕ → Bool) ↦ sgn (ω i)) signs :=
    iIndepFun_infinitePi (X := fun _ ↦ sgn) fun _ ↦ measurable_of_countable _
  have hmem : ∀ i, MemLp (fun ω : ℕ → Bool ↦ sgn (ω i)) 2 signs := fun i ↦
    MemLp.of_bound ((measurable_of_countable sgn).comp (measurable_pi_apply i)).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by cases ω i <;> simp [sgn])
  have h := integral_variance_direction (μ := signs) (β₁ := 9 / 10) (β₂ := 999 / 1000) (σ := 1)
    (ρ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
    (G := fun i ω ↦ sgn (ω i)) (fun i ↦ (measurable_of_countable sgn).comp (measurable_pi_apply i))
    (fun i ω _ ↦ by cases ω i <;> simp [sgn]) (fun i _ ↦ by rw [integral_sgn]; ring)
    (fun i j _ _ hij ↦ (hind.indepFun hij).covariance_eq_zero (hmem i) (hmem j)) (t := 2)
    (by norm_num)
  refine ⟨h.1, h.2.trans (by norm_num)⟩

end CSLibExtTest.MachineLearning.AdamStepSizes
