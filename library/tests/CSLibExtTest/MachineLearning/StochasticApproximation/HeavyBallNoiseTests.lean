/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.StochasticApproximation.HeavyBallNoise
import CSLibExt.Algorithms.Lean.Random.DDGTree
import MathlibExt.Analysis.Fourier.BooleanCube
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.NormNum

/-!
# Tests for the heavy ball method with orthogonal noises

The noises are the signs $\pm 1$ of independent fair coins, so $\sigma = 1$, the curvature is
$h = 1$ and both starts are $0$. Every hypothesis of the theorems is proved in the examples.

* The step and the momentum $1/2$: $m_2 = 1/4$, $m_3 = 1/2$ and $m_t \to 3/5$.
* The step $1/10$ and the momentum $1/2$: $m_t \to 3/29$.
* The effective step $1$: the limit formula gives $3/5$ at the momentum $1/2$, less than its value
  at the momentum $0$, and it tends to $1/2$ as the momentum tends to $1$ from below.
* The effective step $2$: the interval of momenta is $(0, 1)$, which does not contain $0$, and the
  step $1$ with the momentum $1/2$ gives $m_t \to 3/2$.
* For the momentum $1/2$, the ratio of the limits with and without momentum tends to $1$ for small
  effective steps.
-/

namespace Cslib.MachineLearning.StochasticApproximation.HeavyBallNoise

open MeasureTheory ProbabilityTheory Filter Topology

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

-- The law of independent fair coins.
private noncomputable abbrev coins : Measure (ℕ → Bool) :=
  Cslib.Algorithms.Lean.Sampling.DDGTree.coinStream half

-- The sign of the coin of round `t`.
private noncomputable def sign (t : ℕ) (ω : ℕ → Bool) : ℝ := BooleanCube.cubeVal (ω t)

-- The run from the starts `0` and `0` with the step `η`, the momentum `β` and the curvature `1`.
private noncomputable def run (η β : ℝ) : ℕ → (ℕ → Bool) → ℝ
  | 0 => fun _ => 0
  | 1 => fun _ => 0
  | t + 2 => fun ω => run η β (t + 1) ω - η * (1 * run η β (t + 1) ω + sign t ω) +
      β * (run η β (t + 1) ω - run η β t ω)

private lemma measurable_sign (t : ℕ) : Measurable (sign t) :=
  (measurable_of_finite BooleanCube.cubeVal).comp (measurable_pi_apply t)

private lemma integral_sign (t : ℕ) : ∫ ω, sign t ω ∂coins = 0 := by
  have h1 : ∫ ω, sign t ω ∂coins =
      ∫ b, BooleanCube.cubeVal b ∂(bernoulliMeasure true false half) := by
    rw [show coins = Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false half) from rfl,
      ← Measure.infinitePi_map_eval (fun _ : ℕ => bernoulliMeasure true false half) t,
      integral_map (measurable_pi_apply t).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable,
      Measure.infinitePi_map_eval]
    rfl
  rw [h1, integral_bernoulliMeasure]
  norm_num [half]

private lemma integral_sign_mul (s t : ℕ) (hst : s ≠ t) :
    ∫ ω, sign s ω * sign t ω ∂coins = 0 := by
  have hind : iIndepFun (fun k ω => BooleanCube.cubeVal (ω k)) coins :=
    iIndepFun_infinitePi (fun _ => measurable_of_finite _)
  have h := (hind.indepFun hst).integral_mul_eq_mul_integral
    (measurable_sign s).aestronglyMeasurable (measurable_sign t).aestronglyMeasurable
  have hs := integral_sign s
  simp only [sign] at hs ⊢
  rw [show (fun ω : ℕ → Bool => BooleanCube.cubeVal (ω s) * BooleanCube.cubeVal (ω t)) =
    (fun ω => BooleanCube.cubeVal (ω s)) * (fun ω => BooleanCube.cubeVal (ω t)) from rfl, h, hs,
    zero_mul]

private lemma memLp_sign (t : ℕ) : MemLp (sign t) 2 coins := by
  refine MemLp.of_bound (measurable_sign t).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  simp only [sign]
  cases ω t <;> simp

-- Coins with signs as noises give a run with `σ = 1`.
private lemma isNoisyHeavyBallRun_sign (η β : ℝ) :
    IsNoisyHeavyBallRun coins η β 1 1 (run η β) sign where
  step _ _ := rfl
  memLp_zero := memLp_const 0
  memLp_one := memLp_const 0
  memLp_noise := memLp_sign
  orthogonal := integral_sign_mul
  second_moment t := by
    have : ∀ ω, sign t ω ^ 2 = 1 := fun ω => by
      simp only [sign, sq, BooleanCube.cubeVal_mul_self]
    simp [this]
  zero_orthogonal _ := by simp [run]
  one_orthogonal _ := by simp [run]

example : ∫ ω, run (1 / 2) (1 / 2) 2 ω ^ 2 ∂coins = 1 / 4 ∧
    ∫ ω, run (1 / 2) (1 / 2) 3 ω ^ 2 ∂coins = 1 / 2 := by
  have h0 := moment_recursion (isNoisyHeavyBallRun_sign (1 / 2) (1 / 2)) 0
  have h1 := moment_recursion (isNoisyHeavyBallRun_sign (1 / 2) (1 / 2)) 1
  have hm0 : ∫ ω, run (1 / 2) (1 / 2) 0 ω ^ 2 ∂coins = 0 := by simp [run]
  have hm1 : ∫ ω, run (1 / 2) (1 / 2) 1 ω ^ 2 ∂coins = 0 := by simp [run]
  have hc0 : ∫ ω, run (1 / 2) (1 / 2) 1 ω * run (1 / 2) (1 / 2) 0 ω ∂coins = 0 := by simp [run]
  simp only [hm0, hm1, hc0] at h0
  have hm2 : ∫ ω, run (1 / 2) (1 / 2) 2 ω ^ 2 ∂coins = 1 / 4 := by
    rw [h0.1]
    norm_num
  have hc1 : ∫ ω, run (1 / 2) (1 / 2) 2 ω * run (1 / 2) (1 / 2) 1 ω ∂coins = 0 := by
    rw [h0.2]
    norm_num
  refine ⟨hm2, ?_⟩
  rw [h1.1, hm2, hm1, hc1]
  norm_num

example : Tendsto (fun t => ∫ ω, run (1 / 2) (1 / 2) t ω ^ 2 ∂coins) atTop (𝓝 (3 / 5)) := by
  have h := second_moment_limit (isNoisyHeavyBallRun_sign (1 / 2) (1 / 2))
    (by rw [abs_lt]; constructor <;> norm_num) (by norm_num) (by norm_num)
  convert h using 2
  norm_num

example : Tendsto (fun t => ∫ ω, run (1 / 10) (1 / 2) t ω ^ 2 ∂coins) atTop (𝓝 (3 / 29)) := by
  have h := second_moment_limit (isNoisyHeavyBallRun_sign (1 / 10) (1 / 2))
    (by rw [abs_lt]; constructor <;> norm_num) (by norm_num) (by norm_num)
  convert h using 2
  norm_num

-- The effective step `1`.
example : (1 + 1 / 2 : ℝ) * 1 * 1 ^ 2 / (1 * (2 * (1 + 1 / 2) - 1 * (1 - 1 / 2) * 1)) <
      (1 + 0) * 1 * 1 ^ 2 / (1 * (2 * (1 + 0) - 1 * (1 - 0) * 1)) ∧
    Tendsto (fun β : ℝ => (1 + β) * 1 * 1 ^ 2 / (1 * (2 * (1 + β) - 1 * (1 - β) * 1))) (𝓝[<] 1)
      (𝓝 (1 / 2)) := by
  obtain ⟨hS, -, hanti, hlim, h0⟩ := fixed_effective_step (μ := coins) (γ := 1) (h := 1)
    (σ := 1) one_pos one_pos one_ne_zero
  refine ⟨hanti (h0 (by norm_num)).1
    ((hS (1 / 2)).2 ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) (by norm_num), ?_⟩
  convert hlim using 2
  norm_num

-- The effective step `2`: plain steps are not allowed, the momentum `1/2` is.
example : (0 : ℝ) ∉ Set.Ioo ((2 * 1 - 2) / (2 * 1 + 2)) 1 ∧
    Tendsto (fun t => ∫ ω, run 1 (1 / 2) t ω ^ 2 ∂coins) atTop (𝓝 (3 / 2)) := by
  obtain ⟨hS, hrun, -⟩ := fixed_effective_step (μ := coins) (γ := 2) (h := 1) (σ := 1)
    two_pos one_pos one_ne_zero
  refine ⟨by norm_num, ?_⟩
  have h := hrun (1 / 2) ((hS (1 / 2)).2 ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (run 1 (1 / 2)) sign (by convert isNoisyHeavyBallRun_sign 1 (1 / 2) using 2; norm_num)
  convert h using 2
  norm_num

-- Small effective steps with the momentum `1/2`.
example : Tendsto (fun γ : ℝ => (1 + 1 / 2) * γ * 1 ^ 2 /
    (1 * (2 * (1 + 1 / 2) - γ * (1 - 1 / 2) * 1)) / (γ * 1 ^ 2 / (1 * (2 - γ * 1))))
    (𝓝[>] 0) (𝓝 1) :=
  (small_steps (μ := coins) (β := 1 / 2) (h := 1) (σ := 1)
    (by rw [abs_lt]; constructor <;> norm_num) one_pos one_ne_zero).2.1

end Cslib.MachineLearning.StochasticApproximation.HeavyBallNoise
