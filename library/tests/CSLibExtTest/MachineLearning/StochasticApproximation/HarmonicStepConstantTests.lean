/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.StochasticApproximation.HarmonicStepConstant
import CSLibExt.Algorithms.Lean.Random.DDGTree
import MathlibExt.Analysis.Fourier.BooleanCube
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.NormNum

/-!
# Tests for steps $a/(t+1)$ with orthogonal noises

The noises are the signs $\pm 1$ of independent fair coins, so $\sigma = 1$, or zero noises, so
$\sigma = 0$; the curvature is $h = 1$. Every hypothesis of the theorems is proved in the examples,
except $t \ge 1$, which two examples state as an assumption.

* Steps $1/(2(t+1))$ from $2$: $m_1 = (1/2)^2 \cdot 4 + 1/4 = 5/4$.
* Steps $1/(t+1)$ ($ah = 1$) from $5$: $m_t = 1/t$ for every $t \ge 1$ (assumed), and
  $m_3 = 1/3$.
* Steps $2/(t+1)$ ($2ah = 4 > 1$) from $5$: $t m_t \to 4/3$, above $\sigma^2/h^2 = 1$.
* Steps $1/(2(t+1))$ ($2ah = 1$) from $5$: $t m_t \ge \frac14 \sum_{k<t} \frac{1}{k+1}$ for every
  $t$, and $t m_t \to \infty$.
* Zero noises and steps $1/(t+1)$ from $5$: $m_t = 0$ for every $t \ge 1$ (assumed).
-/

namespace Cslib.MachineLearning.StochasticApproximation.HarmonicStepConstant

open MeasureTheory ProbabilityTheory Filter Topology Finset

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

-- The law of independent fair coins.
private noncomputable abbrev coins : Measure (ℕ → Bool) :=
  Cslib.Algorithms.Lean.Sampling.DDGTree.coinStream half

-- The sign of the coin of round `t`.
private noncomputable def sign (t : ℕ) (ω : ℕ → Bool) : ℝ := BooleanCube.cubeVal (ω t)

-- The run from `x₀` with the steps `a/(t+1)` on `(h/2) x²` and the noises `ε`.
private noncomputable def run (a h x₀ : ℝ) (ε : ℕ → (ℕ → Bool) → ℝ) :
    ℕ → (ℕ → Bool) → ℝ
  | 0 => fun _ => x₀
  | t + 1 => fun ω => run a h x₀ ε t ω - a / ((t : ℝ) + 1) * (h * run a h x₀ ε t ω + ε t ω)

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

-- Coins with signs as noises give a run with `σ = 1`, from every start.
private lemma isNoisyHarmonicRun_sign (a h x₀ : ℝ) :
    IsNoisyHarmonicRun coins a h 1 (run a h x₀ sign) sign where
  step _ _ := rfl
  memLp_start := memLp_const x₀
  memLp_noise := memLp_sign
  orthogonal := integral_sign_mul
  second_moment t := by
    have : ∀ ω, sign t ω ^ 2 = 1 := fun ω => by
      simp only [sign, sq, BooleanCube.cubeVal_mul_self]
    simp [this]
  start_orthogonal t := by
    change ∫ ω, x₀ * sign t ω ∂coins = 0
    rw [integral_const_mul, integral_sign, mul_zero]

-- Zero noises give a run with `σ = 0`.
private lemma isNoisyHarmonicRun_zero (a h x₀ : ℝ) :
    IsNoisyHarmonicRun coins a h 0 (run a h x₀ fun _ _ => 0) fun _ _ => 0 where
  step _ _ := rfl
  memLp_start := memLp_const x₀
  memLp_noise _ := memLp_const 0
  orthogonal _ _ _ := by simp
  second_moment _ := by simp
  start_orthogonal _ := by simp

example : ∫ ω, run (1 / 2) 1 2 sign 1 ω ^ 2 ∂coins = 5 / 4 := by
  have h := second_moment_step (isNoisyHarmonicRun_sign (1 / 2) 1 2) 0
  have h0 : ∫ ω, run (1 / 2) 1 2 sign 0 ω ^ 2 ∂coins = 4 := by
    simp [run]
    norm_num
  rw [h, h0]
  norm_num

example (t : ℕ) (ht : 1 ≤ t) : ∫ ω, run 1 1 5 sign t ω ^ 2 ∂coins = 1 / t := by
  rw [second_moment_best_step (isNoisyHarmonicRun_sign 1 1 5) (by norm_num) t ht]
  norm_num

example : ∫ ω, run 1 1 5 sign 3 ω ^ 2 ∂coins = 1 / 3 := by
  rw [second_moment_best_step (isNoisyHarmonicRun_sign 1 1 5) (by norm_num) 3 (by norm_num)]
  norm_num

example : Tendsto (fun t : ℕ => (t : ℝ) * ∫ ω, run 2 1 5 sign t ω ^ 2 ∂coins) atTop
    (𝓝 (4 / 3)) ∧ (1 : ℝ) < 4 / 3 := by
  obtain ⟨h1, -⟩ := second_moment_limit (isNoisyHarmonicRun_sign 2 1 5) (by norm_num)
  refine ⟨?_, by norm_num⟩
  convert h1 using 2
  norm_num

example : (∀ t : ℕ, (1 / 4 : ℝ) * ∑ k ∈ range t, 1 / ((k : ℝ) + 1) ≤
      t * ∫ ω, run (1 / 2) 1 5 sign t ω ^ 2 ∂coins) ∧
    Tendsto (fun t : ℕ => (t : ℝ) * ∫ ω, run (1 / 2) 1 5 sign t ω ^ 2 ∂coins) atTop atTop := by
  obtain ⟨h1, h2⟩ := second_moment_lower_bound (isNoisyHarmonicRun_sign (1 / 2) 1 5)
    (by norm_num)
  refine ⟨fun t => ?_, h2 (by norm_num) one_ne_zero⟩
  have := h1 t
  norm_num at this ⊢
  linarith

example (t : ℕ) (ht : 1 ≤ t) : ∫ ω, run 1 1 5 (fun _ _ => 0) t ω ^ 2 ∂coins = 0 := by
  rw [second_moment_best_step (isNoisyHarmonicRun_zero 1 1 5) (by norm_num) t ht]
  simp

end Cslib.MachineLearning.StochasticApproximation.HarmonicStepConstant
