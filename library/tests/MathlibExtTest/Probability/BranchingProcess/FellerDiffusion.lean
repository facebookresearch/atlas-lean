/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.FellerDiffusion

/-!
# Tests for the transition semigroup of Feller's branching diffusion

The growth function in the critical and supercritical cases, the Laplace transform of the
kernel of the branching mechanism `(c / 2) u² - u` used for the self-similar solutions of the
nested Kingman coalescent, absorption at `0`, the pointwise generator on constants and on
exponentials, the membership of `e^{-u ·}` in the class `𝓔_A` of Lambert and Schertzer, the
derivatives of the Laplace exponent, the extinction probability in the critical case, and the
first moment against `e^{-u y}`.
-/

@[expose] public section

open MeasureTheory Real
open scoped NNReal

namespace MathlibExtTest.Probability.FellerBranchingDiffusion

open MathlibExt.Probability.FellerBranchingDiffusion

/-- Critical case: `g_t = t`. -/
example (t : ℝ) : growth 0 t = t := by simp [growth]

/-- Growth rate `1`: `g_t = e^t - 1`. -/
example (t : ℝ) : growth 1 t = exp t - 1 := by simp [growth]

/-- For the branching mechanism `(c / 2) u² - u`,
`E_x[e^{-Z_t}] = exp (-x e^t / (1 + (c / 2) (e^t - 1)))`. -/
example (c : ℝ) (hc : 0 < c) (t : ℝ) (ht : 0 ≤ t) (x : ℝ≥0) :
    ∫ y, exp (-(1 * y)) ∂(transitionKernel (c / 2) 1 t x) =
      exp (-(x * (exp t / (1 + c / 2 * (exp t - 1))))) := by
  rw [integral_exp_neg_mul_transitionKernel (by positivity) ht x zero_le_one]
  simp [laplaceExponent, growth]

/-- `0` is absorbing: from `x = 0`, `E_0[e^{-u Z_t}] = 1` for every `u ≥ 0`. -/
example (b r t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) (u : ℝ) (hu : 0 ≤ u) :
    ∫ y, exp (-(u * y)) ∂(transitionKernel b r t 0) = 1 := by
  rw [integral_exp_neg_mul_transitionKernel hb ht 0 hu]
  simp

/-- At time `0` the kernel is `δ_x`. -/
example (b r : ℝ) (x : ℝ≥0) : transitionKernel b r 0 x = Measure.dirac x := by
  simp [transitionKernel]

/-- Each `κ_t(x)` is a probability measure. -/
example (c : ℝ) (hc : 0 < c) (t : ℝ) (x : ℝ≥0) :
    IsProbabilityMeasure (transitionKernel (c / 2) 1 t x) :=
  isProbabilityMeasure_transitionKernel (by positivity) 1 t x

/-- Constants are fixed by the semigroup: `A 2 = 0`, with no condition on the constant. -/
example (b r : ℝ) (hb : 0 < b) : HasPointwiseGenerator b r (fun _ => 2) fun _ => 0 :=
  hasPointwiseGenerator_const hb r 2

/-- For the branching mechanism `(c / 2) u² - u`,
`A e^{-2 ·}(x) = x ((c / 2) 2² - 2) e^{-2x} = (2c - 2) x e^{-2x}`. -/
example (c : ℝ) (hc : 0 < c) :
    HasPointwiseGenerator (c / 2) 1 (fun y => exp (-(2 * y)))
      fun x => (2 * c - 2) * x * exp (-(2 * x)) := by
  have h := hasPointwiseGenerator_exp_neg_mul (r := 1) (half_pos hc) (zero_le_two : (0 : ℝ) ≤ 2)
  convert h using 2 with x
  ring

/-- `e^{-u ·}` (`u > 0`) lies in Lambert and Schertzer's class `𝓔_A`: it is continuous with values
in `[0, 1]`, and its generator `x ψ(u) e^{-u x}` is continuous and bounded on `(0, ∞)`, as
`x e^{-u x} ≤ 1 / u`. -/
example (b r : ℝ) (hb : 0 < b) (u : ℝ) (hu : 0 < u) :
    Continuous (fun y : ℝ≥0 => exp (-(u * y))) ∧
      (∀ y : ℝ≥0, exp (-(u * y)) ∈ Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn (fun x : ℝ≥0 => x * (b * u ^ 2 - r * u) * exp (-(u * x))) (Set.Ioi 0) ∧
      (∃ C, ∀ x : ℝ≥0, 0 < x → |x * (b * u ^ 2 - r * u) * exp (-(u * x))| ≤ C) ∧
      HasPointwiseGenerator b r (fun y => exp (-(u * y)))
        fun x => x * (b * u ^ 2 - r * u) * exp (-(u * x)) := by
  refine ⟨by fun_prop, fun y => ⟨(exp_pos _).le, ?_⟩, by fun_prop, ?_,
    hasPointwiseGenerator_exp_neg_mul hb hu.le⟩
  · exact exp_le_one_iff.mpr (by have : (0 : ℝ) ≤ y := y.2; nlinarith)
  · refine ⟨|b * u ^ 2 - r * u| / u, fun x _ => ?_⟩
    have hx : (0 : ℝ) ≤ x := x.2
    have hxe : (x : ℝ) * exp (-(u * x)) ≤ 1 / u := by
      have h1 : u * x ≤ exp (u * x) := by linarith [add_one_le_exp (u * (x : ℝ))]
      have h2 : exp (-(u * x)) * exp (u * x) = 1 := by rw [← exp_add]; simp
      rw [le_div_iff₀ hu]
      calc (x : ℝ) * exp (-(u * x)) * u = exp (-(u * x)) * (u * x) := by ring
        _ ≤ exp (-(u * x)) * exp (u * x) := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
        _ = 1 := h2
    rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_pos (exp_pos _), div_eq_mul_one_div]
    calc (x : ℝ) * |b * u ^ 2 - r * u| * exp (-(u * x))
        = |b * u ^ 2 - r * u| * ((x : ℝ) * exp (-(u * x))) := by ring
      _ ≤ |b * u ^ 2 - r * u| * (1 / u) := mul_le_mul_of_nonneg_left hxe (abs_nonneg _)

/-- For every `b`, `r` and `u`, at `t = 0` the derivative in `t` of the Laplace exponent is
`r u - b u²`, as both `hasDerivAt_laplaceExponent_left` and `hasDerivAt_laplaceExponent_zero`
give. -/
example (b r u : ℝ) :
    u * exp (r * 0) * (r - b * u) / (1 + b * u * growth r 0) ^ 2 = r * u - b * u ^ 2 :=
  (hasDerivAt_laplaceExponent_left b r 0 u (by simp)).unique
    (hasDerivAt_laplaceExponent_zero b r u)

/-- For every `b`, `r` and `u`, at `t = 0` the derivative in `u` of the Laplace exponent that
`hasDerivAt_laplaceExponent_right` gives is `1`, the derivative of `v_0(u) = u`
(`laplaceExponent_zero`). -/
example (b r u : ℝ) : exp (r * 0) / (1 + b * u * growth r 0) ^ 2 = 1 := by
  have h : HasDerivAt (fun u => laplaceExponent b r 0 u) 1 u := by
    simpa using hasDerivAt_id' u
  exact (hasDerivAt_laplaceExponent_right b r 0 u (by simp)).unique h

/-- Critical case `r = 0`, with `b = 1/2`: for every `t > 0` and `x ≥ 0`, the extinction probability
by time `t` from `x` is `e^{-2 x / t}`. -/
example (t : ℝ) (ht : 0 < t) (x : ℝ≥0) :
    transitionKernel (1 / 2) 0 t x {0} = ENNReal.ofReal (exp (-(2 / t * x))) := by
  rw [transitionKernel_singleton_zero (by norm_num) ht x]
  congr 4
  simp only [clusterMean, growth, ↓reduceIte, zero_mul, exp_zero]
  field_simp

/-- For `b > 0`, every `r`, `t ≥ 0` and `u > 0`, the first moment against `e^{-u y}` from `x = 0`
is `0`. -/
example (b r t u : ℝ) (hb : 0 < b) (ht : 0 ≤ t) (hu : 0 < u) :
    ∫ y, (y : ℝ) * exp (-(u * y)) ∂(transitionKernel b r t 0) = 0 := by
  rw [integral_mul_exp_neg_mul_transitionKernel hb ht 0 hu]
  simp

/-- Critical case `r = 0`: for `b > 0`, `t ≥ 0`, `u > 0` and `x ≥ 0`,
`∫ y e^{-u y} κ_t(x)(dy) = x e^{-x u / (1 + b u t)} / (1 + b u t)²`. -/
example (b t u : ℝ) (hb : 0 < b) (ht : 0 ≤ t) (hu : 0 < u) (x : ℝ≥0) :
    ∫ y, (y : ℝ) * exp (-(u * y)) ∂(transitionKernel b 0 t x) =
      x / (1 + b * u * t) ^ 2 * exp (-(x * (u / (1 + b * u * t)))) := by
  rw [integral_mul_exp_neg_mul_transitionKernel hb ht x hu]
  simp only [laplaceExponent, growth, ↓reduceIte, zero_mul, exp_zero, mul_one]
  ring

end MathlibExtTest.Probability.FellerBranchingDiffusion
