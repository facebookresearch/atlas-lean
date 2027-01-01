/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.TimeSeries.ExponentialAverageOfIterates
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for the exponential average of the iterates of a noisy linear recursion

The noises are fair signs: the coordinates of the infinite product of the law giving mass `1/2`
to `1` and to `-1`, on the real sequences. Every hypothesis of the theorems is proved.

* With `a = b = 1/2`, `s = 1` and the starts `0`: `E[x_1²] = 1`, `E[x_2²] = 5/4`, the means are
  `0`, and the limits are `V = 4/3`, `8/9` and `20/27`, the factor being `5/9`.
* The factor bounds at `a = b = 1/2` (`1/3 ≤ 5/9 ≤ 2/3 ≤ 1`), and at the edges `a = 0`, `a = 1`
  and `b = 1`.
* A stochastic gradient step `1/2` on `x²/2` with noises of second moment `1`: the limit is `1/3`;
  the step `1` and the formal scale `B` doubled from `1/2` to `1` give the limit
  `1 = (2/3) · (3/2)/1`.
-/

open Filter Topology MeasureTheory ProbabilityTheory unitInterval
open MathlibExt.Probability.TimeSeries.ExponentialAverageOfIterates

namespace MathlibExtTest.ExponentialAverageOfIterates

-- The probability `1/2`.
private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem coe_half : (half : ℝ) = 1 / 2 := rfl

-- The law of a fair sign.
private noncomputable abbrev sign : Measure ℝ := bernoulliMeasure (1 : ℝ) (-1) half

-- Fair signs at every step, independent of each other.
private noncomputable abbrev P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ sign

-- The noise of step `t` is the `t`-th sign.
private def ξ : ℕ → (ℕ → ℝ) → ℝ := fun t ω ↦ ω t

private theorem memLp_ξ (t : ℕ) : MemLp (ξ t) 2 P := by
  have h : MemLp id 2 sign :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
      (integrable_bernoulliMeasure 1 (-1) half _)
  exact h.comp_measurePreserving (measurePreserving_eval_infinitePi _ t)

-- Integrals of a function of one sign.
private theorem integral_comp_ξ (t : ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (ξ t ω) ∂P = (1 / 2) * g 1 + (1 / 2) * g (-1) := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ sign) t
  have h : ∫ ω, g (ξ t ω) ∂P = ∫ z, g z ∂sign := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply t).aemeasurable hg.aestronglyMeasurable]
    rfl
  rw [h, integral_bernoulliMeasure, coe_half]
  simp only [smul_eq_mul]
  norm_num

private theorem integral_ξ (t : ℕ) : ∫ ω, ξ t ω ∂P = 0 := by
  have := integral_comp_ξ t (g := id) measurable_id
  simpa using this

private theorem integral_ξ_sq (t : ℕ) : ∫ ω, ξ t ω ^ 2 ∂P = 1 := by
  rw [integral_comp_ξ t (g := fun z ↦ z ^ 2) (by fun_prop)]
  norm_num

-- Two different signs are orthogonal.
private theorem integral_ξ_mul (u t : ℕ) (hut : u < t) : ∫ ω, ξ t ω * ξ u ω ∂P = 0 := by
  have hmap := Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ sign) hut.ne'
  have h : ∫ ω, ξ t ω * ξ u ω ∂P = ∫ q, q.1 * q.2 ∂(sign.prod sign) := by
    rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
    rfl
  have hs : ∫ z, z ∂sign = 0 := by
    rw [integral_bernoulliMeasure, coe_half]
    norm_num
  rw [h, integral_prod_mul (f := fun z : ℝ ↦ z) (g := fun z : ℝ ↦ z), hs, zero_mul]

-- The iterates and their exponential average with `a = b = 1/2`, started at `0`.
private noncomputable def xs : ℕ → (ℕ → ℝ) → ℝ
  | 0 => fun _ ↦ 0
  | t + 1 => fun ω ↦ (1 - 1 / 2) * xs t ω + ξ t ω

private noncomputable def ys : ℕ → (ℕ → ℝ) → ℝ
  | 0 => fun _ ↦ 0
  | t + 1 => fun ω ↦ (1 - 1 / 2) * ys t ω + 1 / 2 * xs (t + 1) ω

private theorem memLp_zero : MemLp (fun _ : ℕ → ℝ ↦ (0 : ℝ)) 2 P := memLp_const 0

-- The means are `0`.
example (t : ℕ) : ∫ ω, xs t ω ∂P = 0 := by
  have H := tendsto_integral_exponentialAverage (μ := P) (a := 1 / 2) (b := 1 / 2)
    (s := 1) (ξ := ξ) (x := xs) (y := ys) memLp_ξ memLp_zero memLp_zero (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) integral_ξ_sq integral_ξ_mul (fun t ↦ by simp [xs]) (fun t ↦ by simp [ys])
  rw [H.1 (fun t ↦ (memLp_ξ t).integrable one_le_two) (integrable_const _) integral_ξ t]
  simp [xs]

-- The first two steps: `E[x_1²] = 1` and `E[x_2²] = 5/4`.
example : ∫ ω, xs 1 ω ^ 2 ∂P = 1 ∧ ∫ ω, xs 2 ω ^ 2 ∂P = 5 / 4 := by
  have H := tendsto_integral_exponentialAverage (μ := P) (a := 1 / 2) (b := 1 / 2)
    (s := 1) (ξ := ξ) (x := xs) (y := ys) memLp_ξ memLp_zero memLp_zero (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) integral_ξ_sq integral_ξ_mul (fun t ↦ by simp [xs]) (fun t ↦ by simp [ys])
  have h0 : ∫ ω, xs 0 ω ^ 2 ∂P = 0 := by simp [xs]
  have h1 := H.2.1 1
  have h2 := H.2.1 2
  rw [h0] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

-- The limits: `V = 4/3`, `E[x_t y_t] → 8/9` and `E[y_t²] → 20/27 = (4/3) (5/9)`.
example : Tendsto (fun t ↦ ∫ ω, xs t ω ^ 2 ∂P) atTop (𝓝 (4 / 3)) ∧
    Tendsto (fun t ↦ ∫ ω, xs t ω * ys t ω ∂P) atTop (𝓝 (8 / 9)) ∧
    Tendsto (fun t ↦ ∫ ω, ys t ω ^ 2 ∂P) atTop (𝓝 (20 / 27)) := by
  have H := tendsto_integral_exponentialAverage (μ := P) (a := 1 / 2) (b := 1 / 2)
    (s := 1) (ξ := ξ) (x := xs) (y := ys) memLp_ξ memLp_zero memLp_zero (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) integral_ξ_sq integral_ξ_mul (fun t ↦ by simp [xs]) (fun t ↦ by simp [ys])
  have hX := H.2.2.1 (by norm_num) (by norm_num)
  obtain ⟨hC, hY⟩ := H.2.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hX hC hY
  exact ⟨hX, hC, hY⟩

-- The factor at `a = b = 1/2` is `5/9`, between `1/3` and `2/3`.
example : (1 / 2 : ℝ) * (1 + (1 - 1 / 2) * (1 - 1 / 2)) /
      ((2 - 1 / 2) * (1 - (1 - 1 / 2) * (1 - 1 / 2))) = 5 / 9 ∧
    (5 / 9 : ℝ) ≤ 2 / 3 ∧ (2 / 3 : ℝ) ≤ 1 ∧ (1 / 3 : ℝ) ≤ 5 / 9 := by
  have h := exponentialAverage_factor_le (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h ⊢

-- At the edges: with `a = 0` or `b = 1` the factor is `1`, equal to the bound; with `a = 1` it is
-- `b / (2 - b)`, here `1/3`, between `1/4` and `1/2`.
example : (1 / 2 : ℝ) * (1 + (1 - 0) * (1 - 1 / 2)) /
      ((2 - 1 / 2) * (1 - (1 - 0) * (1 - 1 / 2))) = 1 ∧
    (1 / 2 : ℝ) / (0 + 1 / 2 - 0 * (1 / 2)) = 1 ∧
    (1 : ℝ) * (1 + (1 - 1 / 2) * (1 - 1)) / ((2 - 1) * (1 - (1 - 1 / 2) * (1 - 1))) = 1 ∧
    (1 : ℝ) / (1 / 2 + 1 - 1 / 2 * 1) = 1 := by
  norm_num

example : (1 / 2 : ℝ) * (1 + (1 - 1) * (1 - 1 / 2)) /
      ((2 - 1 / 2) * (1 - (1 - 1) * (1 - 1 / 2))) ≤ 1 / 2 ∧
    (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * (1 + (1 - 1) * (1 - 1 / 2)) /
      ((2 - 1 / 2) * (1 - (1 - 1) * (1 - 1 / 2))) := by
  have h := exponentialAverage_factor_le (a := 1) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h ⊢

-- A stochastic gradient step `1/2` on `x²/2` with noises of second moment `1`.
private noncomputable def xg : ℕ → (ℕ → ℝ) → ℝ
  | 0 => fun _ ↦ 0
  | t + 1 => fun ω ↦ xg t ω - 1 / 2 * (1 * xg t ω + ξ t ω)

example : Tendsto (fun t ↦ ∫ ω, xg t ω ^ 2 ∂P) atTop (𝓝 (1 / 3)) := by
  have h := (tendsto_integral_sq_stochasticGradient (μ := P) (η := 1 / 2) (h := 1) (v := 1)
    (B := 1) (by norm_num) (by norm_num)).1 ξ xg memLp_ξ memLp_zero (fun _ _ ↦ rfl)
    (fun t ↦ by rw [integral_ξ_sq]; norm_num) integral_ξ_mul (fun t ↦ by simp [xg])
  norm_num at h
  exact h

-- The formal scale `B = 1/2` and the step `1/2` both doubled: the step `1` with noises of second
-- moment `1 / (2 · 1/2) = 1` gives the limit `(2/3) · (3/2) / 1 = 1`.
private noncomputable def xg2 : ℕ → (ℕ → ℝ) → ℝ
  | 0 => fun _ ↦ 0
  | t + 1 => fun ω ↦ xg2 t ω - 2 * (1 / 2) * (1 * xg2 t ω + ξ t ω)

example : Tendsto (fun t ↦ ∫ ω, xg2 t ω ^ 2 ∂P) atTop (𝓝 1) := by
  have h := (tendsto_integral_sq_stochasticGradient (μ := P) (η := 1 / 2) (h := 1) (v := 1)
    (B := 1 / 2) (by norm_num) (by norm_num)).2 2 (by norm_num) (by norm_num) ξ xg2 memLp_ξ
    memLp_zero (fun _ _ ↦ rfl) (fun t ↦ by rw [integral_ξ_sq]; norm_num) integral_ξ_mul
    (fun t ↦ by simp [xg2])
  norm_num at h
  exact h

end MathlibExtTest.ExponentialAverageOfIterates
