/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.GradientDescentFlatMinimum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

/-!
# Tests for gradient descent at a flat minimum

Every hypothesis of the theorems is proved in these tests.

* On $x^4/4$ with the step $1/2$ from $1$: the distance to $0$ decreases strictly and
  $t x_t^2 \to 1$.
* On $x^6/6$ with the step $1$ from $1/2$, compared with $x^4/4$ (the derivative $x^5$ satisfies
  $|x^5| \le |x|^3$ for $|x| \le 1/2$): the distance never falls below that of the run on $x^4/4$,
  and $2 t x_t^2$ is eventually above every number below $1$.
-/

open Filter Topology
open MathlibExt.Analysis.Convex.GradientDescentFlatMinimum

-- `x ^ 4 / 4` is the function `|x| ^ p / p` with `p = 4`.
private lemma quartic_eq : (fun x : ℝ => x ^ 4 / 4) = fun x : ℝ => |x| ^ (4 : ℝ) / 4 := by
  funext x
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    (by decide : Even 4).pow_abs]

-- The square of the distance, as a power with real exponent `4 - 2`.
private lemma rpow_four_sub_two (x : ℝ) : |x| ^ ((4 : ℝ) - 2) = x ^ 2 := by
  rw [show (4 : ℝ) - 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

example :
    (∀ t, 0 < |gradientDescentTrajectory (fun x : ℝ => x ^ 4 / 4) (fun _ => 1 / 2) 1 (t + 1)| ∧
      |gradientDescentTrajectory (fun x : ℝ => x ^ 4 / 4) (fun _ => 1 / 2) 1 (t + 1)| <
        |gradientDescentTrajectory (fun x : ℝ => x ^ 4 / 4) (fun _ => 1 / 2) 1 t|) ∧
    Tendsto (fun t : ℕ => t * gradientDescentTrajectory (fun x : ℝ => x ^ 4 / 4)
      (fun _ => 1 / 2) 1 t ^ 2) atTop (𝓝 1) := by
  have h := flat_minimum_rate (p := 4) (η := 1 / 2) (x₀ := 1) (by norm_num) (by norm_num)
    one_ne_zero (by norm_num)
  rw [← quartic_eq] at h
  refine ⟨h.1, h.2.congr fun t => ?_⟩
  rw [rpow_four_sub_two]
  ring

-- The derivative of `x ^ 6 / 6`.
private lemma deriv_sextic (x : ℝ) : deriv (fun x : ℝ => x ^ 6 / 6) x = x ^ 5 := by
  rw [((hasDerivAt_pow 6 x).div_const 6).deriv]
  norm_num

example : (∀ t, |gradientDescentTrajectory (fun x : ℝ => x ^ 4 / 4) (fun _ => 1) (1 / 2) t| ≤
      |gradientDescentTrajectory (fun x : ℝ => x ^ 6 / 6) (fun _ => 1) (1 / 2) t|) ∧
    ∀ ε > 0, ∀ᶠ t : ℕ in atTop, 1 - ε ≤
      2 * t * gradientDescentTrajectory (fun x : ℝ => x ^ 6 / 6) (fun _ => 1) (1 / 2) t ^ 2 := by
  have hflat : ∀ x : ℝ, |x| ≤ |1 / 2| → 0 ≤ x * deriv (fun x : ℝ => x ^ 6 / 6) x ∧
      |deriv (fun x : ℝ => x ^ 6 / 6) x| ≤ |x| ^ ((4 : ℝ) - 1) := by
    intro x hx
    rw [deriv_sextic, show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine ⟨by nlinarith [sq_nonneg (x ^ 3)], ?_⟩
    rw [abs_pow]
    have h1 : |x| ≤ 1 := hx.trans (by norm_num)
    have h2 : |x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg x]
    calc |x| ^ 5 = |x| ^ 3 * |x| ^ 2 := by ring
      _ ≤ |x| ^ 3 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = |x| ^ 3 := mul_one _
  have h := flat_minimum_lower_bound (p := 4) (η := 1) (x₀ := 1 / 2) (by norm_num) (by norm_num)
    hflat (by rw [rpow_four_sub_two]; norm_num)
  rw [← quartic_eq] at h
  refine ⟨h.1, fun ε hε => ?_⟩
  filter_upwards [h.2.2 one_pos (by norm_num) ε hε] with t ht
  rw [rpow_four_sub_two] at ht
  linarith
