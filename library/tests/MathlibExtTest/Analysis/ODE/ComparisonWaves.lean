/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.ODE.ComparisonWaves
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for the comparison waves

* The principal square root of a real number: $\sqrt{4} = 2$ and $\sqrt{-4} = 2i$.
* With no potential and $\lambda \ge 0$, the waves are the plane waves
  $e^{\pm i \sqrt{\lambda} x}$, of modulus $1$, for every real $x$.
* Above a constant potential $c > \lambda$, the root is $i\sqrt{c - \lambda}$: the waves are the
  real exponentials $e^{\mp \sqrt{c - \lambda}\, x}$.
* At the constant potential $c = \lambda$ the root is $0$, and both waves are $1$.
* Both waves are $1$ at the origin, the waves of opposite signs are reciprocal, and no wave
  vanishes.
* For the potential $-1/y^2$ at $\lambda = 0$, the integrand $1/|y|$ is not integrable on
  $(0, 1]$, so the integral is read as $0$ and the waves are $1$ at $x = 1$.
-/

open MathlibExt.Analysis.ODE

-- The principal square root of `4` is `2`, and that of `-4` is `2 i`.
example : Complex.sqrt ((4 : ℝ) : ℂ) = 2 := by
  rw [Complex.sqrt_ofReal_of_nonneg (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

example : Complex.sqrt ((-4 : ℝ) : ℂ) = 2 * Complex.I := by
  rw [Complex.sqrt_ofReal_of_neg (by norm_num), neg_neg,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  push_cast
  ring

-- With no potential and `λ ≥ 0`, the waves are the plane waves `exp (σ i √λ x)`.
example (lam : ℝ) (hlam : 0 ≤ lam) (σ : ℤˣ) (x : ℝ) :
    comparisonWave (fun _ => 0) lam σ x =
      Complex.exp ((σ : ℤ) * Complex.I * Real.sqrt lam * x) := by
  simp only [comparisonWave, sub_zero, Complex.sqrt_ofReal_of_nonneg hlam,
    intervalIntegral.integral_const, Complex.real_smul]
  congr 1
  ring

-- These plane waves have modulus `1`.
example (lam : ℝ) (hlam : 0 ≤ lam) (σ : ℤˣ) (x : ℝ) :
    ‖comparisonWave (fun _ => 0) lam σ x‖ = 1 := by
  simp only [comparisonWave, sub_zero, Complex.sqrt_ofReal_of_nonneg hlam,
    intervalIntegral.integral_const, Complex.real_smul]
  rw [show ((σ : ℤ) : ℂ) * Complex.I * (x * Real.sqrt lam) =
    ((((σ : ℤ) : ℝ) * x * Real.sqrt lam : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

-- Above a constant potential `c > λ`, the wave `w₊` is the decaying exponential.
example (c lam x : ℝ) (h : lam < c) :
    comparisonWave (fun _ => c) lam 1 x = Real.exp (-(Real.sqrt (c - lam) * x)) := by
  simp only [comparisonWave, Complex.sqrt_ofReal_of_neg (sub_neg.mpr h), neg_sub,
    intervalIntegral.integral_const, sub_zero, Complex.real_smul, Units.val_one, Int.cast_one,
    one_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
  congr 1
  linear_combination ((x : ℂ) * Real.sqrt (c - lam)) * Complex.I_sq

-- Above a constant potential `c > λ`, the wave `w₋` is the growing exponential.
example (c lam x : ℝ) (h : lam < c) :
    comparisonWave (fun _ => c) lam (-1) x = Real.exp (Real.sqrt (c - lam) * x) := by
  simp only [comparisonWave, Complex.sqrt_ofReal_of_neg (sub_neg.mpr h), neg_sub,
    intervalIntegral.integral_const, sub_zero, Complex.real_smul, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, neg_mul, one_mul, Complex.ofReal_exp, Complex.ofReal_mul]
  congr 1
  linear_combination (-((x : ℂ) * Real.sqrt (c - lam))) * Complex.I_sq

-- At the constant potential `c = λ` the root is `0`, and both waves are `1`.
example (lam x : ℝ) (σ : ℤˣ) : comparisonWave (fun _ => lam) lam σ x = 1 := by
  simp [comparisonWave]

-- Both waves are `1` at the origin, whatever the potential.
example (q : ℝ → ℝ) (lam : ℝ) : comparisonWave q lam (-1) 0 = 1 := by
  simp

-- The waves of opposite signs are reciprocal, whatever the potential.
example (q : ℝ → ℝ) (lam x : ℝ) :
    comparisonWave q lam (-1) x * comparisonWave q lam 1 x = 1 :=
  comparisonWave_neg_mul q lam 1 x

-- No wave vanishes.
example (q : ℝ → ℝ) (lam x : ℝ) (σ : ℤˣ) : comparisonWave q lam σ x ≠ 0 :=
  comparisonWave_ne_zero q lam σ x

-- For the potential `-1/y²` at `λ = 0`, the integrand `1/|y|` is not integrable on `(0, 1]`: the
-- integral is read as `0`, and the waves are `1` at `x = 1`.
example (σ : ℤˣ) : comparisonWave (fun y => -y⁻¹ ^ 2) 0 σ 1 = 1 := by
  have h : ¬ IntervalIntegrable (fun y : ℝ => Complex.sqrt ((0 - -y⁻¹ ^ 2 : ℝ) : ℂ))
      MeasureTheory.volume 0 1 := by
    refine not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := 0) ?_ zero_ne_one (by simp)
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun y => ?_)
    rw [show (0 : ℝ) - -y⁻¹ ^ 2 = y⁻¹ ^ 2 by ring, Complex.sqrt_ofReal_of_nonneg (sq_nonneg _),
      Real.sqrt_sq_eq_abs]
    simp
  rw [comparisonWave, intervalIntegral.integral_undef h]
  simp
