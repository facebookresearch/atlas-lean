/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# No simple mean value theorems for complex-valued functions

The map $t\mapsto e^{2\pi it}$ runs once around the unit circle: it returns to its starting value
while its velocity never vanishes, and its average over the unit interval is zero although it
never vanishes.
-/

public section

open Set Complex intervalIntegral

namespace Real

private theorem hasDerivAt_exp_two_pi_I (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (2 * π * I * t))
      (2 * π * I * Complex.exp (2 * π * I * t)) t := by
  have h := ((hasDerivAt_id (t : ℝ)).ofReal_comp.const_mul (2 * π * I)).cexp
  simpa [mul_comm] using h

/-- **No mean value theorem for complex-valued functions.** There is a function
$f:\mathbb R\to\mathbb C$, differentiable everywhere, with $f(0)=f(1)=0$ and $f'(t)\ne0$ for all
$t\in[0,1]$; in particular $f(1)-f(0)=f'(\xi)(1-0)$ holds for no $\xi\in[0,1]$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis II*, v6.3, Exercise
11.1.8(a), p. 143, https://www.jirka.org/ra/; the witness is differentiable on the whole line,
which is stronger than differentiability on $[0,1]$. The explicit exponential witness and its
derivative formula are derived here. -/
theorem exists_differentiable_eq_zero_eq_zero_deriv_ne_zero :
    ∃ f : ℝ → ℂ, Differentiable ℝ f ∧ f 0 = 0 ∧ f 1 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, deriv f t ≠ 0 := by
  refine ⟨fun t ↦ Complex.exp (2 * π * I * t) - 1, fun t ↦ ((hasDerivAt_exp_two_pi_I t).sub_const 1)
    |>.differentiableAt, by simp, by simp, fun t _ ↦ ?_⟩
  rw [((hasDerivAt_exp_two_pi_I t).sub_const 1).deriv]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero) (Complex.exp_ne_zero _)
  exact_mod_cast pi_ne_zero

/-- **No mean value theorem for integrals of complex-valued functions.** There is a continuous
function $f:\mathbb R\to\mathbb C$ with $\int_0^1 f(t)\,dt=0$ and $f(t)\ne0$ for all $t\in[0,1]$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis II*, v6.3, Exercise
11.1.9, p. 143, https://www.jirka.org/ra/. The whole-line continuous exponential witness and its
integral computation are derived here. -/
theorem exists_continuous_integral_eq_zero_ne_zero :
    ∃ f : ℝ → ℂ, Continuous f ∧ ∫ t in (0 : ℝ)..1, f t = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := by
  refine ⟨fun t ↦ Complex.exp (2 * π * I * t), by fun_prop, ?_, fun t _ ↦ Complex.exp_ne_zero _⟩
  have hc : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast pi_ne_zero)) I_ne_zero
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (2 * π * I * t) / (2 * π * I))
      (Complex.exp (2 * π * I * t)) t := by
    intro t
    have := (hasDerivAt_exp_two_pi_I t).div_const (2 * π * I)
    rwa [mul_div_cancel_left₀ _ hc] at this
  rw [integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (2 * π * I * t)).intervalIntegrable _ _)]
  simp

end Real
