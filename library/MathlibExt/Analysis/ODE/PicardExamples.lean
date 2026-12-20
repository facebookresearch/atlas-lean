/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Picard iterates and the equation x y' = 2 y

For $f'=xf$ with $f(0)=2$ the Picard iterates are the partial sums of the Taylor series of
$2e^{x^2/2}$. For $xy'=2y$ the parabolas $Cx^2$ are solutions, the Lipschitz hypotheses of
Picard's theorem hold near every point off the line $x=0$, and an initial value at $x=0$ forces
$y(0)=0$.
-/

public section

open Finset intervalIntegral Real

namespace PicardExamples

/-- **Picard iterates for f' = x f with f(0) = 2.** The iterates of the equation $f'=xf$ with
$f(0)=2$ are $f_0=2$ and $f_{k+1}(x)=2+\int_0^x t\,f_k(t)\,dt$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 6.3.4, p. 252, https://www.jirka.org/ra/.
The exercise gives the equation and initial value and requests five iterates. The recursive
integral formula specializes the Picard iteration to those data. -/
noncomputable def picardIterate : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 2
  | k + 1 => fun x ↦ 2 + ∫ t in (0 : ℝ)..x, t * picardIterate k t

/-- **Closed form of the Picard iterates for f' = x f.** For every $k$ and $x$,
$f_k(x)=2\sum_{j=0}^{k}\frac{(x^2/2)^j}{j!}$, where $f_0=2$ and
$f_{k+1}(x)=2+\int_0^x t\,f_k(t)\,dt$ are the Picard iterates of $f'=xf$, $f(0)=2$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.3.4, p. 252, https://www.jirka.org/ra/; the closed form for every $k$ is derived here. -/
theorem picardIterate_eq (k : ℕ) (x : ℝ) :
    picardIterate k x = 2 * ∑ j ∈ range (k + 1), (x ^ 2 / 2) ^ j / (j.factorial : ℝ) := by
  induction k generalizing x with
  | zero => simp [picardIterate]
  | succ k ih =>
    simp only [picardIterate]
    simp_rw [ih, mul_sum]
    have hterm : ∀ j : ℕ, (fun t : ℝ ↦ t * (2 * ((t ^ 2 / 2) ^ j / (j.factorial : ℝ)))) =
        fun t ↦ (2 / (2 ^ j * (j.factorial : ℝ))) * t ^ (2 * j + 1) := by
      intro j; funext t; rw [div_pow, ← pow_mul]; field_simp; ring
    rw [intervalIntegral.integral_finsetSum (fun j _ ↦ by
      rw [hterm j]; exact (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _)]
    simp_rw [hterm, intervalIntegral.integral_const_mul, integral_pow]
    rw [sum_range_succ' _ (k + 1)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    rw [add_comm 2]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Nat.factorial_succ, Nat.cast_mul, div_pow, ← pow_mul]
    push_cast
    field_simp
    ring

/-- **The first five Picard iterates for f' = x f.** For the equation $f'=xf$ with $f(0)=2$, the
Picard iterates are $f_0=2$, $f_1=2+x^2$, $f_2=2+x^2+x^4/4$, $f_3=2+x^2+x^4/4+x^6/24$ and
$f_4=2+x^2+x^4/4+x^6/24+x^8/192$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.3.4, p. 252, https://www.jirka.org/ra/. Lebl asks to find these five polynomials; their
displayed coefficients are derived here. -/
theorem picardIterate_zero_to_four (x : ℝ) :
    picardIterate 0 x = 2 ∧ picardIterate 1 x = 2 + x ^ 2 ∧
      picardIterate 2 x = 2 + x ^ 2 + x ^ 4 / 4 ∧
      picardIterate 3 x = 2 + x ^ 2 + x ^ 4 / 4 + x ^ 6 / 24 ∧
      picardIterate 4 x = 2 + x ^ 2 + x ^ 4 / 4 + x ^ 6 / 24 + x ^ 8 / 192 := by
  refine ⟨by simp [picardIterate], ?_, ?_, ?_, ?_⟩ <;>
  · rw [picardIterate_eq]
    simp [sum_range_succ, Nat.factorial]
    ring

/-- **The Picard iterates for f' = x f converge to $2e^{x^2/2}$.** For every real $x$, the
Picard iterates $f_k(x)$ of $f'=xf$, $f(0)=2$ converge to $2e^{x^2/2}$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.3.4, p. 252, https://www.jirka.org/ra/; the limit is derived here. -/
theorem tendsto_picardIterate (x : ℝ) :
    Filter.Tendsto (fun k ↦ picardIterate k x) Filter.atTop
      (nhds (2 * exp (x ^ 2 / 2))) := by
  simp_rw [picardIterate_eq]
  have h := (NormedSpace.expSeries_div_hasSum_exp (x ^ 2 / 2 : ℝ)).tendsto_sum_nat
  rw [← Real.exp_eq_exp_ℝ] at h
  exact ((h.comp (Filter.tendsto_add_atTop_nat 1)).const_mul 2)

/-- **Parabolas solve x y' = 2 y.** For every real $C$, the function $y=Cx^2$ satisfies
$xy'(x)=2y(x)$ for all real $x$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.3.9(a), p. 253, https://www.jirka.org/ra/. -/
theorem mul_deriv_const_mul_sq (C x : ℝ) :
    x * deriv (fun x : ℝ ↦ C * x ^ 2) x = 2 * (C * x ^ 2) := by
  have h : HasDerivAt (fun x : ℝ ↦ C * x ^ 2) (C * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul C
  rw [h.deriv]
  ring

/-- **Picard's hypotheses for x y' = 2 y away from x = 0.** Let $x_0\ne0$ and $y_0$ be real.
There is $\alpha>0$ such that on the rectangle
$[x_0-\alpha,x_0+\alpha]\times[y_0-\alpha,y_0+\alpha]$ the right-hand side $F(x,y)=2y/x$ of
$y'=2y/x$ is continuous and Lipschitz in $y$ with a constant independent of $x$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.3.9(b), p. 253, https://www.jirka.org/ra/; the equation $xy'=2y$ is written as $y'=2y/x$ near
$x_0$. -/
theorem picard_hypotheses_two_mul_div {x₀ : ℝ} (hx₀ : x₀ ≠ 0) (y₀ : ℝ) :
    ∃ α > 0, ContinuousOn (fun p : ℝ × ℝ ↦ 2 * p.2 / p.1)
        (Set.Icc (x₀ - α) (x₀ + α) ×ˢ Set.Icc (y₀ - α) (y₀ + α)) ∧
      ∃ L : ℝ, ∀ x ∈ Set.Icc (x₀ - α) (x₀ + α), ∀ y ∈ Set.Icc (y₀ - α) (y₀ + α),
        ∀ z ∈ Set.Icc (y₀ - α) (y₀ + α), |2 * y / x - 2 * z / x| ≤ L * |y - z| := by
  have hpos : 0 < |x₀| := abs_pos.mpr hx₀
  refine ⟨|x₀| / 2, half_pos hpos, ?_, 4 / |x₀|, ?_⟩
  · refine ContinuousOn.div (by fun_prop) continuous_fst.continuousOn ?_
    rintro ⟨x, y⟩ ⟨hx, -⟩ rfl
    have h1 := hx.1; have h2 := hx.2
    rcases lt_or_gt_of_ne hx₀ with h | h
    · rw [abs_of_neg h] at h1 h2; linarith
    · rw [abs_of_pos h] at h1 h2; linarith
  · intro x hx y _ z _
    have hxabs : |x₀| / 2 ≤ |x| := by
      have : |x₀| ≤ |x| + |x - x₀| := by
        calc |x₀| = |x - (x - x₀)| := by ring_nf
          _ ≤ |x| + |x - x₀| := abs_sub _ _
      have hd : |x - x₀| ≤ |x₀| / 2 := abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      linarith
    have hxpos : 0 < |x| := lt_of_lt_of_le (half_pos hpos) hxabs
    rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_two, div_le_iff₀ hxpos]
    calc 2 * |y - z| = 4 / |x₀| * (|x₀| / 2) * |y - z| := by field_simp; ring
      _ ≤ 4 / |x₀| * |x| * |y - z| := by gcongr
      _ = 4 / |x₀| * |y - z| * |x| := by ring

/-- **The initial value at x = 0 for x y' = 2 y must be zero.** Let $y_0$ be real. There are
$r>0$ and a function $y$, differentiable on $(-r,r)$, with $xy'(x)=2y(x)$ for all $x\in(-r,r)$
and $y(0)=y_0$ if and only if $y_0=0$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.3.9(c), p. 253, https://www.jirka.org/ra/. -/
theorem exists_solution_mul_deriv_eq_two_mul_at_zero_iff (y₀ : ℝ) :
    (∃ (r : ℝ) (y : ℝ → ℝ), 0 < r ∧ y 0 = y₀ ∧
      ∀ x ∈ Set.Ioo (-r) r, ∃ v : ℝ, HasDerivAt y v x ∧ x * v = 2 * y x) ↔ y₀ = 0 := by
  constructor
  · rintro ⟨r, y, hr, h0, hy⟩
    obtain ⟨v, -, hv⟩ := hy 0 ⟨by linarith, hr⟩
    rw [zero_mul, h0] at hv
    linarith
  · rintro rfl
    exact ⟨1, fun _ ↦ 0, one_pos, rfl, fun x _ ↦ ⟨0, hasDerivAt_const x 0, by simp⟩⟩

end PicardExamples
