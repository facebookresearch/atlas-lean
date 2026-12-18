/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Approximation by polynomials in the square of the variable

On the nonnegative unit interval one can transfer polynomial approximations through the square
root. On the symmetric unit interval a function of the square cannot distinguish opposite points.
-/

public section

open Set Filter Topology Polynomial

namespace Real

/-- **Polynomials in the square approximate continuous functions on the unit interval.**
If $f:[0,1]\to\mathbb R$ is continuous, there are real polynomials $p_n$ for which
$x\mapsto p_n(x^2)$ converges uniformly to $f$ on $[0,1]$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7, Exercise 11.7.6(a), p. 189. -/
theorem exists_tendstoUniformlyOn_polynomial_sq_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ∃ p : ℕ → ℝ[X], TendstoUniformlyOn (fun n x => (p n).eval (x ^ 2)) f atTop (Icc 0 1) := by
  have hroot : MapsTo sqrt (Icc (0 : ℝ) 1) (Icc 0 1) :=
    fun x hx => ⟨sqrt_nonneg _, sqrt_le_one.mpr hx.2⟩
  have hnear (n : ℕ) := exists_polynomial_near_of_continuousOn 0 1 (f ∘ sqrt)
    (hf.comp continuous_sqrt.continuousOn hroot) (1 / (n + 1 : ℝ)) (by positivity)
  choose p hp using hnear
  refine ⟨p, Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn x hx
  have hs : x ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, pow_le_one₀ hx.1 hx.2⟩
  simpa only [Function.comp_apply, sqrt_sq hx.1, Real.dist_eq, abs_sub_comm (f x)] using
    (hp n (x^2) hs).trans hn

/-- **Uniform approximation by polynomials in the square on a symmetric interval.**
For a continuous real function $f$ on $[-1,1]$, there exist real polynomials $p_n$ such that
$p_n(x^2)$ converges uniformly to $f(x)$ there if and only if $f(-x)=f(x)$ throughout $[-1,1]$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7, Exercises 11.7.6(b,c), p. 189, and
11.7.13(a), p. 191. The first asks for an obstruction, the second for approximation of even
functions; the equivalence for continuous functions is derived here. -/
theorem exists_tendstoUniformlyOn_polynomial_sq_iff_even {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) :
    (∃ p : ℕ → ℝ[X], TendstoUniformlyOn (fun n x => (p n).eval (x ^ 2)) f atTop (Icc (-1) 1)) ↔
      ∀ x ∈ Icc (-1 : ℝ) 1, f (-x) = f x := by
  constructor
  · rintro ⟨p, h⟩ x hx
    have hx' : -x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact tendsto_nhds_unique (by simpa only [neg_sq] using h.tendsto_at hx') (h.tendsto_at hx)
  · intro he
    have hsub : Icc (0 : ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) le_rfl
    obtain ⟨p, hu⟩ := exists_tendstoUniformlyOn_polynomial_sq_Icc (hf.mono hsub)
    refine ⟨p, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn x hx
    by_cases hx0 : 0 ≤ x
    · exact hn x ⟨hx0, hx.2⟩
    · have hm : -x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.1]⟩
      simpa only [neg_sq, he x hx] using hn (-x) hm

/-- **The identity cannot be uniformly approximated by polynomials in the square.**
There is no sequence of real polynomials $p_n$ for which $p_n(x^2)$ tends uniformly to $x$ for
$x\in[-1,1]$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7, Exercise 11.7.6(b), p. 189; the
identity function is the witness used here. -/
theorem not_exists_tendstoUniformlyOn_polynomial_sq_id :
    ¬ ∃ p : ℕ → ℝ[X], TendstoUniformlyOn (fun n x => (p n).eval (x ^ 2)) id atTop (Icc (-1) 1) := by
  intro h
  have := (exists_tendstoUniformlyOn_polynomial_sq_iff_even continuousOn_id).mp h 1 (by simp)
  norm_num at this

/-- **Polynomials in the square do not separate points of the symmetric unit interval.**
The family of all real functions $x\mapsto p(x^2)$ on $[-1,1]$, for $p$ a real polynomial, does
not separate points of that interval.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7, Exercise 11.7.6(c), p. 189. -/
theorem not_separatesPoints_polynomial_sq :
    ¬ Set.SeparatesPoints (range (fun p : ℝ[X] => fun x : Icc (-1 : ℝ) 1 => p.eval (x.1 ^ 2))) := by
  intro hs
  let a : Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
  let b : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  have hab : a ≠ b := fun e => by have h := congrArg Subtype.val e; norm_num [a, b] at h
  obtain ⟨_, ⟨p, rfl⟩, hn⟩ := hs hab
  exact hn (by norm_num [a,b])

end Real
