/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.HartogsPseudoconvex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Tests for `MathlibExt.SeveralComplexVariables.IsHartogsPseudoconvex`.

* $\mathbb{C}^0$, a single point, is a Hartogs pseudoconvex domain, with $u = 0$.
* $\mathbb{C}^1$ is a Hartogs pseudoconvex domain, with $u(z) = |z|^2$: for $r > 0$ the average of
  $|a + tb|^2$ over the circle $|t| = r$ is $|a|^2 + r^2|b|^2$, and the sublevel sets
  $\{z : |z|^2 < s\}$ are the discs $|z| < \sqrt{s}$, empty for $s \le 0$, whose closures are
  compact.
* On $\mathbb{C}^1$ the constant $0$ is plurisubharmonic but not an exhaustion, since the closure
  of $\{z : 0 < 1\}$ is all of $\mathbb{C}^1$, which is not compact.
* The closed unit disc of $\mathbb{C}^1$ satisfies the plurisubharmonicity and exhaustion
  conditions with $u = 0$, but it is not open, so it is not a Hartogs pseudoconvex domain. -/

open Set Metric Real MathlibExt.SeveralComplexVariables
open MathlibExt.AlgebraicGeometry.HermitianLocalChernModels (IsPlurisubharmonic)

namespace MathlibExtTest.Analysis.Complex.SeveralVariables.HartogsPseudoconvex

-- `ℂ⁰` is a Hartogs pseudoconvex domain.
example : IsHartogsPseudoconvex (n := 0) univ := by
  refine ⟨isOpen_univ, isConnected_univ, fun _ => 0,
    ⟨continuousOn_const, fun z w r hr _ => ⟨circleIntegrable_const 0 0 r, ?_⟩⟩,
    fun r => ⟨(Set.toFinite _).isCompact, subset_univ _⟩⟩
  simp

-- `ℂ¹` is a Hartogs pseudoconvex domain, with `u(z) = |z|²`.
example : IsHartogsPseudoconvex (n := 1) univ := by
  have hcircle : ∀ (a b : ℂ) (r θ : ℝ), ‖a + circleMap 0 r θ * b‖ ^ 2 =
      (‖a‖ ^ 2 + r ^ 2 * ‖b‖ ^ 2) + (2 * r * (a.re * b.re + a.im * b.im)) * Real.cos θ -
        (2 * r * (a.re * b.im - a.im * b.re)) * Real.sin θ := by
    intro a b r θ
    simp only [circleMap, zero_add, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination (r ^ 2 * (b.re ^ 2 + b.im ^ 2)) * Real.sin_sq_add_cos_sq θ
  have hc : Continuous (fun z : Fin 1 → ℂ => ‖z 0‖ ^ 2) := by fun_prop
  refine ⟨isOpen_univ, isConnected_univ, fun z => ‖z 0‖ ^ 2,
    ⟨hc.continuousOn, fun z w r hr _ => ⟨?_, ?_⟩⟩, fun r => ⟨?_, subset_univ _⟩⟩
  · exact ((hc.comp (by fun_prop : Continuous fun t : ℂ => z + t • w)).continuousOn
      ).circleIntegrable hr.le
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hcircle]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_add,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos, integral_sin]
    · simp only [Real.sin_two_pi, Real.sin_zero, Real.cos_two_pi, Real.cos_zero, sub_zero,
        sub_self, mul_zero, add_zero, smul_eq_mul]
      have hpi : 0 < Real.pi := Real.pi_pos
      field_simp
      nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg ‖w 0‖)]
    all_goals first
      | exact intervalIntegrable_const
      | exact (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
      | exact (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
      | exact (continuous_const.add (continuous_const.mul Real.continuous_cos)).intervalIntegrable
          _ _
  · refine Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℂ)) (r := Real.sqrt |r|)).subset ?_
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [mem_univ, true_and, mem_ofPred_eq] at hz
    exact Real.le_sqrt_of_sq_le (by linarith [le_abs_self r])

-- On `ℂ¹` the constant `0` is plurisubharmonic but not an exhaustion.
example : IsPlurisubharmonic (fun _ : Fin 1 → ℂ => (0 : ℝ)) univ ∧
    ¬ ∀ r : ℝ, IsCompact (closure {z ∈ (univ : Set (Fin 1 → ℂ)) | (fun _ => (0 : ℝ)) z < r}) := by
  refine ⟨⟨continuousOn_const, fun z w r hr _ => ⟨circleIntegrable_const 0 0 r, ?_⟩⟩, fun h => ?_⟩
  · simp
  · have := h 1
    simp only [mem_univ, true_and, zero_lt_one, ofPred_true, closure_univ] at this
    exact noncompact_univ _ this

-- The closed unit disc of `ℂ¹` satisfies both conditions with `u = 0` but is not open.
example : (IsPlurisubharmonic (fun _ : Fin 1 → ℂ => (0 : ℝ)) (closedBall 0 1) ∧
    ∀ r : ℝ, IsCompact (closure {z ∈ closedBall (0 : Fin 1 → ℂ) 1 | (fun _ => (0 : ℝ)) z < r}) ∧
      closure {z ∈ closedBall (0 : Fin 1 → ℂ) 1 | (fun _ => (0 : ℝ)) z < r} ⊆
        closedBall (0 : Fin 1 → ℂ) 1) ∧
    ¬ IsHartogsPseudoconvex (closedBall (0 : Fin 1 → ℂ) 1) := by
  refine ⟨⟨⟨continuousOn_const, fun z w r hr _ => ⟨circleIntegrable_const 0 0 r, by simp⟩⟩,
    fun r => ?_⟩, fun h => ?_⟩
  · have hcl : closure {z ∈ closedBall (0 : Fin 1 → ℂ) 1 | (fun _ => (0 : ℝ)) z < r} ⊆
        closedBall 0 1 := closure_minimal (fun z hz => hz.1) isClosed_closedBall
    exact ⟨(isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure hcl, hcl⟩
  · have hx : (fun _ : Fin 1 => (1 : ℂ)) ∈ closedBall (0 : Fin 1 → ℂ) 1 := by
      simp [mem_closedBall, dist_zero_right]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h.1 _ hx
    have hy : (fun _ : Fin 1 => ((1 + ε / 2 : ℝ) : ℂ)) ∈ ball (fun _ : Fin 1 => (1 : ℂ)) ε := by
      rw [mem_ball, dist_pi_lt_iff hε]
      intro i
      simp only [Complex.dist_eq]
      rw [show ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have := hball hy
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at this
    have := this 0
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
    linarith

end MathlibExtTest.Analysis.Complex.SeveralVariables.HartogsPseudoconvex
