/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.GradientDescentExponent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gradient descent with steps of finite sum

Why must the steps of gradient descent sum to infinity, and how far from the goal does it stop
otherwise?

Gradient descent with steps $s_0, s_1, \dots$ on a function $f$ on a real Hilbert space $E$ is
$x_{k+1} = x_k - s_k \nabla f(x_k)$, with $\nabla f$ taken to be $0$ where $f$ is not
differentiable. For the steps $s_k = \eta / (k + 1)^2$, whose sum is finite, the answer comes from
Euler's product formula for the sine,
$\pi a \prod_{k < n} \bigl(1 - a^2/(k + 1)^2\bigr) \to \sin(\pi a)$ as $n \to \infty$.

* `summable_steps_lower_bound`: for a gradient that is $L$-Lipschitz and a point $x^*$ with
  $\nabla f(x^*) = 0$: if $\eta \ge 0$ and $\eta L \le 1$, then
  $\sin(\pi \sqrt{\eta L}) \, \|x_0 - x^*\| \le \pi \sqrt{\eta L} \, \|x_t - x^*\|$ for every $t$;
  if $\eta \ge 0$ and $\eta L < 1$, the distance $\|x_t - x^*\|$ is at least a positive multiple of
  $\|x_0 - x^*\|$; for every real $\eta$ the iterates converge.
* `summable_steps_quadratic`: on $\frac h2 \|x - x^*\|^2$, for $\eta h \ge 0$,
  $\pi \sqrt{\eta h} \, (x_t - x^*) \to \sin(\pi \sqrt{\eta h}) \, (x_0 - x^*)$, and $x^*$ is
  reached exactly when $x_0 = x^*$ or $\eta h$ is the square of a positive integer.

**Reading.** For $\eta \ge 0$ and $\eta L < 1$, gradient descent with these steps converges, but for
each stationary point $x^*$ there is a $c>0$ such that its distance to $x^*$ is always at least
$c \, \|x_0-x^*\|$. If $x_0 \ne x^*$, it stops short of that point. On $\frac h2 \|x - x^*\|^2$ with
$\eta h = 1/4$, $(\pi/2)(x_t - x^*) \to x_0 - x^*$; with $\eta h = 4$ the iterates reach $x^*$.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.GradientDescentSummableSteps

open Filter Topology Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- For `0 ≤ c ≤ 1` the factors `1 - c / (k + 1) ^ 2` lie in `[0, 1]`.
private lemma factor_mem {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (k : ℕ) :
    0 ≤ 1 - c / ((k : ℝ) + 1) ^ 2 ∧ 1 - c / ((k : ℝ) + 1) ^ 2 ≤ 1 := by
  have hk : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hpos : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, div_le_one hpos]
    linarith
  · have : 0 ≤ c / ((k : ℝ) + 1) ^ 2 := by positivity
    linarith

-- For `0 ≤ c ≤ 1` the partial products of Euler's product are at least their limit.
private lemma sin_le_mul_prod {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (t : ℕ) :
    sin (π * √c) ≤ π * √c * ∏ k ∈ Finset.range t, (1 - c / ((k : ℝ) + 1) ^ 2) := by
  have hE := Real.tendsto_euler_sin_prod (√c)
  rw [Real.sq_sqrt hc0] at hE
  have hmono : ∀ n ≥ t, π * √c * ∏ k ∈ Finset.range n, (1 - c / ((k : ℝ) + 1) ^ 2) ≤
      π * √c * ∏ k ∈ Finset.range t, (1 - c / ((k : ℝ) + 1) ^ 2) := by
    intro n hn
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.prod_range_mul_prod_Ico _ hn]
    refine mul_le_of_le_one_right
      (Finset.prod_nonneg fun k _ => (factor_mem hc0 hc1 k).1) ?_
    exact Finset.prod_le_one₀ (fun k _ => (factor_mem hc0 hc1 k).1)
      (fun k _ => (factor_mem hc0 hc1 k).2)
  exact le_of_tendsto hE (eventually_atTop.2 ⟨t, hmono⟩)

-- The steps `η / (k + 1) ^ 2` have a finite sum.
private lemma summable_steps (η : ℝ) : Summable fun k : ℕ => η / ((k : ℝ) + 1) ^ 2 := by
  have h := (summable_nat_add_iff 1).2 (summable_one_div_nat_pow.2 one_lt_two)
  have h' : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
    refine h.congr fun k => ?_
    push_cast
    ring
  exact (h'.mul_left η).congr fun k => by ring

-- One step with the step `s` changes the distance to a stationary point by at most `|s| L` times
-- that distance.
private lemma step_bounds {f : E → ℝ} {L : NNReal} (hf : LipschitzWith L (gradient f)) {xs : E}
    (hxs : gradient f xs = 0) (s : ℝ) (x : E) :
    ‖x - xs‖ - |s| * L * ‖x - xs‖ ≤ ‖x - s • gradient f x - xs‖ ∧
      ‖x - s • gradient f x - xs‖ ≤ ‖x - xs‖ + |s| * L * ‖x - xs‖ := by
  have hg : ‖gradient f x‖ ≤ L * ‖x - xs‖ := by
    have := hf.dist_le_mul x xs
    rwa [dist_eq_norm, dist_eq_norm, hxs, sub_zero] at this
  have hsg : ‖s • gradient f x‖ ≤ |s| * L * ‖x - xs‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hg (abs_nonneg s)
  have heq : x - s • gradient f x - xs = (x - xs) - s • gradient f x := by abel
  rw [heq]
  constructor
  · linarith [norm_sub_norm_le (x - xs) (s • gradient f x)]
  · linarith [norm_sub_le (x - xs) (s • gradient f x)]

-- The gradient of `h / 2 * ‖x - xs‖ ^ 2` is `h • (x - xs)`.
private lemma gradient_quadratic (h : ℝ) (xs x : E) :
    gradient (fun x => h / 2 * ‖x - xs‖ ^ 2) x = h • (x - xs) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (((hasFDerivAt_id x).sub_const xs).norm_sq).const_mul (h / 2)
  have h2 : HasFDerivAt (fun y : E => h / 2 * ‖y - xs‖ ^ 2)
      (InnerProductSpace.toDual ℝ E (h • (x - xs))) x := by
    refine h1.congr_fderiv ?_
    ext y
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, id, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, nsmul_eq_mul]
    push_cast
    ring
  exact h2

/-- **On a real Hilbert space, gradient descent with the steps $\eta/(k+1)^2$ converges when the
gradient is $L$-Lipschitz and vanishes at $x^*$; for $0 < \eta L \le 1$ and $\eta > 0$ the distance
to $x^*$ is always at least $\sin(\pi\sqrt{\eta L})/(\pi\sqrt{\eta L})$ times the starting
distance.** Let $E$ be a real Hilbert space and $f : E \to \mathbb R$ a function whose gradient
$\nabla f$, taken to be $0$ where $f$ is not differentiable, is $L$-Lipschitz, and let $x^* \in E$
with $\nabla f(x^*) = 0$. For a real number $\eta$ and $x_0 \in E$, let
$x_{k+1} = x_k - \frac{\eta}{(k+1)^2} \nabla f(x_k)$. Then:

1. if $\eta \ge 0$ and $\eta L \le 1$, then
   $\sin(\pi \sqrt{\eta L}) \, \|x_0 - x^*\| \le \pi \sqrt{\eta L} \, \|x_t - x^*\|$ for every $t$;
2. if $\eta \ge 0$ and $\eta L < 1$, then there is $c > 0$ with
   $c \, \|x_0 - x^*\| \le \|x_t - x^*\|$ for every $t$;
3. for every real $\eta$ the iterates $x_t$ converge.

Source: derived here, with Euler's product formula
$\pi a \prod_{k \ge 1} (1 - a^2/k^2) = \sin(\pi a)$. -/
theorem summable_steps_lower_bound {f : E → ℝ} {L : NNReal} (hf : LipschitzWith L (gradient f))
    {xs : E} (hxs : gradient f xs = 0) (η : ℝ) (x₀ : E) :
    (0 ≤ η → η * L ≤ 1 → ∀ t, sin (π * √(η * L)) * ‖x₀ - xs‖ ≤
      π * √(η * L) * ‖gradientDescentTrajectory f (fun k => η / (k + 1) ^ 2) x₀ t - xs‖) ∧
    (0 ≤ η → η * L < 1 → ∃ c > 0, ∀ t, c * ‖x₀ - xs‖ ≤
      ‖gradientDescentTrajectory f (fun k => η / (k + 1) ^ 2) x₀ t - xs‖) ∧
    ∃ x, Tendsto (gradientDescentTrajectory f (fun k => η / (k + 1) ^ 2) x₀) atTop (𝓝 x) := by
  set x := gradientDescentTrajectory f (fun k => η / (k + 1) ^ 2) x₀ with hxdef
  have hstep : ∀ t, ‖x t - xs‖ - |η / ((t : ℝ) + 1) ^ 2| * L * ‖x t - xs‖ ≤ ‖x (t + 1) - xs‖ ∧
      ‖x (t + 1) - xs‖ ≤ ‖x t - xs‖ + |η / ((t : ℝ) + 1) ^ 2| * L * ‖x t - xs‖ := by
    intro t
    rw [hxdef, gradientDescentTrajectory_succ, ← hxdef]
    exact step_bounds hf hxs _ (x t)
  -- The distance is at least the partial product times the starting distance.
  have hprod : 0 ≤ η → η * L ≤ 1 → ∀ t,
      (∏ k ∈ Finset.range t, (1 - η * L / ((k : ℝ) + 1) ^ 2)) * ‖x₀ - xs‖ ≤ ‖x t - xs‖ := by
    intro hη hηL t
    induction t with
    | zero => simp [hxdef]
    | succ t ih =>
      rw [Finset.prod_range_succ]
      have hfac := factor_mem (mul_nonneg hη L.coe_nonneg) hηL t
      have h1 := (hstep t).1
      rw [abs_of_nonneg (by positivity)] at h1
      calc (∏ k ∈ Finset.range t, (1 - η * L / ((k : ℝ) + 1) ^ 2)) *
            (1 - η * L / ((t : ℝ) + 1) ^ 2) * ‖x₀ - xs‖
          = (1 - η * L / ((t : ℝ) + 1) ^ 2) *
              ((∏ k ∈ Finset.range t, (1 - η * L / ((k : ℝ) + 1) ^ 2)) * ‖x₀ - xs‖) := by
            ring
        _ ≤ (1 - η * L / ((t : ℝ) + 1) ^ 2) * ‖x t - xs‖ :=
            mul_le_mul_of_nonneg_left ih hfac.1
        _ = ‖x t - xs‖ - η / ((t : ℝ) + 1) ^ 2 * L * ‖x t - xs‖ := by ring
        _ ≤ ‖x (t + 1) - xs‖ := h1
  have hsinb : 0 ≤ η → η * L ≤ 1 → ∀ t, sin (π * √(η * L)) * ‖x₀ - xs‖ ≤
      π * √(η * L) * ‖x t - xs‖ := by
    intro hη hηL t
    have hsin := sin_le_mul_prod (mul_nonneg hη L.coe_nonneg) hηL t
    calc sin (π * √(η * L)) * ‖x₀ - xs‖
        ≤ π * √(η * L) * (∏ k ∈ Finset.range t, (1 - η * L / ((k : ℝ) + 1) ^ 2)) *
            ‖x₀ - xs‖ := mul_le_mul_of_nonneg_right hsin (norm_nonneg _)
      _ = π * √(η * L) * ((∏ k ∈ Finset.range t, (1 - η * L / ((k : ℝ) + 1) ^ 2)) *
            ‖x₀ - xs‖) := by ring
      _ ≤ π * √(η * L) * ‖x t - xs‖ :=
          mul_le_mul_of_nonneg_left (hprod hη hηL t) (by positivity)
  refine ⟨hsinb, fun hη hηL => ?_, ?_⟩
  · rcases (mul_nonneg hη L.coe_nonneg).eq_or_lt with h0 | h0
    · -- Without a move, the distance stays the same.
      refine ⟨1, one_pos, fun t => ?_⟩
      have := hprod hη hηL.le t
      simpa [← h0] using this
    · -- Otherwise the constant is the value of Euler's product.
      have hsq : 0 < √(η * L) := Real.sqrt_pos.2 h0
      have hsq1 : √(η * L) < 1 := by
        rw [Real.sqrt_lt' one_pos]
        simpa using hηL
      have hpi : 0 < π * √(η * L) := mul_pos Real.pi_pos hsq
      refine ⟨sin (π * √(η * L)) / (π * √(η * L)),
        div_pos (Real.sin_pos_of_pos_of_lt_pi hpi (by nlinarith [Real.pi_pos])) hpi,
        fun t => ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ hpi, mul_comm _ (π * √(η * L))]
      exact hsinb hη hηL.le t
  · -- The iterates stay bounded, and their steps have a finite sum.
    set a : ℕ → ℝ := fun k => |η / ((k : ℝ) + 1) ^ 2| * L
    have ha0 : ∀ k, 0 ≤ a k := fun k => mul_nonneg (abs_nonneg _) L.coe_nonneg
    have hasum : Summable a := ((summable_steps η).abs).mul_right _
    set C := Real.exp (∑' k, a k) * ‖x₀ - xs‖
    have hbound : ∀ t, ‖x t - xs‖ ≤ Real.exp (∑ k ∈ Finset.range t, a k) * ‖x₀ - xs‖ := by
      intro t
      induction t with
      | zero => simp [hxdef]
      | succ t ih =>
        rw [Finset.sum_range_succ, Real.exp_add]
        have h1 := (hstep t).2
        have h2 : 1 + a t ≤ Real.exp (a t) := by linarith [Real.add_one_le_exp (a t)]
        calc ‖x (t + 1) - xs‖ ≤ (1 + a t) * ‖x t - xs‖ := by simp only [a] at h1 ⊢; linarith
          _ ≤ Real.exp (a t) * (Real.exp (∑ k ∈ Finset.range t, a k) * ‖x₀ - xs‖) :=
              mul_le_mul h2 ih (norm_nonneg _) (Real.exp_pos _).le
          _ = _ := by ring
    have hC : ∀ t, ‖x t - xs‖ ≤ C := fun t =>
      (hbound t).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (hasum.sum_le_tsum _ (fun k _ => ha0 k))) (norm_nonneg _))
    have hdist : ∀ t, dist (x t) (x t.succ) ≤ a t * C := by
      intro t
      have h := (hstep t)
      rw [dist_comm, dist_eq_norm]
      have heq : x (t + 1) - x t = (x (t + 1) - xs) - (x t - xs) := by abel
      rw [Nat.succ_eq_add_one, heq]
      have hx : x (t + 1) - xs = x t - (η / ((t : ℝ) + 1) ^ 2) • gradient f (x t) - xs := by
        rw [hxdef, gradientDescentTrajectory_succ]
      have hg : ‖gradient f (x t)‖ ≤ L * ‖x t - xs‖ := by
        have := hf.dist_le_mul (x t) xs
        rwa [dist_eq_norm, dist_eq_norm, hxs, sub_zero] at this
      calc ‖(x (t + 1) - xs) - (x t - xs)‖ = ‖(η / ((t : ℝ) + 1) ^ 2) • gradient f (x t)‖ := by
            rw [hx, show x t - (η / ((t : ℝ) + 1) ^ 2) • gradient f (x t) - xs - (x t - xs) =
              -((η / ((t : ℝ) + 1) ^ 2) • gradient f (x t)) by abel, norm_neg]
        _ = |η / ((t : ℝ) + 1) ^ 2| * ‖gradient f (x t)‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |η / ((t : ℝ) + 1) ^ 2| * (L * C) :=
            mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left (hC t)
              L.coe_nonneg)) (abs_nonneg _)
        _ = a t * C := by simp only [a]; ring
    exact cauchySeq_tendsto_of_complete
      (cauchySeq_of_dist_le_of_summable _ hdist (hasum.mul_right C))

/-- **On $\frac h2 \|x - x^*\|^2$, gradient descent with the steps $\eta/(k+1)^2$ satisfies
$\pi\sqrt{\eta h} \, (x_t - x^*) \to \sin(\pi\sqrt{\eta h}) \, (x_0 - x^*)$ for $\eta h \ge 0$, and
it reaches $x^*$ exactly when $x_0 = x^*$ or $\eta h$ is the square of a positive integer.** Let $E$
be a real Hilbert space, $h$ and $\eta$ real numbers, $x^*, x_0 \in E$,
$f(x) = \frac h2 \|x - x^*\|^2$, whose gradient is $h \, (x - x^*)$, and
$x_{k+1} = x_k - \frac{\eta}{(k+1)^2} \nabla f(x_k)$. Then:

1. if $\eta h \ge 0$, then
   $\pi \sqrt{\eta h} \, (x_t - x^*) \to \sin(\pi \sqrt{\eta h}) \, (x_0 - x^*)$ as $t \to \infty$;
2. $x_t = x^*$ for some $t$ if and only if $x_0 = x^*$ or $\eta h = k^2$ for an integer $k \ge 1$.

Source: derived here, with Euler's product formula
$\pi a \prod_{k \ge 1} (1 - a^2/k^2) = \sin(\pi a)$. -/
theorem summable_steps_quadratic (h η : ℝ) (xs x₀ : E) :
    (0 ≤ η * h → Tendsto (fun t => (π * √(η * h)) •
      (gradientDescentTrajectory (fun x => h / 2 * ‖x - xs‖ ^ 2) (fun k => η / (k + 1) ^ 2)
        x₀ t - xs)) atTop (𝓝 (sin (π * √(η * h)) • (x₀ - xs)))) ∧
    ((∃ t, gradientDescentTrajectory (fun x => h / 2 * ‖x - xs‖ ^ 2)
        (fun k => η / (k + 1) ^ 2) x₀ t = xs) ↔ x₀ = xs ∨ ∃ k : ℕ, 0 < k ∧ η * h = k ^ 2) := by
  set x := gradientDescentTrajectory (fun x => h / 2 * ‖x - xs‖ ^ 2)
    (fun k => η / (k + 1) ^ 2) x₀ with hxdef
  -- The error after `t` steps is the partial product times the first error.
  have hx : ∀ t, x t - xs =
      (∏ k ∈ Finset.range t, (1 - η * h / ((k : ℝ) + 1) ^ 2)) • (x₀ - xs) := by
    intro t
    induction t with
    | zero => simp [hxdef]
    | succ t ih =>
      have hs : x (t + 1) = x t - (η / ((t : ℝ) + 1) ^ 2) • (h • (x t - xs)) := by
        rw [hxdef, gradientDescentTrajectory_succ, ← hxdef, gradient_quadratic]
      rw [hs, Finset.prod_range_succ, mul_comm, mul_smul, ← ih, smul_smul, sub_right_comm,
        show (1 - η * h / ((t : ℝ) + 1) ^ 2) = 1 - η / ((t : ℝ) + 1) ^ 2 * h by ring,
        sub_smul, one_smul]
  refine ⟨fun hηh => ?_, ?_⟩
  · have hE := Real.tendsto_euler_sin_prod (√(η * h))
    rw [Real.sq_sqrt hηh] at hE
    refine (hE.smul_const (x₀ - xs)).congr fun t => ?_
    rw [hx t, smul_smul]
  · constructor
    · rintro ⟨t, ht⟩
      have h0 : x t - xs = 0 := by rw [ht, sub_self]
      rw [hx t, smul_eq_zero] at h0
      rcases h0 with h0 | h0
      · obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h0
        right
        refine ⟨k + 1, Nat.succ_pos k, ?_⟩
        have hpos : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
        field_simp at hk
        push_cast
        linarith
      · left
        exact sub_eq_zero.1 h0
    · rintro (h0 | ⟨k, hk, hηh⟩)
      · exact ⟨0, by simp [hxdef, h0]⟩
      · refine ⟨k, ?_⟩
        rw [← sub_eq_zero, hx k]
        apply smul_eq_zero_of_left
        apply Finset.prod_eq_zero (i := k - 1) (Finset.mem_range.2 (by omega))
        have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = k := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [hk1, hηh]
        have hk0 : (k : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp
        ring

end MathlibExt.Analysis.Convex.GradientDescentSummableSteps
