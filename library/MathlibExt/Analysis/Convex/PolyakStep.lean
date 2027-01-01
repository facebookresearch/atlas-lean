/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Polyak steps for convex minimization with known minimum values

For a function $f$ on a real inner product space with a chosen subgradient $g(x)$ at every point,
meaning $f(y) \ge f(x) + \langle g(x), y - x \rangle$ for all $x$ and $y$, and a minimizer $x^*$,
the Polyak step

$$x^+ = x - \frac{f(x) - f(x^*)}{\|g(x)\|^2}\, g(x),$$

with $x^+ = x$ when $g(x) = 0$, uses the optimal value $f(x^*)$ and no other constant. For $T \ge
1$, the same rule gives the best-iterate rate $G \|x_0 - x^*\| / \sqrt{T}$ when the subgradients are
bounded by $G$, the rate $2 L \|x_0 - x^*\|^2 / T$ when $f$ is $L$-smooth, and a linear rate when
$f$ is also strongly convex, without knowing $G$, $L$ or the strong convexity constant. For a finite
nonempty mean of smooth convex functions with a common minimizer, the step on a uniformly drawn
function keeps the smooth rate in mean.

* `polyakStep`, `polyakIterate`: the Polyak step and its iterates.
* `lipschitz_rate`: with subgradients bounded by $G$ along $T \ge 1$ iterates, the least value
  among them is within $G \|x_0 - x^*\| / \sqrt{T}$ of the optimum.
* `smooth_rate`: for a convex $L$-smooth $f$ with $L > 0$ and a minimizer, the gaps of the iterates
  sum to at most $2 L \|x_0 - x^*\|^2$.
* `strongly_convex_rate`: for a $\mu$-strongly convex and $L$-smooth $f$, the squared distance to
  the minimizer shrinks at least by the factor $1 - \mu / (4L)$ at every step.
* `stochasticIterate`: the iterates of the Polyak step on functions $f_i$ drawn along a list.
* `stochastic_rate`: for a mean $F$ of finitely many, at least one, convex $L$-smooth functions
  $f_i$ with $L > 0$ and a common minimizer, one step on a uniformly drawn $f_i$ lowers the mean
  squared distance to the minimizer by at least $(F(x) - F(x^*)) / (2L)$, and over $T$ independent
  uniform draws the mean of the summed gaps of $F$ is at most $2 L \|x_0 - x^*\|^2$.

## References

* B. T. Polyak, *Introduction to Optimization*, Optimization Software, 1987.
* E. Hazan and S. Kakade, *Revisiting the Polyak step size*, preprint, 2019.
* N. Loizou, S. Vaswani, I. Laradji and S. Lacoste-Julien, *Stochastic Polyak step-size for SGD: an
  adaptive learning rate for fast convergence*, International Conference on Artificial Intelligence
  and Statistics, 2021.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.PolyakStep

open Finset Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The Polyak step $x - \frac{f(x) - f^*}{\|g(x)\|^2}\, g(x)$, with $x$ itself when
$g(x) = 0$.** For a real function $f$ on a real inner product space, a map $g$ of the space to
itself, a real number $f^*$ and a point $x$, the step is
$x - \frac{f(x) - f^*}{\|g(x)\|^2}\, g(x)$; when $g(x) = 0$ the coefficient is $0$ by Lean's
convention $a / 0 = 0$, and the step is $x$. It is meant for $g(x)$ a subgradient of $f$ at $x$ and
$f^*$ the least value of $f$; the formula does not assume this.

Source: B. T. Polyak, *Introduction to Optimization*, Optimization Software, 1987. -/
noncomputable def polyakStep (f : E → ℝ) (g : E → E) (fstar : ℝ) (x : E) : E :=
  x - ((f x - fstar) / ‖g x‖ ^ 2) • g x

/-- **The iterates $x_0, x_1, \dots$ of the Polyak step from $x_0$.** For $f$, $g$, $f^*$ as in the
Polyak step and a start $x_0$, $x_{t+1}$ is the Polyak step from $x_t$.

Source: B. T. Polyak, *Introduction to Optimization*, Optimization Software, 1987. -/
noncomputable def polyakIterate (f : E → ℝ) (g : E → E) (fstar : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => polyakStep f g fstar (polyakIterate f g fstar x₀ t)

-- A zero subgradient at `x` puts `x` at the optimal value.
private theorem gap_eq_zero_of_g {f : E → ℝ} {g : E → E} {xs x : E}
    (hsub : ∀ x y, f x + ⟪g x, y - x⟫ ≤ f y) (hmin : ∀ x, f xs ≤ f x) (hg : g x = 0) :
    f x - f xs = 0 := by
  have h := hsub x xs
  rw [hg, inner_zero_left, add_zero] at h
  linarith [hmin x]

-- The squared distance decreases by at least the squared gap over the squared subgradient norm.
private theorem fejer {f : E → ℝ} {g : E → E} {xs : E}
    (hsub : ∀ x y, f x + ⟪g x, y - x⟫ ≤ f y) (hmin : ∀ x, f xs ≤ f x) (x : E) :
    ‖polyakStep f g (f xs) x - xs‖ ^ 2 ≤ ‖x - xs‖ ^ 2 - (f x - f xs) ^ 2 / ‖g x‖ ^ 2 := by
  by_cases hg : g x = 0
  · simp [polyakStep, hg]
  have hn : 0 < ‖g x‖ ^ 2 := by positivity
  set c := f x - f xs with hc
  set a := c / ‖g x‖ ^ 2 with ha
  have hc0 : 0 ≤ c := sub_nonneg.2 (hmin x)
  have ha0 : 0 ≤ a := div_nonneg hc0 hn.le
  have h1 : c ≤ ⟪x - xs, g x⟫ := by
    have h := hsub x xs
    rw [real_inner_comm, ← neg_sub x xs, inner_neg_left] at h
    linarith
  have hstep : polyakStep f g (f xs) x - xs = (x - xs) - a • g x := by
    simp only [polyakStep, ha, hc]
    abel
  have hac : a * ‖g x‖ ^ 2 = c := div_mul_cancel₀ c hn.ne'
  have hcc : c ^ 2 / ‖g x‖ ^ 2 = a * c := by rw [ha]; ring
  rw [hstep, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, hcc]
  have : a ^ 2 * ‖g x‖ ^ 2 = a * c := by rw [← hac]; ring
  nlinarith [mul_le_mul_of_nonneg_left h1 ha0]

-- Summed over `T` steps, the squared gaps over the squared subgradient norms are at most the
-- squared starting distance.
private theorem sum_fejer {f : E → ℝ} {g : E → E} {xs : E}
    (hsub : ∀ x y, f x + ⟪g x, y - x⟫ ≤ f y) (hmin : ∀ x, f xs ≤ f x) (x₀ : E) (T : ℕ) :
    ∑ t ∈ range T, (f (polyakIterate f g (f xs) x₀ t) - f xs) ^ 2 /
        ‖g (polyakIterate f g (f xs) x₀ t)‖ ^ 2 ≤ ‖x₀ - xs‖ ^ 2 := by
  have key : ∀ T, ∑ t ∈ range T, (f (polyakIterate f g (f xs) x₀ t) - f xs) ^ 2 /
      ‖g (polyakIterate f g (f xs) x₀ t)‖ ^ 2 + ‖polyakIterate f g (f xs) x₀ T - xs‖ ^ 2 ≤
        ‖x₀ - xs‖ ^ 2 := by
    intro T
    induction T with
    | zero => simp [polyakIterate]
    | succ T ih =>
      rw [sum_range_succ]
      have := fejer hsub hmin (polyakIterate f g (f xs) x₀ T)
      simp only [polyakIterate] at this ⊢
      linarith
  linarith [key T, sq_nonneg ‖polyakIterate f g (f xs) x₀ T - xs‖]

-- Smoothness bounds the squared subgradient norm by twice `L` times the gap.
private theorem sq_norm_le {f : E → ℝ} {g : E → E} {xs : E} {L : ℝ} (hL : 0 < L)
    (hsmooth : ∀ x y, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2) (hmin : ∀ x, f xs ≤ f x)
    (x : E) : ‖g x‖ ^ 2 ≤ 2 * L * (f x - f xs) := by
  have h := hsmooth x (x - (1 / L) • g x)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hL), mul_pow] at h
  have h2 := hmin (x - (1 / L) • g x)
  have : L / 2 * ((1 / L) ^ 2 * ‖g x‖ ^ 2) = ‖g x‖ ^ 2 / (2 * L) := by field_simp
  rw [this] at h
  have h3 : 1 / L * ‖g x‖ ^ 2 - ‖g x‖ ^ 2 / (2 * L) = ‖g x‖ ^ 2 / (2 * L) := by field_simp; ring
  have h4 : ‖g x‖ ^ 2 / (2 * L) ≤ f x - f xs := by linarith
  rwa [div_le_iff₀ (by positivity), mul_comm] at h4

-- For a smooth function the gap is at most twice `L` times the squared gap over the squared
-- subgradient norm.
private theorem gap_le {f : E → ℝ} {g : E → E} {xs : E} {L : ℝ} (hL : 0 < L)
    (hsub : ∀ x y, f x + ⟪g x, y - x⟫ ≤ f y)
    (hsmooth : ∀ x y, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2) (hmin : ∀ x, f xs ≤ f x)
    (x : E) : f x - f xs ≤ 2 * L * ((f x - f xs) ^ 2 / ‖g x‖ ^ 2) := by
  by_cases hg : g x = 0
  · rw [gap_eq_zero_of_g hsub hmin hg]
    simp
  have hn : 0 < ‖g x‖ ^ 2 := by positivity
  have hc0 : 0 ≤ f x - f xs := sub_nonneg.2 (hmin x)
  have h := sq_norm_le hL hsmooth hmin x
  rw [mul_div_assoc', le_div_iff₀ hn]
  nlinarith

/-- **With subgradients bounded by $G$ along $T \ge 1$ iterates, the least value among the first $T$
iterates of the Polyak step is within $G \|x_0 - x^*\| / \sqrt{T}$ of the optimum.** Let $f$ be a
real function on a real inner product space and $g$ a map with
$f(y) \ge f(x) + \langle g(x), y - x \rangle$ for all $x$ and $y$, the only convexity assumption,
and let $x^*$ minimize $f$. For a start $x_0$, $T \ge 1$ and a real $G$ with $\|g(x_t)\| \le G$
for every $t < T$, the iterates of the Polyak step with $f^* = f(x^*)$ satisfy

$$\min_{t < T} f(x_t) - f(x^*) \le \frac{G\, \|x_0 - x^*\|}{\sqrt{T}}.$$

Source: B. T. Polyak, *Introduction to Optimization*, Optimization Software, 1987; derived here:
this statement. -/
theorem lipschitz_rate {f : E → ℝ} {g : E → E} {xs : E}
    (hsub : ∀ x y, f x + ⟪g x, y - x⟫ ≤ f y) (hmin : ∀ x, f xs ≤ f x) (x₀ : E) {T : ℕ}
    (hT : 0 < T) {G : ℝ} (hG : ∀ t < T, ‖g (polyakIterate f g (f xs) x₀ t)‖ ≤ G) :
    (range T).inf' (nonempty_range_iff.2 hT.ne') (fun t => f (polyakIterate f g (f xs) x₀ t)) -
      f xs ≤ G * ‖x₀ - xs‖ / √T := by
  set x := polyakIterate f g (f xs) x₀ with hx
  set m := (range T).inf' (nonempty_range_iff.2 hT.ne') (fun t => f (x t)) - f xs with hm
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 hT)
  obtain ⟨t₀, ht₀, hmt₀⟩ := exists_mem_eq_inf' (nonempty_range_iff.2 hT.ne') (fun t => f (x t))
  have hm0 : 0 ≤ m := by rw [hm, hmt₀]; exact sub_nonneg.2 (hmin _)
  have hmt : ∀ t ∈ range T, m ≤ f (x t) - f xs := fun t ht => by
    rw [hm]
    exact sub_le_sub_right (inf'_le _ ht) _
  have hterm : ∀ t ∈ range T, m ^ 2 ≤ G ^ 2 * ((f (x t) - f xs) ^ 2 / ‖g (x t)‖ ^ 2) := by
    intro t ht
    have h1 : m ^ 2 ≤ (f (x t) - f xs) ^ 2 := pow_le_pow_left₀ hm0 (hmt t ht) 2
    by_cases hg : g (x t) = 0
    · have := gap_eq_zero_of_g hsub hmin hg
      rw [this] at h1 ⊢
      simpa using h1
    have hn : 0 < ‖g (x t)‖ ^ 2 := by positivity
    have hnG : ‖g (x t)‖ ^ 2 ≤ G ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hG t (mem_range.1 ht)) 2
    calc m ^ 2 ≤ (f (x t) - f xs) ^ 2 := h1
      _ = ‖g (x t)‖ ^ 2 * ((f (x t) - f xs) ^ 2 / ‖g (x t)‖ ^ 2) := by field_simp
      _ ≤ G ^ 2 * ((f (x t) - f xs) ^ 2 / ‖g (x t)‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hnG (by positivity)
  have hsum := sum_le_sum hterm
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hsum
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hfin : (T : ℝ) * m ^ 2 ≤ (G * ‖x₀ - xs‖) ^ 2 := by
    rw [mul_pow]
    exact hsum.trans (mul_le_mul_of_nonneg_left (sum_fejer hsub hmin x₀ T) (sq_nonneg G))
  have hsq : (m * √T) ^ 2 ≤ (G * ‖x₀ - xs‖) ^ 2 := by
    rw [mul_pow, sq_sqrt hT'.le, mul_comm]
    exact hfin
  have hle : m * √T ≤ G * ‖x₀ - xs‖ :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  rwa [le_div_iff₀ (sqrt_pos.2 hT')]

/-- **For a convex $L$-smooth function with $L>0$ and a minimizer $x^*$, Polyak iterates have summed
gaps at most $2L\|x_0-x^*\|^2$ and best gap at most $2L\|x_0-x^*\|^2/T$ for $T\ge1$; the step does
not use $L$.** Let $f$ be a real function on a real inner product space and $g$ a map with
$f(y) \ge f(x) + \langle g(x), y - x \rangle$ and
$f(y) \le f(x) + \langle g(x), y - x \rangle + \frac{L}{2} \|y - x\|^2$ for all $x$ and $y$, where
$L > 0$, and let $x^*$ minimize $f$. For every start $x_0$ and every $T$, the iterates of the Polyak
step with $f^* = f(x^*)$ satisfy

$$\sum_{t < T} \bigl(f(x_t) - f(x^*)\bigr) \le 2 L \|x_0 - x^*\|^2,$$

and for $T \ge 1$, $\min_{t < T} f(x_t) - f(x^*) \le 2 L \|x_0 - x^*\|^2 / T$.

Source: in substance, E. Hazan and S. Kakade, *Revisiting the Polyak step size*, preprint, 2019;
derived here: this statement. -/
theorem smooth_rate {f : E → ℝ} {g : E → E} {xs : E} {L : ℝ} (hL : 0 < L)
    (hsub : ∀ x y, f x + ⟪g x, y - x⟫ ≤ f y)
    (hsmooth : ∀ x y, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2) (hmin : ∀ x, f xs ≤ f x)
    (x₀ : E) (T : ℕ) :
    ∑ t ∈ range T, (f (polyakIterate f g (f xs) x₀ t) - f xs) ≤ 2 * L * ‖x₀ - xs‖ ^ 2 ∧
      ∀ hT : 0 < T,
        (range T).inf' (nonempty_range_iff.2 hT.ne')
            (fun t => f (polyakIterate f g (f xs) x₀ t)) - f xs ≤ 2 * L * ‖x₀ - xs‖ ^ 2 / T := by
  set x := polyakIterate f g (f xs) x₀ with hx
  have hsum : ∑ t ∈ range T, (f (x t) - f xs) ≤ 2 * L * ‖x₀ - xs‖ ^ 2 := by
    calc ∑ t ∈ range T, (f (x t) - f xs)
        ≤ ∑ t ∈ range T, 2 * L * ((f (x t) - f xs) ^ 2 / ‖g (x t)‖ ^ 2) :=
          sum_le_sum fun t _ => gap_le hL hsub hsmooth hmin (x t)
      _ = 2 * L * ∑ t ∈ range T, (f (x t) - f xs) ^ 2 / ‖g (x t)‖ ^ 2 := by rw [mul_sum]
      _ ≤ 2 * L * ‖x₀ - xs‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_fejer hsub hmin x₀ T) (by positivity)
  refine ⟨hsum, fun hT => ?_⟩
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hmt : ∀ t ∈ range T,
      (range T).inf' (nonempty_range_iff.2 hT.ne') (fun t => f (x t)) - f xs ≤ f (x t) - f xs :=
    fun t ht => sub_le_sub_right (inf'_le _ ht) _
  have := (sum_le_sum hmt).trans hsum
  rw [sum_const, card_range, nsmul_eq_mul] at this
  rw [le_div_iff₀ hT', mul_comm]
  exact this

/-- **For a $\mu$-strongly convex and $L$-smooth function, every step of the Polyak step multiplies
the squared distance to the minimizer by at most $1 - \mu / (4L)$; the step does not use $\mu$ or
$L$.** Let $f$ be a real function on a real inner product space and $g$ a map with
$f(y) \ge f(x) + \langle g(x), y - x \rangle + \frac{\mu}{2} \|y - x\|^2$ and
$f(y) \le f(x) + \langle g(x), y - x \rangle + \frac{L}{2} \|y - x\|^2$ for all $x$ and $y$, where
$\mu > 0$ and $L > 0$, and let $x^*$ minimize $f$. For every start $x_0$ and every $t$, the
iterates of the Polyak step with $f^* = f(x^*)$ satisfy

$$\|x_t - x^*\|^2 \le \Bigl(1 - \frac{\mu}{4L}\Bigr)^t \|x_0 - x^*\|^2.$$

Source: in substance, E. Hazan and S. Kakade, *Revisiting the Polyak step size*, preprint, 2019;
derived here: this statement. -/
theorem strongly_convex_rate {f : E → ℝ} {g : E → E} {xs : E} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hstrong : ∀ x y, f x + ⟪g x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (hsmooth : ∀ x y, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2) (hmin : ∀ x, f xs ≤ f x)
    (x₀ : E) (t : ℕ) :
    ‖polyakIterate f g (f xs) x₀ t - xs‖ ^ 2 ≤ (1 - μ / (4 * L)) ^ t * ‖x₀ - xs‖ ^ 2 := by
  have hsub : ∀ x y, f x + ⟪g x, y - x⟫ ≤ f y := fun x y => by
    have := hstrong x y
    nlinarith [sq_nonneg ‖y - x‖]
  have hgs : g xs = 0 := by
    have := sq_norm_le hL hsmooth hmin xs
    rw [sub_self, mul_zero] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
  -- the gap is at least `μ / 2` times the squared distance
  have hgap : ∀ x, μ / 2 * ‖x - xs‖ ^ 2 ≤ f x - f xs := fun x => by
    have := hstrong xs x
    rw [hgs, inner_zero_left, add_zero] at this
    linarith
  -- one step
  have hstep : ∀ x, ‖polyakStep f g (f xs) x - xs‖ ^ 2 ≤ (1 - μ / (4 * L)) * ‖x - xs‖ ^ 2 := by
    intro x
    have h1 := fejer hsub hmin x
    have h2 := gap_le hL hsub hsmooth hmin x
    have h3 := hgap x
    have h4 : (f x - f xs) / (2 * L) ≤ (f x - f xs) ^ 2 / ‖g x‖ ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h5 : μ / (4 * L) * ‖x - xs‖ ^ 2 ≤ (f x - f xs) / (2 * L) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    nlinarith
  -- the factor is nonnegative unless every vector is zero
  by_cases hE : ∃ v : E, v ≠ 0
  · obtain ⟨v, hv⟩ := hE
    have hμL : μ ≤ L := by
      have h1 := hstrong 0 v
      have h2 := hsmooth 0 v
      have hv2 : 0 < ‖v - 0‖ ^ 2 := by rw [sub_zero]; positivity
      nlinarith
    have hc : 0 ≤ 1 - μ / (4 * L) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    induction t with
    | zero => simp [polyakIterate]
    | succ t ih =>
      calc ‖polyakIterate f g (f xs) x₀ (t + 1) - xs‖ ^ 2
          ≤ (1 - μ / (4 * L)) * ‖polyakIterate f g (f xs) x₀ t - xs‖ ^ 2 := hstep _
        _ ≤ (1 - μ / (4 * L)) * ((1 - μ / (4 * L)) ^ t * ‖x₀ - xs‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih hc
        _ = (1 - μ / (4 * L)) ^ (t + 1) * ‖x₀ - xs‖ ^ 2 := by ring
  · push Not at hE
    rw [hE (polyakIterate f g (f xs) x₀ t - xs), hE (x₀ - xs)]
    simp

/-- **The iterates of the Polyak step on functions $f_i$ drawn along a list of indices.** For real
functions $f_i$ on a real inner product space, maps $g_i$, reals $f_i^*$, a start $x_0$, a list
$i_0, i_1, \dots$ of indices and $t$, the iterate $x_t$ applies to $x_0$ the Polyak steps of
$f_{i_0}, \dots, f_{i_{t-1}}$ in turn, each with its own $g_i$ and $f_i^*$; past the end of the list
it stays at the last iterate.

Source: in substance, N. Loizou, S. Vaswani, I. Laradji and S. Lacoste-Julien, *Stochastic Polyak
step-size for SGD*, AISTATS 2021; introduced here as notation. -/
noncomputable def stochasticIterate {ι : Type*} (f : ι → E → ℝ) (g : ι → E → E) (fstar : ι → ℝ)
    (x₀ : E) (l : List ι) (t : ℕ) : E :=
  (l.take t).foldl (fun x k => polyakStep (f k) (g k) (fstar k) x) x₀

-- The first iterate along a list is the start, and later iterates follow the first step.
private theorem stochasticIterate_cons {ι : Type*} (f : ι → E → ℝ) (g : ι → E → E)
    (fstar : ι → ℝ) (x₀ : E) (k : ι) (l : List ι) (t : ℕ) :
    stochasticIterate f g fstar x₀ (k :: l) 0 = x₀ ∧
      stochasticIterate f g fstar x₀ (k :: l) (t + 1) =
        stochasticIterate f g fstar (polyakStep (f k) (g k) (fstar k) x₀) l t := by
  simp [stochasticIterate, List.take_succ_cons]

/-- **For a finite nonempty mean $F$ of convex $L$-smooth functions with $L>0$ and a common
minimizer $x^*$, a uniformly sampled Polyak step lowers expected squared distance by at least
$(F(x)-F(x^*))/(2L)$, and the expected sum of gaps over $T$ independent draws is at most
$2L\|x_0-x^*\|^2$.** Let $\iota$ be a finite nonempty set of $n$ indices, and for each $i$ let $f_i$
be a real function on a real inner product space and $g_i$ a map with
$f_i(y) \ge f_i(x) + \langle g_i(x), y - x \rangle$ and
$f_i(y) \le f_i(x) + \langle g_i(x), y - x \rangle + \frac{L}{2} \|y - x\|^2$ for all $x$ and $y$,
where $L > 0$ (for instance the largest smoothness constant), and let $x^*$ minimize every $f_i$
(interpolation). Let $F = \frac{1}{n} \sum_i f_i$ and let the step on $f_i$ be the Polyak step of
$f_i$ with $f_i^* = f_i(x^*)$. Then:

1. for every $x$, writing $x_i^+$ for the step on $f_i$ from $x$,
   $\frac{1}{n} \sum_i \|x_i^+ - x^*\|^2 \le \|x - x^*\|^2 - \frac{F(x) - F(x^*)}{2L}$;
2. for every start $x_0$ and every $T$, with the iterates $x_t$ along $T$ independent uniform
   draws $i_0, \dots, i_{T-1}$, the mean over the $n^T$ draws of
   $\sum_{t < T} \bigl(F(x_t) - F(x^*)\bigr)$ is at most $2 L \|x_0 - x^*\|^2$.

Source: in substance, N. Loizou, S. Vaswani, I. Laradji and S. Lacoste-Julien, *Stochastic Polyak
step-size for SGD*, AISTATS 2021; derived here: this statement. -/
theorem stochastic_rate {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → E → ℝ} {g : ι → E → E}
    {xs : E} {L : ℝ} (hL : 0 < L) (hsub : ∀ k x y, f k x + ⟪g k x, y - x⟫ ≤ f k y)
    (hsmooth : ∀ k x y, f k y ≤ f k x + ⟪g k x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (hmin : ∀ k x, f k xs ≤ f k x) :
    (∀ x, (Fintype.card ι : ℝ)⁻¹ * ∑ k, ‖polyakStep (f k) (g k) (f k xs) x - xs‖ ^ 2 ≤
        ‖x - xs‖ ^ 2 -
          ((Fintype.card ι : ℝ)⁻¹ * ∑ k, f k x - (Fintype.card ι : ℝ)⁻¹ * ∑ k, f k xs) /
            (2 * L)) ∧
      ∀ (x₀ : E) (T : ℕ), ((Fintype.card ι : ℝ)⁻¹) ^ T * ∑ ω : Fin T → ι, ∑ t ∈ range T,
          ((Fintype.card ι : ℝ)⁻¹ *
              ∑ k, f k (stochasticIterate f g (fun k => f k xs) x₀ (List.ofFn ω) t) -
            (Fintype.card ι : ℝ)⁻¹ * ∑ k, f k xs) ≤ 2 * L * ‖x₀ - xs‖ ^ 2 := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set F : E → ℝ := fun x => n⁻¹ * ∑ k, f k x with hF
  -- one step on each function
  have hone : ∀ x, n⁻¹ * ∑ k, ‖polyakStep (f k) (g k) (f k xs) x - xs‖ ^ 2 ≤
      ‖x - xs‖ ^ 2 - (F x - F xs) / (2 * L) := by
    intro x
    have hi : ∀ k ∈ (univ : Finset ι), ‖polyakStep (f k) (g k) (f k xs) x - xs‖ ^ 2 ≤
        ‖x - xs‖ ^ 2 - (f k x - f k xs) / (2 * L) := by
      intro k _
      have h1 := fejer (hsub k) (hmin k) x
      have h2 := gap_le hL (hsub k) (hsmooth k) (hmin k) x
      have h4 : (f k x - f k xs) / (2 * L) ≤ (f k x - f k xs) ^ 2 / ‖g k x‖ ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hs := sum_le_sum hi
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, sum_sub_distrib] at hs
    have : F x - F xs = n⁻¹ * (∑ k, f k x - ∑ k, f k xs) := by simp only [hF]; ring
    rw [this]
    calc n⁻¹ * ∑ k, ‖polyakStep (f k) (g k) (f k xs) x - xs‖ ^ 2
        ≤ n⁻¹ * (n * ‖x - xs‖ ^ 2 - (∑ k, f k x - ∑ k, f k xs) / (2 * L)) :=
          mul_le_mul_of_nonneg_left (by rw [← hn] at hs; exact hs) (inv_nonneg.2 hn0.le)
      _ = ‖x - xs‖ ^ 2 - n⁻¹ * (∑ k, f k x - ∑ k, f k xs) / (2 * L) := by
          field_simp
  refine ⟨hone, ?_⟩
  -- the mean over `T` draws, from any start
  have key : ∀ (T : ℕ) (x : E), (n⁻¹) ^ T * ∑ ω : Fin T → ι, ∑ t ∈ range T,
      (F (stochasticIterate f g (fun k => f k xs) x (List.ofFn ω) t) - F xs) ≤
        2 * L * ‖x - xs‖ ^ 2 := by
    intro T
    induction T with
    | zero =>
      intro x
      simp only [pow_zero, univ_unique, range_zero, sum_empty, sum_const, one_mul]
      simp only [smul_zero]
      positivity
    | succ T ih =>
      intro x
      have hsplit : ∑ ω : Fin (T + 1) → ι, ∑ t ∈ range (T + 1),
          (F (stochasticIterate f g (fun k => f k xs) x (List.ofFn ω) t) - F xs) =
            ∑ k, ∑ ω : Fin T → ι, ((F x - F xs) + ∑ t ∈ range T,
              (F (stochasticIterate f g (fun k => f k xs)
                (polyakStep (f k) (g k) (f k xs) x) (List.ofFn ω) t) - F xs)) := by
        rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
        refine sum_congr rfl fun k _ => sum_congr rfl fun ω _ => ?_
        have hl : List.ofFn ((Fin.consEquiv fun _ => ι) (k, ω)) = k :: List.ofFn ω := by
          simp [Fin.consEquiv, List.ofFn_succ]
        rw [hl, sum_range_succ', (stochasticIterate_cons f g _ x k _ 0).1, add_comm]
        simp only [(stochasticIterate_cons f g _ x k _ _).2]
      rw [hsplit]
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul]
      have hih : ∀ k, (n⁻¹) ^ T * ∑ ω : Fin T → ι, ∑ t ∈ range T,
          (F (stochasticIterate f g (fun k => f k xs) (polyakStep (f k) (g k) (f k xs) x)
            (List.ofFn ω) t) - F xs) ≤
            2 * L * ‖polyakStep (f k) (g k) (f k xs) x - xs‖ ^ 2 := fun k => ih _
      have hsum := sum_le_sum fun k (_ : k ∈ (univ : Finset ι)) => hih k
      rw [← mul_sum, ← mul_sum] at hsum
      have h1 := hone x
      have hpow : (n⁻¹) ^ (T + 1) * (↑(Fintype.card ι) * (↑(Fintype.card ι ^ T) * (F x - F xs))) =
          F x - F xs := by
        push_cast
        rw [← hn, inv_pow, pow_succ]
        field_simp
      rw [mul_add, hpow]
      have : (n⁻¹) ^ (T + 1) * ∑ k, ∑ ω : Fin T → ι, ∑ t ∈ range T,
          (F (stochasticIterate f g (fun k => f k xs) (polyakStep (f k) (g k) (f k xs) x)
            (List.ofFn ω) t) - F xs) =
          n⁻¹ * ((n⁻¹) ^ T * ∑ k, ∑ ω : Fin T → ι, ∑ t ∈ range T,
            (F (stochasticIterate f g (fun k => f k xs) (polyakStep (f k) (g k) (f k xs) x)
              (List.ofFn ω) t) - F xs)) := by ring
      rw [this]
      have h2 : n⁻¹ * ((n⁻¹) ^ T * ∑ k, ∑ ω : Fin T → ι, ∑ t ∈ range T,
          (F (stochasticIterate f g (fun k => f k xs) (polyakStep (f k) (g k) (f k xs) x)
            (List.ofFn ω) t) - F xs)) ≤
          n⁻¹ * (2 * L * ∑ k, ‖polyakStep (f k) (g k) (f k xs) x - xs‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn0.le)
      have h3 : n⁻¹ * (2 * L * ∑ k, ‖polyakStep (f k) (g k) (f k xs) x - xs‖ ^ 2) =
          2 * L * (n⁻¹ * ∑ k, ‖polyakStep (f k) (g k) (f k xs) x - xs‖ ^ 2) := by ring
      have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * L)
      have h5 : 2 * L * (‖x - xs‖ ^ 2 - (F x - F xs) / (2 * L)) =
          2 * L * ‖x - xs‖ ^ 2 - (F x - F xs) := by field_simp
      linarith
  intro x₀ T
  exact key T x₀

end MathlibExt.Analysis.Convex.PolyakStep
