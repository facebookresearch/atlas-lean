/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Random and greedy coordinate descent under a Polyak–Łojasiewicz bound

For a function $f$ on $\mathbb{R}^n$, $n \ge 1$, with partial derivatives $g_j$, smooth along each
coordinate $j$ with a constant $L_j > 0$, and satisfying the Polyak–Łojasiewicz bound
$\sum_j g_j(x)^2 \ge 2 \mu (f(x) - f^*)$ for a lower bound $f^*$ of $f$, coordinate descent with
the step $1/L_j$ on coordinate $j$ converges linearly in mean. A uniformly drawn coordinate gives
the factor $1 - \mu / (n \max_j L_j)$, a coordinate drawn with probability proportional to $L_j$
gives $1 - \mu / \sum_j L_j$, and the greedy rule, a coordinate of largest $|g_j(x)|$ with a common
constant $L$, gives $1 - \mu_1 / L$, where $\mu_1$ is the constant of the same bound with the
largest square in place of the sum, $\mu / n \le \mu_1 \le \mu$. A strongly convex $f$ satisfies the
Polyak–Łojasiewicz bound.

* `coordStep`, `run`: the step on one coordinate, and the iterates along a sequence of draws.
* `uniform_rate`: a uniformly drawn coordinate, in one step and in $T$ steps.
* `weighted_rate`: a coordinate drawn with probability $L_j / \sum_k L_k$, in one and $T$ steps.
* `greedy_rate`: the greedy rule, in one step and in $T$ steps.
* `greedy_constants`: the bound with the sum and the bound with the largest square.

## References

* Y. Nesterov, *Efficiency of coordinate descent methods on huge-scale optimization problems*, SIAM
  Journal on Optimization 22 (2012).
* J. Nutini, M. Schmidt, I. H. Laradji, M. Friedlander and H. Koepke, *Coordinate descent converges
  faster with the Gauss–Southwell rule than random selection*, International Conference on Machine
  Learning, 2015.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.CoordinateDescent

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The step on coordinate $j$ with the step size $1/L_j$.** For real numbers $g_j(x)$, the
partial derivatives of a function at a point $x$ of $\mathbb{R}^\iota$, and constants $L_j$, the
step on coordinate $j$ replaces $x_j$ by $x_j - g_j(x) / L_j$ and keeps the other coordinates.

Source: Y. Nesterov, *Efficiency of coordinate descent methods on huge-scale optimization
problems*, SIAM Journal on Optimization 22 (2012). -/
noncomputable def coordStep (g : ι → (ι → ℝ) → ℝ) (L : ι → ℝ) (x : ι → ℝ) (j : ι) : ι → ℝ :=
  Function.update x j (x j - g j x / L j)

/-- **The iterates along a sequence of draws.** For a step map $S$, a point $x$ and draws
$k_0, \dots, k_{T-1}$, the point reached from $x$ by applying in turn the steps
$S(\cdot, k_0), \dots, S(\cdot, k_{T-1})$.

Source: introduced here, as notation. -/
def run {E κ : Type*} (S : E → κ → E) (x : E) {T : ℕ} (ω : Fin T → κ) : E :=
  (List.ofFn ω).foldl S x

omit [Fintype ι] in
-- One step on coordinate `j` lowers `f` by at least `g_j(x)^2 / (2 L_j)`.
private theorem descent {f : (ι → ℝ) → ℝ} {g : ι → (ι → ℝ) → ℝ} {L : ι → ℝ}
    (hL : ∀ j, 0 < L j)
    (hsmooth : ∀ x j t, f (Function.update x j (x j + t)) ≤ f x + t * g j x + L j / 2 * t ^ 2)
    (x : ι → ℝ) (j : ι) : f (coordStep g L x j) ≤ f x - g j x ^ 2 / (2 * L j) := by
  have h := hsmooth x j (-(g j x / L j))
  rw [← sub_eq_add_neg] at h
  have hl := (hL j).ne'
  calc f (coordStep g L x j) ≤ f x + -(g j x / L j) * g j x + L j / 2 * (-(g j x / L j)) ^ 2 := h
    _ = f x - g j x ^ 2 / (2 * L j) := by field_simp; ring

-- The first draw splits off the iterates.
private theorem run_cons {E κ : Type*} (S : E → κ → E) (x : E) {T : ℕ} (k : κ)
    (ω : Fin T → κ) : run S x (Fin.cons k ω) = run S (S x k) ω := by
  simp [run, List.ofFn_succ]

-- The iterates along a constant sequence of draws repeat one step.
private theorem run_const {E κ : Type*} (S : E → κ → E) (k : κ) (T : ℕ) (x : E) :
    run S x (fun _ : Fin T => k) = (fun y => S y k)^[T] x := by
  induction T generalizing x with
  | zero => rfl
  | succ T ih =>
    rw [Function.iterate_succ_apply, ← ih]
    simp [run, List.ofFn_succ]

-- From a contraction in mean of one step, the contraction in mean of `T` steps.
private theorem iterate_contract {E κ : Type*} [Fintype κ] (S : E → κ → E) (w : κ → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (V : E → ℝ) (hV : ∀ x, 0 ≤ V x) {ρ : ℝ}
    (hρ : ∀ x, ∑ k, w k * V (S x k) ≤ ρ * V x) (T : ℕ) (x : E) :
    ∑ ω : Fin T → κ, (∏ t, w (ω t)) * V (run S x ω) ≤ ρ ^ T * V x := by
  by_cases hpos : ∃ y, 0 < V y
  · obtain ⟨y, hy⟩ := hpos
    have hρ0 : 0 ≤ ρ := by
      have h1 := hρ y
      have h2 : 0 ≤ ∑ k, w k * V (S y k) := sum_nonneg fun k _ => mul_nonneg (hw0 k) (hV _)
      by_contra hneg
      push Not at hneg
      nlinarith
    induction T generalizing x with
    | zero => simp [run]
    | succ T ih =>
      rw [← (Fin.consEquiv fun _ => κ).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ, run_cons]
      calc ∑ k, ∑ ω : Fin T → κ, w k * (∏ t, w (ω t)) * V (run S (S x k) ω)
          = ∑ k, w k * ∑ ω : Fin T → κ, (∏ t, w (ω t)) * V (run S (S x k) ω) := by
            simp only [mul_sum, mul_assoc]
        _ ≤ ∑ k, w k * (ρ ^ T * V (S x k)) :=
            sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih _) (hw0 k)
        _ = ρ ^ T * ∑ k, w k * V (S x k) := by
            rw [mul_sum]
            exact sum_congr rfl fun k _ => by ring
        _ ≤ ρ ^ T * (ρ * V x) := mul_le_mul_of_nonneg_left (hρ x) (pow_nonneg hρ0 T)
        _ = ρ ^ (T + 1) * V x := by ring
  · push Not at hpos
    have hz : ∀ y, V y = 0 := fun y => le_antisymm (hpos y) (hV y)
    simp [hz]

/-- **A uniformly drawn coordinate with the step $1/L_j$ lowers $f - f^*$ in mean by the factor
$1 - \mu / (n \Lambda)$ in one step, and by its $T$-th power in $T$ independent steps, under the
Polyak–Łojasiewicz bound, where $n \ge 1$ is the number of coordinates and $\Lambda \ge L_j$ for
every $j$.** Let $\iota$ be a finite set of $n \ge 1$ coordinates, $f$ a real function on
$\mathbb{R}^\iota$ and $g_j(x)$ real numbers, the partial derivatives, with
$f(x + t e_j) \le f(x) + t\, g_j(x) + \frac{L_j}{2} t^2$ for all $x$, $j$ and real $t$, where
$L_j > 0$, and let $\Lambda \ge L_j$ for every $j$. Let $f^* \le f(x)$ for every $x$ and
$\sum_j g_j(x)^2 \ge 2 \mu (f(x) - f^*)$ for every $x$. Then:

1. for every $x$, the mean over the $n$ coordinates $j$ of $f(x_j^+) - f^*$, with $x_j^+$ the step
   on coordinate $j$, is at most $(1 - \mu / (n \Lambda))(f(x) - f^*)$;
2. for every start $x_0$ and every $T$, the mean over the $n^T$ sequences of draws of
   $f(x_T) - f^*$ is at most $(1 - \mu / (n \Lambda))^T (f(x_0) - f^*)$.

Source: in substance, Y. Nesterov, *Efficiency of coordinate descent methods on huge-scale
optimization problems*, SIAM Journal on Optimization 22 (2012); derived here: this statement. -/
theorem uniform_rate [Nonempty ι] {f : (ι → ℝ) → ℝ} {g : ι → (ι → ℝ) → ℝ} {L : ι → ℝ}
    {fstar μ Λ : ℝ} (hL : ∀ j, 0 < L j) (hΛ : ∀ j, L j ≤ Λ)
    (hsmooth : ∀ x j t, f (Function.update x j (x j + t)) ≤ f x + t * g j x + L j / 2 * t ^ 2)
    (hstar : ∀ x, fstar ≤ f x) (hPL : ∀ x, 2 * μ * (f x - fstar) ≤ ∑ j, g j x ^ 2) :
    (∀ x, (Fintype.card ι : ℝ)⁻¹ * ∑ j, (f (coordStep g L x j) - fstar) ≤
        (1 - μ / (Fintype.card ι * Λ)) * (f x - fstar)) ∧
      ∀ (T : ℕ) (x₀ : ι → ℝ), ((Fintype.card ι : ℝ)⁻¹) ^ T *
          ∑ ω : Fin T → ι, (f (run (coordStep g L) x₀ ω) - fstar) ≤
        (1 - μ / (Fintype.card ι * Λ)) ^ T * (f x₀ - fstar) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hΛ0 : 0 < Λ := (hL j₀).trans_le (hΛ j₀)
  have one : ∀ x, n⁻¹ * ∑ j, (f (coordStep g L x j) - fstar) ≤
      (1 - μ / (n * Λ)) * (f x - fstar) := by
    intro x
    have h1 : ∑ j, (f (coordStep g L x j) - fstar) ≤
        ∑ j, (f x - fstar - g j x ^ 2 / (2 * Λ)) := by
      refine sum_le_sum fun j _ => ?_
      have h := descent hL hsmooth x j
      have : g j x ^ 2 / (2 * Λ) ≤ g j x ^ 2 / (2 * L j) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by linarith [hL j]) (by linarith [hΛ j])
      linarith
    have hR : ∑ j, (f x - fstar - g j x ^ 2 / (2 * Λ)) =
        n * (f x - fstar) - (∑ j, g j x ^ 2) / (2 * Λ) := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div]
    rw [hR] at h1
    have h3 : μ * (f x - fstar) / (n * Λ) ≤ (∑ j, g j x ^ 2) / (2 * Λ) / n := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (hPL x) (mul_pos hn0 hΛ0).le]
    calc n⁻¹ * ∑ j, (f (coordStep g L x j) - fstar)
        ≤ n⁻¹ * (n * (f x - fstar) - (∑ j, g j x ^ 2) / (2 * Λ)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hn0.le)
      _ = (f x - fstar) - (∑ j, g j x ^ 2) / (2 * Λ) / n := by field_simp
      _ ≤ (f x - fstar) - μ * (f x - fstar) / (n * Λ) := by linarith
      _ = (1 - μ / (n * Λ)) * (f x - fstar) := by ring
  refine ⟨one, fun T x₀ => ?_⟩
  have h := iterate_contract (coordStep g L) (fun _ => n⁻¹) (fun _ => inv_nonneg.2 hn0.le)
    (fun x => f x - fstar) (fun x => sub_nonneg.2 (hstar x)) (fun x => by
      rw [← mul_sum]; exact one x) T x₀
  simp only [prod_const, card_univ, Fintype.card_fin, ← mul_sum] at h
  exact h

/-- **A coordinate drawn with probability $L_j / \sum_k L_k$, with the step $1/L_j$, lowers
$f - f^*$ in mean by the factor $1 - \mu / \sum_k L_k$ in one step, and by its $T$-th power in $T$
independent steps, under the Polyak–Łojasiewicz bound.** Let $\iota$ be a finite nonempty set of
coordinates, $f$ a real function on $\mathbb{R}^\iota$ and $g_j(x)$ real numbers with
$f(x + t e_j) \le f(x) + t\, g_j(x) + \frac{L_j}{2} t^2$ for all $x$, $j$ and real $t$, where
$L_j > 0$. Let $f^* \le f(x)$ and $\sum_j g_j(x)^2 \ge 2 \mu (f(x) - f^*)$ for every $x$. With
$w_j = L_j / \sum_k L_k$:

1. for every $x$, $\sum_j w_j (f(x_j^+) - f^*) \le (1 - \mu / \sum_k L_k)(f(x) - f^*)$, with
   $x_j^+$ the step on coordinate $j$;
2. for every start $x_0$ and every $T$, the mean of $f(x_T) - f^*$ over $T$ independent draws, each
   of $j$ with probability $w_j$, is at most $(1 - \mu / \sum_k L_k)^T (f(x_0) - f^*)$.

Source: in substance, Y. Nesterov, *Efficiency of coordinate descent methods on huge-scale
optimization problems*, SIAM Journal on Optimization 22 (2012); derived here: this statement. -/
theorem weighted_rate [Nonempty ι] {f : (ι → ℝ) → ℝ} {g : ι → (ι → ℝ) → ℝ} {L : ι → ℝ}
    {fstar μ : ℝ} (hL : ∀ j, 0 < L j)
    (hsmooth : ∀ x j t, f (Function.update x j (x j + t)) ≤ f x + t * g j x + L j / 2 * t ^ 2)
    (hstar : ∀ x, fstar ≤ f x) (hPL : ∀ x, 2 * μ * (f x - fstar) ≤ ∑ j, g j x ^ 2) :
    (∀ x, ∑ j, L j / (∑ k, L k) * (f (coordStep g L x j) - fstar) ≤
        (1 - μ / ∑ k, L k) * (f x - fstar)) ∧
      ∀ (T : ℕ) (x₀ : ι → ℝ), ∑ ω : Fin T → ι, (∏ t, L (ω t) / ∑ k, L k) *
          (f (run (coordStep g L) x₀ ω) - fstar) ≤ (1 - μ / ∑ k, L k) ^ T * (f x₀ - fstar) := by
  set SL := ∑ k, L k with hSL
  have hSL0 : 0 < SL := sum_pos (fun k _ => hL k) univ_nonempty
  have hw0 : ∀ j, 0 ≤ L j / SL := fun j => div_nonneg (hL j).le hSL0.le
  have one : ∀ x, ∑ j, L j / SL * (f (coordStep g L x j) - fstar) ≤
      (1 - μ / SL) * (f x - fstar) := by
    intro x
    have h1 : ∑ j, L j / SL * (f (coordStep g L x j) - fstar) ≤
        ∑ j, (L j / SL * (f x - fstar) - g j x ^ 2 / (2 * SL)) := by
      refine sum_le_sum fun j _ => ?_
      have h := descent hL hsmooth x j
      have hl := (hL j).ne'
      have hs := hSL0.ne'
      have : L j / SL * (f x - fstar - g j x ^ 2 / (2 * L j)) =
          L j / SL * (f x - fstar) - g j x ^ 2 / (2 * SL) := by field_simp
      rw [← this]
      exact mul_le_mul_of_nonneg_left (by linarith) (hw0 j)
    have hR : ∑ j, (L j / SL * (f x - fstar) - g j x ^ 2 / (2 * SL)) =
        (f x - fstar) - (∑ j, g j x ^ 2) / (2 * SL) := by
      rw [sum_sub_distrib, ← sum_mul, ← sum_div, ← hSL, div_self hSL0.ne', one_mul, ← sum_div]
    rw [hR] at h1
    have h3 : μ * (f x - fstar) / SL ≤ (∑ j, g j x ^ 2) / (2 * SL) := by
      rw [div_le_div_iff₀ hSL0 (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (hPL x) hSL0.le]
    calc ∑ j, L j / SL * (f (coordStep g L x j) - fstar)
        ≤ (f x - fstar) - (∑ j, g j x ^ 2) / (2 * SL) := h1
      _ ≤ (f x - fstar) - μ * (f x - fstar) / SL := by linarith
      _ = (1 - μ / SL) * (f x - fstar) := by ring
  exact ⟨one, fun T x₀ => iterate_contract (coordStep g L) (fun j => L j / SL) hw0
    (fun x => f x - fstar) (fun x => sub_nonneg.2 (hstar x)) one T x₀⟩

omit [Fintype ι] in
/-- **The greedy rule, a coordinate of largest $|g_j(x)|$ with ties broken in any way, with a common
constant $L$ and the step $1/L$, lowers $f - f^*$ by the factor $1 - \mu_1 / L$ at every step, where
$\max_j g_j(x)^2 \ge 2 \mu_1 (f(x) - f^*)$.** Let $\iota$ be a finite set of coordinates, $f$ a real
function on $\mathbb{R}^\iota$ and $g_j(x)$ real numbers with
$f(x + t e_j) \le f(x) + t\, g_j(x) + \frac{L}{2} t^2$ for all $x$, $j$ and real $t$, where
$L > 0$. Let $\sigma(x)$ be a coordinate with $|g_j(x)| \le |g_{\sigma(x)}(x)|$ for every $j$, and
let $f^* \le f(x)$ and $g_j(x)^2 \ge 2 \mu_1 (f(x) - f^*)$ for some $j$, for every $x$. With
$x^+$ the step on coordinate $\sigma(x)$:

1. for every $x$, $f(x^+) - f^* \le (1 - \mu_1 / L)(f(x) - f^*)$;
2. for every start $x_0$ and every $T$, the $T$-th iterate satisfies
   $f(x_T) - f^* \le (1 - \mu_1 / L)^T (f(x_0) - f^*)$.

Source: in substance, J. Nutini, M. Schmidt, I. H. Laradji, M. Friedlander and H. Koepke,
*Coordinate descent converges faster with the Gauss–Southwell rule than random selection*, ICML
2015; derived here: this statement. -/
theorem greedy_rate {f : (ι → ℝ) → ℝ} {g : ι → (ι → ℝ) → ℝ} {L fstar μ₁ : ℝ} (hL : 0 < L)
    (σ : (ι → ℝ) → ι) (hσ : ∀ x j, |g j x| ≤ |g (σ x) x|)
    (hsmooth : ∀ x j t, f (Function.update x j (x j + t)) ≤ f x + t * g j x + L / 2 * t ^ 2)
    (hstar : ∀ x, fstar ≤ f x) (hmax : ∀ x, ∃ j, 2 * μ₁ * (f x - fstar) ≤ g j x ^ 2) :
    (∀ x, f (coordStep g (fun _ => L) x (σ x)) - fstar ≤ (1 - μ₁ / L) * (f x - fstar)) ∧
      ∀ (T : ℕ) (x₀ : ι → ℝ), f ((fun x => coordStep g (fun _ => L) x (σ x))^[T] x₀) - fstar ≤
        (1 - μ₁ / L) ^ T * (f x₀ - fstar) := by
  have one : ∀ x, f (coordStep g (fun _ => L) x (σ x)) - fstar ≤ (1 - μ₁ / L) * (f x - fstar) := by
    intro x
    have h := descent (L := fun _ => L) (fun _ => hL) hsmooth x (σ x)
    obtain ⟨j, hj⟩ := hmax x
    have hσj : g j x ^ 2 ≤ g (σ x) x ^ 2 := sq_le_sq.2 (hσ x j)
    have h3 : μ₁ * (f x - fstar) / L ≤ g (σ x) x ^ 2 / (2 * L) := by
      rw [div_le_div_iff₀ hL (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (hj.trans hσj) hL.le]
    calc f (coordStep g (fun _ => L) x (σ x)) - fstar
        ≤ (f x - fstar) - g (σ x) x ^ 2 / (2 * L) := by linarith
      _ ≤ (f x - fstar) - μ₁ * (f x - fstar) / L := by linarith
      _ = (1 - μ₁ / L) * (f x - fstar) := by ring
  refine ⟨one, fun T x₀ => ?_⟩
  have h := iterate_contract (fun x (_ : Unit) => coordStep g (fun _ => L) x (σ x)) (fun _ => 1)
    (fun _ => zero_le_one) (fun x => f x - fstar) (fun x => sub_nonneg.2 (hstar x))
    (fun x => by simpa using one x) T x₀
  simpa [run_const] using h

omit [DecidableEq ι] in
/-- **The Polyak–Łojasiewicz bound with constant $\mu$, on $n \ge 1$ coordinates, gives the bound
with the largest square and the constant $\mu / n$, and the bound with the largest square and a
constant $\mu_1$ gives the Polyak–Łojasiewicz bound with $\mu_1$.** Let $\iota$ be a finite set of
$n \ge 1$ coordinates, $f$ a real function on $\mathbb{R}^\iota$, $g_j(x)$ real numbers and $f^*$
real. Then:

1. if $\sum_j g_j(x)^2 \ge 2 \mu (f(x) - f^*)$ for every $x$, then for every $x$ some coordinate
   $j$ has $g_j(x)^2 \ge 2 (\mu / n)(f(x) - f^*)$;
2. if for every $x$ some coordinate $j$ has $g_j(x)^2 \ge 2 \mu_1 (f(x) - f^*)$, then
   $\sum_j g_j(x)^2 \ge 2 \mu_1 (f(x) - f^*)$ for every $x$.

So the best constant $\mu_1$ of the greedy rule lies between $\mu / n$ and $\mu$.

Source: in substance, J. Nutini, M. Schmidt, I. H. Laradji, M. Friedlander and H. Koepke,
*Coordinate descent converges faster with the Gauss–Southwell rule than random selection*, ICML
2015; derived here: this statement. -/
theorem greedy_constants [Nonempty ι] {f : (ι → ℝ) → ℝ} {g : ι → (ι → ℝ) → ℝ} {fstar μ μ₁ : ℝ} :
    ((∀ x, 2 * μ * (f x - fstar) ≤ ∑ j, g j x ^ 2) →
        ∀ x, ∃ j, 2 * (μ / Fintype.card ι) * (f x - fstar) ≤ g j x ^ 2) ∧
      ((∀ x, ∃ j, 2 * μ₁ * (f x - fstar) ≤ g j x ^ 2) →
        ∀ x, 2 * μ₁ * (f x - fstar) ≤ ∑ j, g j x ^ 2) := by
  constructor
  · intro hPL x
    obtain ⟨j, -, hj⟩ := exists_max_image univ (fun j => g j x ^ 2) univ_nonempty
    refine ⟨j, ?_⟩
    have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hsum : ∑ k, g k x ^ 2 ≤ Fintype.card ι * g j x ^ 2 := by
      calc ∑ k, g k x ^ 2 ≤ ∑ _k : ι, g j x ^ 2 := sum_le_sum fun k _ => hj k (mem_univ k)
        _ = Fintype.card ι * g j x ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
    have := (hPL x).trans hsum
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hn0]
    linarith
  · intro hmax x
    obtain ⟨j, hj⟩ := hmax x
    exact hj.trans (single_le_sum (f := fun k => g k x ^ 2) (fun k _ => sq_nonneg _) (mem_univ j))

end MathlibExt.Analysis.Convex.CoordinateDescent
