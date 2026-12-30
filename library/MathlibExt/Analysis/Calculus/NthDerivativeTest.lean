/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import MathlibExt.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp

/-!
# The `n`-th derivative test

Let `n ≥ 1` be an integer and let `f` have differentiable derivatives `f, f', …, f^{(n-1)}` on an
open interval around `x₀` (so `f^{(n)}` exists there, but need not be continuous), with
`f^{(k)}(x₀) = 0` for `1 ≤ k < n` and `f^{(n)}(x₀) ≠ 0`. The usual statement, for `f` `n` times
continuously differentiable on the interval, is the special case. Mathlib's derivative tests
(`Mathlib/Analysis/Calculus/DerivativeTest.lean`) cover only the first and second derivatives.
This file proves the general test:

* if `n` is odd, `f` has neither a local minimum nor a local maximum at `x₀`;
* if `n` is even, `f` has a strict local minimum at `x₀` when `f^{(n)}(x₀) > 0` and a strict
  local maximum when `f^{(n)}(x₀) < 0`.

## Main results

* `exists_pos_sub_mul_pow_of_iteratedDeriv_pos`: near `x₀`, `(f x - f x₀) * (x - x₀) ^ n > 0`
  for `x ≠ x₀` when `f^{(n)}(x₀) > 0`.
* `not_isLocalMin_and_not_isLocalMax_of_iteratedDeriv_ne_zero`: the odd case.
* `isStrictLocalMin_of_iteratedDeriv_pos`, `isStrictLocalMax_of_iteratedDeriv_neg`: the even case.

## Proof

It suffices to treat a positive `n`-th derivative at `x₀`: for a negative one, apply the result to
`-f`. In the positive case, `f^{(n)}(x₀) > 0` is the derivative of `f^{(n-1)}` at `x₀`, so the
difference quotients of `f^{(n-1)}` at `x₀` are positive on a punctured ball around `x₀`; this is
the first step, and no continuity of `f^{(n)}` is needed. Going down one derivative at a time,
the mean value theorem shows that `(f^{(n-1-i)}(x) - f^{(n-1-i)}(x₀)) * (x - x₀) ^ (i + 1) > 0`
on that ball for `x ≠ x₀`; the vanishing derivatives make each step's hypothesis the previous
step's conclusion.

## References

* Jiří Lebl, *Basic Analysis I: Introduction to Real Analysis, Volume I*, version 6.3, 2026,
  Exercise 4.3.10, §4.3. <https://www.jirka.org/ra/> Lebl assumes `f` is `n` times continuously
  differentiable; that is the special case of the results here. From
  `ContDiffOn ℝ n f (Ioo a b)` the hypothesis follows by
  `ContDiffOn.differentiableOn_iteratedDerivWithin` and `iteratedDerivWithin_of_isOpen`, and from
  `ContDiff ℝ n f` by `ContDiff.differentiable_iteratedDeriv`.
-/

public section

open Filter Topology Set

/-- One step down: if `g x₀ = 0`, `g` has derivative `g'` on a ball around `x₀`, and
`g' t * (t - x₀) ^ j > 0` for `t ≠ x₀` in the ball, then `g x * (x - x₀) ^ (j + 1) > 0` for
`x ≠ x₀` in the ball. -/
private theorem pos_mul_pow_succ_of_hasDerivAt {g g' : ℝ → ℝ} {x₀ δ : ℝ} {j : ℕ}
    (hg : ∀ x ∈ Metric.ball x₀ δ, HasDerivAt g (g' x) x) (hg0 : g x₀ = 0)
    (hpos : ∀ t ∈ Metric.ball x₀ δ, t ≠ x₀ → 0 < g' t * (t - x₀) ^ j) :
    ∀ x ∈ Metric.ball x₀ δ, x ≠ x₀ → 0 < g x * (x - x₀) ^ (j + 1) := by
  intro x hx hne
  have hδ : 0 < δ := lt_of_le_of_lt dist_nonneg hx
  have hx₀ : x₀ ∈ Metric.ball x₀ δ := Metric.mem_ball_self hδ
  -- the mean value theorem gives `c` strictly between `x₀` and `x` with `g x = g' c * (x - x₀)`
  obtain ⟨c, hcball, hcne, hside, hc⟩ : ∃ c ∈ Metric.ball x₀ δ, c ≠ x₀ ∧
      0 < (c - x₀) * (x - x₀) ∧ g x = g' c * (x - x₀) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Icc x x₀ ⊆ Metric.ball x₀ δ := (convex_ball x₀ δ).ordConnected.out hx hx₀
      obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope g g' hlt
        (fun y hy => (hg y (hsub hy)).continuousAt.continuousWithinAt)
        (fun y hy => hg y (hsub (Ioo_subset_Icc_self hy)))
      refine ⟨c, hsub (Ioo_subset_Icc_self hc), hc.2.ne, ?_, ?_⟩
      · exact mul_pos_of_neg_of_neg (by linarith [hc.2]) (by linarith)
      · rw [hcd, hg0, div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.mpr hlt.ne')]
        ring
    · have hsub : Icc x₀ x ⊆ Metric.ball x₀ δ := (convex_ball x₀ δ).ordConnected.out hx₀ hx
      obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope g g' hgt
        (fun y hy => (hg y (hsub hy)).continuousAt.continuousWithinAt)
        (fun y hy => hg y (hsub (Ioo_subset_Icc_self hy)))
      refine ⟨c, hsub (Ioo_subset_Icc_self hc), hc.1.ne', ?_, ?_⟩
      · exact mul_pos (by linarith [hc.1]) (by linarith)
      · rw [hcd, hg0, div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.mpr hgt.ne')]
        ring
  have hA : 0 < g' c * (c - x₀) ^ j := hpos c hcball hcne
  have hB : 0 < ((c - x₀) * (x - x₀)) ^ j := pow_pos hside j
  have hxx : 0 < (x - x₀) * (x - x₀) := mul_self_pos.mpr (sub_ne_zero.mpr hne)
  have hcj : 0 < (c - x₀) ^ j * (c - x₀) ^ j :=
    mul_self_pos.mpr (pow_ne_zero j (sub_ne_zero.mpr hcne))
  have hprod : 0 < (g x * (x - x₀) ^ (j + 1)) * ((c - x₀) ^ j * (c - x₀) ^ j) := by
    have h := mul_pos (mul_pos hA hB) hxx
    have heq : g' c * (c - x₀) ^ j * ((c - x₀) * (x - x₀)) ^ j * ((x - x₀) * (x - x₀)) =
        (g x * (x - x₀) ^ (j + 1)) * ((c - x₀) ^ j * (c - x₀) ^ j) := by
      rw [hc, mul_pow]
      ring
    rwa [heq] at h
  exact (pos_iff_pos_of_mul_pos hprod).2 hcj

/-- **Sign of $f(x) - f(x_0)$ when the first nonvanishing derivative at $x_0$ is positive.**
Let $f \colon \mathbb{R} \to \mathbb{R}$, let $n \ge 1$ be a natural number, and let $x_0$ lie in
an open interval $(a, b)$ on which the derivatives $f, f', \dots, f^{(n-1)}$ are differentiable
(for instance, $f$ is $n$ times continuously differentiable on $(a, b)$). Suppose that
the derivatives $f^{(k)}(x_0)$ vanish for $k = 1, \dots, n - 1$ and that $f^{(n)}(x_0) > 0$.
Then there is $\delta > 0$ such that

$$(f(x) - f(x_0))\,(x - x_0)^n > 0$$

for every real $x \ne x_0$ with $|x - x_0| < \delta$. -/
theorem exists_pos_sub_mul_pow_of_iteratedDeriv_pos {f : ℝ → ℝ} {a b x₀ : ℝ} {n : ℕ}
    (hx₀ : x₀ ∈ Ioo a b) (hf : ∀ m < n, DifferentiableOn ℝ (iteratedDeriv m f) (Ioo a b))
    (hn : 1 ≤ n)
    (hvan : ∀ k, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0)
    (hpos : 0 < iteratedDeriv n f x₀) :
    ∃ δ > 0, ∀ x, x ≠ x₀ → |x - x₀| < δ → 0 < (f x - f x₀) * (x - x₀) ^ n := by
  have hU : IsOpen (Ioo a b) := isOpen_Ioo
  -- on `(a, b)`, the `m`-th derivative has derivative the `(m + 1)`-th for `m < n`
  have hderiv : ∀ m, m < n → ∀ t ∈ Ioo a b,
      HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f t) t := by
    intro m hm t ht
    rw [iteratedDeriv_succ]
    exact ((hf m hm t ht).differentiableAt (hU.mem_nhds ht)).hasDerivAt
  -- the `(n - 1)`-th derivative has positive derivative at `x₀`, so its slopes are positive
  have hg : HasDerivAt (iteratedDeriv (n - 1) f) (iteratedDeriv n f x₀) x₀ := by
    have h := hderiv (n - 1) (by omega) x₀ hx₀
    rwa [show n - 1 + 1 = n by omega] at h
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hg).eventually (lt_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff] at hsl
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hsl.and (hU.mem_nhds hx₀))
  -- going down one derivative at a time
  have main : ∀ i, i < n → ∀ t ∈ Metric.ball x₀ δ, t ≠ x₀ →
      0 < (iteratedDeriv (n - 1 - i) f t - iteratedDeriv (n - 1 - i) f x₀) *
        (t - x₀) ^ (i + 1) := by
    intro i
    induction i with
    | zero =>
      intro _ t ht hne
      have h : 0 < slope (iteratedDeriv (n - 1) f) x₀ t := (hball ht).1 hne
      rw [slope_def_field] at h
      have hsq : 0 < (t - x₀) * (t - x₀) := mul_self_pos.mpr (sub_ne_zero.mpr hne)
      have e : (iteratedDeriv (n - 1) f t - iteratedDeriv (n - 1) f x₀) * (t - x₀) =
          (iteratedDeriv (n - 1) f t - iteratedDeriv (n - 1) f x₀) / (t - x₀) *
            ((t - x₀) * (t - x₀)) := by
        field_simp [sub_ne_zero.mpr hne]
      simp only [Nat.sub_zero, zero_add, pow_one]
      rw [e]
      exact mul_pos h hsq
    | succ i ih =>
      intro hi
      have e : n - 1 - (i + 1) + 1 = n - 1 - i := by omega
      have hz : iteratedDeriv (n - 1 - i) f x₀ = 0 := hvan _ (by omega) (by omega)
      refine pos_mul_pow_succ_of_hasDerivAt
        (g' := fun t => iteratedDeriv (n - 1 - i) f t - iteratedDeriv (n - 1 - i) f x₀)
        (j := i + 1) ?_ (sub_self _) (ih (by omega))
      intro t ht
      have h := (hderiv (n - 1 - (i + 1)) (by omega) t (hball ht).2).sub_const
        (iteratedDeriv (n - 1 - (i + 1)) f x₀)
      rw [e] at h
      simpa [hz] using h
  refine ⟨δ, hδ, fun x hne hlt => ?_⟩
  have hx : x ∈ Metric.ball x₀ δ := by rwa [Metric.mem_ball, Real.dist_eq]
  have h := main (n - 1) (by omega) x hx hne
  have e1 : n - 1 - (n - 1) = 0 := by omega
  have e2 : n - 1 + 1 = n := by omega
  rwa [e1, e2, iteratedDeriv_zero] at h

/-- The odd case when the `n`-th derivative is positive. -/
private theorem not_isLocalMin_and_not_isLocalMax_of_iteratedDeriv_pos {f : ℝ → ℝ}
    {a b x₀ : ℝ} {n : ℕ} (hx₀ : x₀ ∈ Ioo a b)
    (hf : ∀ m < n, DifferentiableOn ℝ (iteratedDeriv m f) (Ioo a b)) (hodd : Odd n)
    (hvan : ∀ k, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0)
    (hpos : 0 < iteratedDeriv n f x₀) :
    ¬ IsLocalMin f x₀ ∧ ¬ IsLocalMax f x₀ := by
  obtain ⟨δ, hδ, hsign⟩ :=
    exists_pos_sub_mul_pow_of_iteratedDeriv_pos hx₀ hf hodd.pos hvan hpos
  constructor
  · intro hmin
    obtain ⟨ε, hε, hle⟩ := Metric.eventually_nhds_iff.mp hmin
    set r := min δ ε / 2 with hr
    have hr0 : 0 < r := by positivity
    have hrδ : r < δ := by have := min_le_left δ ε; linarith
    have hrε : r < ε := by have := min_le_right δ ε; linarith
    have habs : |x₀ - r - x₀| = r := by
      rw [show x₀ - r - x₀ = -r by ring, abs_neg, abs_of_pos hr0]
    have hy := hsign (x₀ - r) (by linarith) (by rw [habs]; exact hrδ)
    have hneg : (x₀ - r - x₀) ^ n < 0 := hodd.pow_neg (by linarith)
    have hge : f x₀ ≤ f (x₀ - r) := hle (by rw [Real.dist_eq, habs]; exact hrε)
    nlinarith
  · intro hmax
    obtain ⟨ε, hε, hle⟩ := Metric.eventually_nhds_iff.mp hmax
    set r := min δ ε / 2 with hr
    have hr0 : 0 < r := by positivity
    have hrδ : r < δ := by have := min_le_left δ ε; linarith
    have hrε : r < ε := by have := min_le_right δ ε; linarith
    have habs : |x₀ + r - x₀| = r := by
      rw [show x₀ + r - x₀ = r by ring, abs_of_pos hr0]
    have hy := hsign (x₀ + r) (by linarith) (by rw [habs]; exact hrδ)
    have hposr : 0 < (x₀ + r - x₀) ^ n := pow_pos (by linarith) n
    have hge : f (x₀ + r) ≤ f x₀ := hle (by rw [Real.dist_eq, habs]; exact hrε)
    nlinarith

/-- **The $n$-th derivative test, odd case.** Let $f \colon \mathbb{R} \to \mathbb{R}$, let
$n$ be an odd natural number, and let $x_0$ lie in an open interval $(a, b)$ on which the
derivatives $f, f', \dots, f^{(n-1)}$ are differentiable. If the derivatives $f^{(k)}(x_0)$
vanish for $k = 1, \dots, n - 1$ and $f^{(n)}(x_0) \ne 0$, then $f$ has neither a local minimum
nor a local maximum at $x_0$: in no neighborhood of $x_0$ is $f(x_0) \le f(x)$ for all $x$, and
in no neighborhood of $x_0$ is $f(x) \le f(x_0)$ for all $x$.

Lebl, Basic Analysis I, v6.3, Exercise 4.3.10(a), §4.3, where $f$ is defined only on $(a, b)$ and
is $n$ times continuously differentiable there: that is the special case. -/
theorem not_isLocalMin_and_not_isLocalMax_of_iteratedDeriv_ne_zero {f : ℝ → ℝ}
    {a b x₀ : ℝ} {n : ℕ} (hx₀ : x₀ ∈ Ioo a b)
    (hf : ∀ m < n, DifferentiableOn ℝ (iteratedDeriv m f) (Ioo a b)) (hodd : Odd n)
    (hvan : ∀ k, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0)
    (hne : iteratedDeriv n f x₀ ≠ 0) :
    ¬ IsLocalMin f x₀ ∧ ¬ IsLocalMax f x₀ := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have h := not_isLocalMin_and_not_isLocalMax_of_iteratedDeriv_pos (f := -f) hx₀
      (fun m hm => by
        rw [show iteratedDeriv m (-f) = -iteratedDeriv m f from funext (iteratedDeriv_neg m f)]
        exact (hf m hm).neg) hodd
      (fun k hk hkn => by simp [hvan k hk hkn]) (by simpa using hneg)
    exact ⟨fun hmin => h.2 hmin.neg, fun hmax => h.1 hmax.neg⟩
  · exact not_isLocalMin_and_not_isLocalMax_of_iteratedDeriv_pos hx₀ hf hodd hvan hpos

/-- **The $n$-th derivative test, even case: strict local minimum.** Let
$f \colon \mathbb{R} \to \mathbb{R}$, let $n \ge 1$ be an even natural number, and let $x_0$
lie in an open interval $(a, b)$ on which the derivatives $f, f', \dots, f^{(n-1)}$ are
differentiable. If the derivatives $f^{(k)}(x_0)$ vanish for $k = 1, \dots, n - 1$ and
$f^{(n)}(x_0) > 0$, then $f$ has a strict local minimum at $x_0$: $f(x_0) < f(x)$ for every
$x \ne x_0$ in some neighborhood of $x_0$.

Lebl, Basic Analysis I, v6.3, Exercise 4.3.10(b), §4.3, where $f$ is defined only on $(a, b)$ and
is $n$ times continuously differentiable there: that is the special case. -/
theorem isStrictLocalMin_of_iteratedDeriv_pos {f : ℝ → ℝ} {a b x₀ : ℝ} {n : ℕ}
    (hx₀ : x₀ ∈ Ioo a b) (hf : ∀ m < n, DifferentiableOn ℝ (iteratedDeriv m f) (Ioo a b))
    (hn : 1 ≤ n) (heven : Even n)
    (hvan : ∀ k, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0)
    (hpos : 0 < iteratedDeriv n f x₀) :
    IsStrictLocalMin f x₀ := by
  obtain ⟨δ, hδ, hsign⟩ := exists_pos_sub_mul_pow_of_iteratedDeriv_pos hx₀ hf hn hvan hpos
  change ∀ᶠ x in 𝓝[≠] x₀, f x₀ < f x
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun {x} hx hne => ?_⟩
  have hne' : x ≠ x₀ := hne
  have h := hsign x hne' (by rwa [Real.dist_eq] at hx)
  have hp : 0 < (x - x₀) ^ n := heven.pow_pos (sub_ne_zero.mpr hne')
  nlinarith

/-- **The $n$-th derivative test, even case: strict local maximum.** Let
$f \colon \mathbb{R} \to \mathbb{R}$, let $n \ge 1$ be an even natural number, and let $x_0$
lie in an open interval $(a, b)$ on which the derivatives $f, f', \dots, f^{(n-1)}$ are
differentiable. If the derivatives $f^{(k)}(x_0)$ vanish for $k = 1, \dots, n - 1$ and
$f^{(n)}(x_0) < 0$, then $f$ has a strict local maximum at $x_0$: $f(x) < f(x_0)$ for every
$x \ne x_0$ in some neighborhood of $x_0$.

Lebl, Basic Analysis I, v6.3, Exercise 4.3.10(b), §4.3, where $f$ is defined only on $(a, b)$ and
is $n$ times continuously differentiable there: that is the special case. -/
theorem isStrictLocalMax_of_iteratedDeriv_neg {f : ℝ → ℝ} {a b x₀ : ℝ} {n : ℕ}
    (hx₀ : x₀ ∈ Ioo a b) (hf : ∀ m < n, DifferentiableOn ℝ (iteratedDeriv m f) (Ioo a b))
    (hn : 1 ≤ n) (heven : Even n)
    (hvan : ∀ k, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0)
    (hneg : iteratedDeriv n f x₀ < 0) :
    IsStrictLocalMax f x₀ := by
  have h := isStrictLocalMin_of_iteratedDeriv_pos (f := -f) hx₀
    (fun m hm => by
      rw [show iteratedDeriv m (-f) = -iteratedDeriv m f from funext (iteratedDeriv_neg m f)]
      exact (hf m hm).neg) hn heven
    (fun k hk hkn => by simp [hvan k hk hkn]) (by simpa using hneg)
  change ∀ᶠ x in 𝓝[≠] x₀, f x < f x₀
  filter_upwards [h] with x hx
  simpa using hx
