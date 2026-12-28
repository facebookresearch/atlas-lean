/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.FirstOrderCondition
public import MathlibExt.Analysis.Convex.ConstrainedOptimization
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Minimizing a convex function with linear steps only

A planner can only solve ordinary problems: it maximizes a linear reward. The aim is a convex loss
of the state-action frequencies, for instance to cover all states or to stay close to
demonstrations. Can the aim be reached with the planner alone, and how many calls does it take?

In general terms: minimize a function $f$ that is convex on a convex set $K$ of a real normed space
when the only access to $K$ is a linear step, a point of $K$ that minimizes a given linear function
up to $\varepsilon$. The linear step can be called again at every iteration, with a new linear
function; $f$ and its derivative $f'$ are known at the points reached. The quadratic bound along
segments, $f(x + \gamma(s - x)) \le f(x) + \gamma f'(x)(s - x) + \frac{C}{2}\gamma^2$ for
$x, s \in K$ and $\gamma \in [0, 1]$, holds with $C = LD^2$ when $f'$ is $L$-Lipschitz on $K$ in the
operator norm and $K$ has diameter at most $D$. The conditional gradient method starts at
$x_0 \in K$, takes a linear step $s_k$ for the linear function $f'(x_k)$ and moves to
$x_{k+1} = x_k + \gamma_k (s_k - x_k)$ with $\gamma_k = 2/(k + 2)$. With the gap
$g_k = f'(x_k)(x_k - s_k)$, its certificate is the adjusted gap $g_k + \varepsilon$, which bounds
the error; for exact linear steps ($\varepsilon = 0$) this is the gap $g_k$.

* `HasCurvatureBound`, `stepSize`, `IsConditionalGradientRun`: the quadratic bound along segments,
  the steps $2/(k + 2)$ and a run with linear steps optimal up to $\varepsilon$.
* `sumSq`, `sumSqDeriv`: the sum of squares on $\mathbb{R}^d$ and its derivative.
* `curvature_of_lipschitz_derivative`: an $L$-Lipschitz derivative on a convex set $K$ of diameter
  at most $D$ gives the quadratic bound with $C = LD^2$.
* `gap_bounds_error`: for $f$ convex on $K$ and $s$ that minimizes $f'(x)$ over $K$ up to
  $\varepsilon$, $f(x) - f(y) \le f'(x)(x - y) \le f'(x)(x - s) + \varepsilon$ for every $y \in K$:
  the adjusted gap bounds the error.
* `error_after_k_steps`: under the quadratic bound with constant $C$,
  $f(x_k) - f(y) \le 2C/(k + 2) + \varepsilon$ for $k \ge 1$ and $y \in K$, and with exact linear
  steps, for every $n \ge 1$, some $k$ with $n \le k < 2n$ has a gap at most $6C/(n + 2)$.
* `iterate_is_mixture`: $x_k$ is a convex combination of $x_0, s_0, \dots, s_{k-1}$, and for
  $k \ge 1$ it is the combination $\sum_{j < k} \frac{2(j + 1)}{k(k + 1)} s_j$ of the linear steps
  alone.
* `linear_minimum_at_a_point`: on the convex hull of a nonempty finite set, every continuous linear
  functional has a minimizer in the set, so the linear steps can be taken there.
* `few_vertices_far_from_minimum`: on the probability simplex of $\mathbb{R}^d$, $\sum_i x(i)^2$ has
  the quadratic bound with $C = 4$, and a point with at most $k + 1$ nonzero coordinates has
  $\sum_i x(i)^2 \ge 1/(k + 1)$.

**Reading.** For $f$ convex on $K$, differentiable at the points of $K$ and with the quadratic bound
along segments with constant $C$, each call of the linear step costs one linear problem. The
adjusted gap $g_k + \varepsilon$ of that problem bounds $f(x_k) - f(y)$ for every $y \in K$, and
$k \ge 1$ calls give an error at most $2C/(k + 2) + \varepsilon$ when every call is optimal up to
$\varepsilon$. For a finite decision process with a fixed start law and a discount
$\beta \in [0, 1)$, take as discounted state-action frequencies of a policy the numbers
$\sum_t \beta^t P(S_t = s, A_t = a)$, so that the pairing of a reward with them is the value of the
reward. The set of these frequencies for all policies is the convex hull of those of the stationary
deterministic policies, so a planner that returns a stationary deterministic policy with the largest
value for the reward $-f'(x_k)$, and its discounted state-action frequencies, gives the linear step,
and for $k \ge 1$ the point $x_k$ is the frequency of a mixture of the deterministic policies found,
drawn once at the start of the episode (not formalized). On the probability simplex of
$\mathbb{R}^d$ with $d \ge 1$, where $f(x) = \sum_i x(i)^2$ has the least value $1/d$, after $k$
steps from a vertex with vertex steps, $f(x_k) - 1/d \ge 1/(k + 1) - 1/d$, which is at least
$1/(2(k + 1))$ for $d \ge 2(k + 1)$: for points made of at most $k + 1$ vertices, no bound of a
smaller order than $1/k$ holds for every $d$.

**Not claimed:** planners whose errors are not controlled, faster rates under strong convexity, step
sizes chosen by a line search, and how to play the mixture.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004 (not read;
  unverified).
* J. E. Dennis Jr. and R. B. Schnabel, *Numerical Methods for Unconstrained Optimization and
  Nonlinear Equations*, SIAM Classics in Applied Mathematics 16, 1996 (reprint of Prentice-Hall,
  1983) (not read; unverified).
* Y. Nesterov, *Introductory Lectures on Convex Optimization*, Kluwer, 2004 (not read; unverified).
* R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021
  arXiv edition (not read; unverified).
* M. Frank and P. Wolfe, *An algorithm for quadratic programming*, Naval Research Logistics
  Quarterly 3 (1956), 95–110 (not read; unverified).
* M. Jaggi, *Revisiting Frank–Wolfe: Projection-free sparse convex optimization*, Proceedings of the
  30th International Conference on Machine Learning, PMLR 28(1) (2013), 427–435 (not read;
  unverified).
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.ConditionalGradient

open Set MathlibExt.Analysis.Convex.FirstOrderCondition
open MathlibExt.Analysis.Convex.ConstrainedOptimization (simplex convex_simplex simplex_subset_Icc)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The quadratic bound along segments.** For a subset $K$ of a real normed space $E$, a function
$f : E \to \mathbb{R}$, continuous linear functionals $f'(x)$ on $E$ for $x \in E$ and a real number
$C$, the bound holds when
$f(x + \gamma(s - x)) \le f(x) + \gamma f'(x)(s - x) + \frac{C}{2}\gamma^2$ for all $x, s \in K$ and
$\gamma \in [0, 1]$.

Source: introduced here. -/
def HasCurvatureBound (K : Set E) (f : E → ℝ) (f' : E → E →L[ℝ] ℝ) (C : ℝ) : Prop :=
  ∀ x ∈ K, ∀ s ∈ K, ∀ γ ∈ Icc (0 : ℝ) 1,
    f (x + γ • (s - x)) ≤ f x + γ * f' x (s - x) + C / 2 * γ ^ 2

/-- **The step sizes.** For a natural number $k$, $\gamma_k = 2/(k + 2)$; so $\gamma_0 = 1$ and
$0 < \gamma_k \le 1$.

Source: introduced here. -/
noncomputable def stepSize (k : ℕ) : ℝ := 2 / (k + 2)

/-- **A run of the conditional gradient method with linear steps optimal up to $\varepsilon$.** For
a subset $K$ of a real normed space $E$, continuous linear functionals $f'(x)$ on $E$ for $x \in E$
and a real number $\varepsilon$, two sequences $x_0, x_1, \dots$ and $s_0, s_1, \dots$ of $E$ form a
run when $x_0 \in K$, every $s_k$ lies in $K$ with $f'(x_k)(s_k) \le f'(x_k)(y) + \varepsilon$ for
every $y \in K$, and $x_{k+1} = x_k + \gamma_k (s_k - x_k)$ with $\gamma_k = 2/(k + 2)$. For
$\varepsilon = 0$ every $s_k$ minimizes the linear function $f'(x_k)$ over $K$.

Source: introduced here. -/
structure IsConditionalGradientRun (K : Set E) (f' : E → E →L[ℝ] ℝ) (ε : ℝ) (x s : ℕ → E) :
    Prop where
  /-- The start $x_0$ lies in $K$. -/
  start_mem : x 0 ∈ K
  /-- Every linear step $s_k$ lies in $K$. -/
  linear_mem : ∀ k, s k ∈ K
  /-- Every linear step $s_k$ minimizes $f'(x_k)$ over $K$ up to $\varepsilon$. -/
  linear_le : ∀ k, ∀ y ∈ K, f' (x k) (s k) ≤ f' (x k) y + ε
  /-- The update $x_{k+1} = x_k + \gamma_k (s_k - x_k)$. -/
  step : ∀ k, x (k + 1) = x k + stepSize k • (s k - x k)

-- The step sizes lie in `[0, 1]`.
private theorem stepSize_mem (k : ℕ) : stepSize k ∈ Icc (0 : ℝ) 1 := by
  unfold stepSize
  constructor
  · positivity
  · rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

-- The iterates stay in a convex set.
private theorem run_mem {K : Set E} {f' : E → E →L[ℝ] ℝ} {ε : ℝ} {x s : ℕ → E}
    (hK : Convex ℝ K) (hrun : IsConditionalGradientRun K f' ε x s) : ∀ k, x k ∈ K := by
  intro k
  induction k with
  | zero => exact hrun.start_mem
  | succ k ih =>
    rw [hrun.step k]
    exact hK.add_smul_sub_mem ih (hrun.linear_mem k) (stepSize_mem k)

-- A curvature bound on a nonempty set has `C ≥ 0`.
private theorem curvature_nonneg {K : Set E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {C : ℝ}
    (hC : HasCurvatureBound K f f' C) {x : E} (hx : x ∈ K) : 0 ≤ C := by
  have h := hC x hx x hx 1 ⟨zero_le_one, le_rfl⟩
  simp only [sub_self, smul_zero, add_zero, map_zero, mul_zero, one_pow, mul_one] at h
  linarith

-- One step of the method: the error contracts by `1 - γ` up to `γ ε + C γ² / 2`.
private theorem one_step {K : Set E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {C ε : ℝ}
    {x s : ℕ → E} (hK : Convex ℝ K) (hf : ConvexOn ℝ K f)
    (hdiff : ∀ y ∈ K, HasFDerivAt f (f' y) y) (hC : HasCurvatureBound K f f' C)
    (hrun : IsConditionalGradientRun K f' ε x s) (k : ℕ) {y : E} (hy : y ∈ K) :
    f (x (k + 1)) - f y ≤
      (1 - stepSize k) * (f (x k) - f y) + stepSize k * ε + C / 2 * stepSize k ^ 2 := by
  have hxk := run_mem hK hrun k
  have hc := hC (x k) hxk (s k) (hrun.linear_mem k) (stepSize k) (stepSize_mem k)
  have hlin := hrun.linear_le k y hy
  have hfo := add_fderiv_le_of_convexOn hf hxk hy (hdiff _ hxk)
  have h1 : f' (x k) (s k - x k) ≤ f y - f (x k) + ε := by
    rw [map_sub]
    rw [map_sub] at hfo
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (stepSize_mem k).1
  rw [hrun.step k]
  nlinarith

/-- **If $K$ is convex, $f$ is differentiable at every point of $K$ with
$\|f'(x) - f'(y)\| \le L\|x - y\|$ for $x, y \in K$ and some $L \ge 0$, and any two points of $K$
are at distance at most $D$, then the quadratic bound along segments holds on $K$ with $C = LD^2$.**
Let $E$ be a real normed space, $K \subseteq E$ a convex set and $f : E \to \mathbb{R}$ with
derivative $f'(x)$ at every $x \in K$, the norm of $f'(x) - f'(y)$ being the operator norm. Let
$L \ge 0$ and $D$ be real numbers with $\|f'(x) - f'(y)\| \le L\|x - y\|$ and $\|x - y\| \le D$ for
all $x, y \in K$. Then
$f(x + \gamma(s - x)) \le f(x) + \gamma f'(x)(s - x) + \frac{LD^2}{2}\gamma^2$ for all $x, s \in K$
and $\gamma \in [0, 1]$.

Source: derived here, except that, for $E$ with a nonzero vector and for the map $z \mapsto f(z)v$
with a unit vector $v$, the bound
$|f(x + \gamma(s - x)) - f(x) - \gamma f'(x)(s - x)| \le \frac{L}{2}\gamma^2\|s - x\|^2$ is the
Lipschitz-derivative Taylor bound, stated in the source on an open convex set of $\mathbb{R}^n$ and
extended in the library to convex sets of real normed spaces: J. E. Dennis Jr. and R. B. Schnabel,
*Numerical Methods for Unconstrained Optimization and Nonlinear Equations*, SIAM Classics in Applied
Mathematics 16, 1996 (reprint of Prentice-Hall, 1983), Lemma 4.1.12 (not read; unverified); and
that, in a real Hilbert space with a gradient that is $L$-Lipschitz on the whole space, the bound
$f(x + \gamma(s - x)) \le f(x) + \gamma f'(x)(s - x) + \frac{L}{2}\gamma^2\|s - x\|^2$ is the
descent lemma: S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
§9.1.2, eq. (9.13) (there under the Hessian bound $\nabla^2 f \preceq M I$) (not read; unverified);
cf. Y. Nesterov, *Introductory Lectures on Convex Optimization*, Kluwer, 2004, Ch. 1 (functions with
Lipschitz gradient) (not read; unverified). The bound by $LD^2$ is derived here. -/
theorem curvature_of_lipschitz_derivative {K : Set E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    {L D : ℝ} (hK : Convex ℝ K) (hf : ∀ x ∈ K, HasFDerivAt f (f' x) x) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) :
    HasCurvatureBound K f f' (L * D ^ 2) := by
  intro x hx s hs γ hγ
  set v := s - x with hv
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ K := fun t ht => hK.add_smul_sub_mem hx hs ht
  set φ : ℝ → ℝ := fun t => f (x + t • v) - t * f' x v - L / 2 * t ^ 2 * ‖v‖ ^ 2 with hφ
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (f' (x + t • v) v - f' x v - L * t * ‖v‖ ^ 2) t := by
    intro t ht
    have hpath : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h1 := HasFDerivAt.comp_hasDerivAt (l := f) (f := fun t : ℝ => x + t • v) t
      (hf _ (hseg t ht)) hpath
    have h2 := (hasDerivAt_id t).mul_const (f' x v)
    have h3 := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖v‖ ^ 2)
    exact ((h1.sub h2).sub h3).congr_deriv (by
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      push_cast
      ring)
  have hanti : AntitoneOn φ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have ht' := interior_subset ht
    rw [(hderiv t ht').deriv]
    have hle : f' (x + t • v) v - f' x v ≤ L * t * ‖v‖ ^ 2 := by
      have h1 : f' (x + t • v) v - f' x v ≤ ‖f' (x + t • v) - f' x‖ * ‖v‖ := by
        rw [← sub_apply]
        exact (le_abs_self _).trans (by
          simpa only [Real.norm_eq_abs] using (f' (x + t • v) - f' x).le_opNorm v)
      have h2 := hlip (x + t • v) (hseg t ht') x hx
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
      nlinarith
    linarith
  have hmono := hanti ⟨le_rfl, zero_le_one⟩ hγ hγ.1
  simp only [hφ, zero_smul, add_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero] at hmono
  have hvD : ‖v‖ ^ 2 ≤ D ^ 2 := by
    have := hD s hs x hx
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hγ2 : 0 ≤ L / 2 * γ ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hvD hγ2
  nlinarith

/-- **For $f$ convex on $K$ and differentiable at $x \in K$, a real number $\varepsilon$ and a point
$s$ with $f'(x)(s) \le f'(x)(y) + \varepsilon$ for every $y \in K$, the adjusted gap
$f'(x)(x - s) + \varepsilon$ is nonnegative and
$f(x) - f(y) \le f'(x)(x - y) \le f'(x)(x - s) + \varepsilon$ for every $y \in K$; for
$\varepsilon = 0$ the adjusted gap is the gap $f'(x)(x - s)$.** Let $E$ be a real normed space,
$K \subseteq E$, $f : E \to \mathbb{R}$ convex on $K$ with derivative $f'(x)$ at a point $x \in K$,
$\varepsilon$ a real number, and let $s \in E$ satisfy $f'(x)(s) \le f'(x)(y) + \varepsilon$ for
every $y \in K$, for instance a point of $K$ that minimizes the linear function $f'(x)$ over $K$ up
to $\varepsilon$. Then:

1. $f'(x)(x - s) + \varepsilon \ge 0$;
2. $f(x) - f(y) \le f'(x)(x - y)$ for every $y \in K$;
3. $f'(x)(x - y) \le f'(x)(x - s) + \varepsilon$ for every $y \in K$.

Source: derived here, except that item 2 is the first-order condition for convexity: S. Boyd and L.
Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, §3.1.3, eq. (3.2) (not read;
unverified). -/
theorem gap_bounds_error {K : Set E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (hf : ConvexOn ℝ K f)
    {x s : E} (hx : x ∈ K) (hdiff : HasFDerivAt f (f' x) x) {ε : ℝ}
    (hmin : ∀ y ∈ K, f' x s ≤ f' x y + ε) :
    0 ≤ f' x (x - s) + ε ∧
      ∀ y ∈ K, f x - f y ≤ f' x (x - y) ∧ f' x (x - y) ≤ f' x (x - s) + ε := by
  refine ⟨?_, fun y hy => ⟨?_, ?_⟩⟩
  · rw [map_sub]
    linarith [hmin x hx]
  · have h := add_fderiv_le_of_convexOn hf hx hy hdiff
    rw [map_sub] at h ⊢
    linarith
  · rw [map_sub, map_sub]
    linarith [hmin y hy]

-- The rate of the method, with the convexity of `K` as a hypothesis.
private theorem rate_aux {K : Set E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {C ε : ℝ}
    {x s : ℕ → E} (hK : Convex ℝ K) (hf : ConvexOn ℝ K f)
    (hdiff : ∀ y ∈ K, HasFDerivAt f (f' y) y) (hC : HasCurvatureBound K f f' C)
    (hrun : IsConditionalGradientRun K f' ε x s) :
    (∀ k, x k ∈ K) ∧ ∀ k, 1 ≤ k → ∀ y ∈ K, f (x k) - f y ≤ 2 * C / (k + 2) + ε := by
  have hC0 := curvature_nonneg hC hrun.start_mem
  refine ⟨run_mem hK hrun, fun k hk y hy => ?_⟩
  induction k, hk using Nat.le_induction with
  | base =>
    have h := one_step hK hf hdiff hC hrun 0 hy
    have h0 : stepSize 0 = 1 := by norm_num [stepSize]
    rw [h0] at h
    norm_num
    linarith
  | succ k hk ih =>
    have h := one_step hK hf hdiff hC hrun k hy
    have ht : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hγ := stepSize_mem k
    have h1 : (1 - stepSize k) * (f (x k) - f y) ≤ (1 - stepSize k) * (2 * C / (k + 2) + ε) :=
      mul_le_mul_of_nonneg_left ih (by linarith [hγ.2])
    have key : (1 - stepSize k) * (2 * C / (k + 2)) + C / 2 * stepSize k ^ 2 ≤
        2 * C / ((k + 1 : ℕ) + 2) := by
      unfold stepSize
      push_cast
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hid : (1 - 2 / ((k : ℝ) + 2)) * (2 * C / (k + 2)) + C / 2 * (2 / ((k : ℝ) + 2)) ^ 2 =
          2 * C * (k + 1) / (k + 2) ^ 2 := by
        field_simp
        ring
      rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at key ⊢
    nlinarith

-- The window `[n, 2n)` of small gaps, with the convexity of `K` as a hypothesis.
private theorem window_aux {K : Set E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {C : ℝ}
    {x s : ℕ → E} (hK : Convex ℝ K) (hf : ConvexOn ℝ K f)
    (hdiff : ∀ y ∈ K, HasFDerivAt f (f' y) y) (hC : HasCurvatureBound K f f' C)
    (hrun : IsConditionalGradientRun K f' 0 x s) {n : ℕ} (hn : 1 ≤ n) :
    ∃ k, n ≤ k ∧ k < 2 * n ∧ f' (x k) (x k - s k) ≤ 6 * C / (n + 2) := by
  have hC0 := curvature_nonneg hC hrun.start_mem
  have hmem := run_mem hK hrun
  -- the decrease of one step in terms of the gap
  have hstep : ∀ k, stepSize k * f' (x k) (x k - s k) ≤
      f (x k) - f (x (k + 1)) + C / 2 * stepSize k ^ 2 := by
    intro k
    have hc := hC (x k) (hmem k) (s k) (hrun.linear_mem k) (stepSize k) (stepSize_mem k)
    rw [← hrun.step k] at hc
    have : f' (x k) (s k - x k) = - f' (x k) (x k - s k) := by
      rw [map_sub, map_sub]
      ring
    rw [this] at hc
    linarith
  by_contra hcon
  push Not at hcon
  set G := 6 * C / (n + 2) with hG
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- the sum of the steps times the gaps over `[n, 2n)`
  have hlt : ∑ j ∈ Finset.range n, stepSize (n + j) * G <
      ∑ j ∈ Finset.range n, stepSize (n + j) * f' (x (n + j)) (x (n + j) - s (n + j)) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (by omega)) ?_
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have hpos : 0 < stepSize (n + j) := by unfold stepSize; positivity
    exact mul_lt_mul_of_pos_left (hcon (n + j) (by omega) (by omega)) hpos
  have hup : ∑ j ∈ Finset.range n, stepSize (n + j) * f' (x (n + j)) (x (n + j) - s (n + j)) ≤
      f (x n) - f (x (2 * n)) + C / 2 * ∑ j ∈ Finset.range n, stepSize (n + j) ^ 2 := by
    calc _ ≤ ∑ j ∈ Finset.range n, (f (x (n + j)) - f (x (n + (j + 1))) +
          C / 2 * stepSize (n + j) ^ 2) := Finset.sum_le_sum fun j _ => hstep (n + j)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun j => f (x (n + j))),
          ← Finset.mul_sum, add_zero, two_mul]
  have herr := (rate_aux hK hf hdiff hC hrun).2 n hn (x (2 * n)) (hmem _)
  have hsq : ∑ j ∈ Finset.range n, stepSize (n + j) ^ 2 ≤ n * (2 / (n + 2)) ^ 2 := by
    calc _ ≤ ∑ _j ∈ Finset.range n, (2 / ((n : ℝ) + 2)) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          unfold stepSize
          have : (2 : ℝ) / ((n + j : ℕ) + 2) ≤ 2 / (n + 2) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            push_cast
            linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
          exact pow_le_pow_left₀ (by positivity) this 2
      _ = _ := by simp
  have hsum : n * (2 / (2 * n + 1)) * G ≤ ∑ j ∈ Finset.range n, stepSize (n + j) * G := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (n : ℝ) * (2 / (2 * n + 1)) = ∑ _j ∈ Finset.range n, (2 : ℝ) / (2 * n + 1) := by simp
      _ ≤ _ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.1 hj
        unfold stepSize
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj'
        push_cast
        linarith
  have hfinal : 2 * C / (n + 2) + 0 + C / 2 * (n * (2 / (n + 2)) ^ 2) ≤
      n * (2 / (2 * n + 1)) * G := by
    rw [hG]
    have hn2 : (0 : ℝ) < n + 2 := by positivity
    have hn1 : (0 : ℝ) < 2 * n + 1 := by positivity
    rw [show 2 * C / (n + 2) + 0 + C / 2 * (n * (2 / (n + 2)) ^ 2) =
        2 * C * (2 * n + 2) / (n + 2) ^ 2 by field_simp; ring,
      show (n : ℝ) * (2 / (2 * n + 1)) * (6 * C / (n + 2)) = 12 * C * n / ((2 * n + 1) * (n + 2))
        by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hC0 (by nlinarith : (0 : ℝ) ≤ 2 * n ^ 2 + 6 * n - 2)]
  have := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ C / 2)
  linarith

/-- **For $f$ convex on $K$, differentiable at the points of $K$ and with the quadratic bound along
segments with constant $C$, every run of the conditional gradient method with linear steps optimal
up to $\varepsilon$ stays in $K$ and has $f(x_k) - f(y) \le 2C/(k + 2) + \varepsilon$ for every
$k \ge 1$ and every $y \in K$, and with exact linear steps every $n \ge 1$ has some $k$ with
$n \le k < 2n$ and gap $f'(x_k)(x_k - s_k) \le 6C/(n + 2)$.** Let $E$ be a real normed space,
$K \subseteq E$, $f : E \to \mathbb{R}$ convex on $K$, so that $K$ is convex, with derivative
$f'(x)$ at every $x \in K$, and $C$ a real number with
$f(x + \gamma(s - x)) \le f(x) + \gamma f'(x)(s - x) + \frac{C}{2}\gamma^2$ for all $x, s \in K$ and
$\gamma \in [0, 1]$. Let $\varepsilon$ be a real number, $x_0 \in K$ and, for every $k$, let
$s_k \in K$ satisfy $f'(x_k)(s_k) \le f'(x_k)(y) + \varepsilon$ for every $y \in K$, and
$x_{k+1} = x_k + \gamma_k (s_k - x_k)$ with $\gamma_k = 2/(k + 2)$. Then:

1. $x_k \in K$ for every $k$;
2. $f(x_k) - f(y) \le 2C/(k + 2) + \varepsilon$ for every $k \ge 1$ and every $y \in K$;
3. if $\varepsilon = 0$, then for every natural number $n \ge 1$ there is a $k$ with $n \le k < 2n$
   and $f'(x_k)(x_k - s_k) \le 6C/(n + 2)$.

Source: derived here. Background: M. Frank and P. Wolfe, *An algorithm for quadratic programming*,
Naval Research Logistics Quarterly 3 (1956), 95–110 (not read; unverified); M. Jaggi, *Revisiting
Frank–Wolfe: Projection-free sparse convex optimization*, Proceedings of the 30th International
Conference on Machine Learning, PMLR 28(1) (2013), 427–435 (not read; unverified). -/
theorem error_after_k_steps {K : Set E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {C ε : ℝ}
    {x s : ℕ → E} (hf : ConvexOn ℝ K f) (hdiff : ∀ y ∈ K, HasFDerivAt f (f' y) y)
    (hC : HasCurvatureBound K f f' C) (hrun : IsConditionalGradientRun K f' ε x s) :
    (∀ k, x k ∈ K) ∧ (∀ k, 1 ≤ k → ∀ y ∈ K, f (x k) - f y ≤ 2 * C / (k + 2) + ε) ∧
    (ε = 0 → ∀ n, 1 ≤ n → ∃ k, n ≤ k ∧ k < 2 * n ∧ f' (x k) (x k - s k) ≤ 6 * C / (n + 2)) := by
  obtain ⟨h1, h2⟩ := rate_aux hf.1 hf hdiff hC hrun
  refine ⟨h1, h2, ?_⟩
  rintro rfl n hn
  exact window_aux hf.1 hf hdiff hC hrun hn

-- The sum `∑_{j < k} 2 (j + 1)` is `k (k + 1)`.
private theorem sum_two_mul_succ (k : ℕ) :
    ∑ j ∈ Finset.range k, 2 * ((j : ℝ) + 1) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Every iterate $x_k$ of a run of the conditional gradient method is a convex combination of
$x_0, s_0, \dots, s_{k-1}$, and for $k \ge 1$ it is the convex combination
$\sum_{j < k} \frac{2(j + 1)}{k(k + 1)} s_j$ of the linear steps alone.** Let $E$ be a real normed
space, $K \subseteq E$, $\varepsilon$ a real number, $f'(x)$ continuous linear functionals on $E$
for $x \in E$, and let $x_0, x_1, \dots$ and $s_0, s_1, \dots$ be a run of the conditional gradient
method with linear steps optimal up to $\varepsilon$: $x_0 \in K$, $s_k \in K$ with
$f'(x_k)(s_k) \le f'(x_k)(y) + \varepsilon$ for $y \in K$, and
$x_{k+1} = x_k + \gamma_k (s_k - x_k)$ with $\gamma_k = 2/(k + 2)$. Then:

1. $x_k$ lies in the convex hull of $x_0, s_0, \dots, s_{k-1}$ for every $k$;
2. $x_k = \sum_{j < k} \frac{2(j + 1)}{k(k + 1)} s_j$ for every $k \ge 1$, with nonnegative weights
   of sum $1$;
3. $x_k$ lies in the convex hull of $s_0, \dots, s_{k-1}$ for every $k \ge 1$.

Source: derived here. Background: M. Frank and P. Wolfe, *An algorithm for quadratic programming*,
Naval Research Logistics Quarterly 3 (1956), 95–110 (not read; unverified); M. Jaggi, *Revisiting
Frank–Wolfe: Projection-free sparse convex optimization*, Proceedings of the 30th International
Conference on Machine Learning, PMLR 28(1) (2013), 427–435 (not read; unverified). -/
theorem iterate_is_mixture {K : Set E} {f' : E → E →L[ℝ] ℝ} {ε : ℝ} {x s : ℕ → E}
    (hrun : IsConditionalGradientRun K f' ε x s) :
    (∀ k, x k ∈ convexHull ℝ (insert (x 0) (s '' ↑(Finset.range k)))) ∧
    (∀ k, 1 ≤ k →
      x k = ∑ j ∈ Finset.range k, (2 * ((j : ℝ) + 1) / ((k : ℝ) * (k + 1))) • s j) ∧
    ∀ k, 1 ≤ k → x k ∈ convexHull ℝ (s '' ↑(Finset.range k)) := by
  have hw : ∀ k, 1 ≤ k →
      x k = ∑ j ∈ Finset.range k, (2 * ((j : ℝ) + 1) / ((k : ℝ) * (k + 1))) • s j := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [hrun.step 0]
      norm_num [stepSize]
    | succ k hk ih =>
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hcoef : ∀ j : ℕ, 2 * ((j : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) + 1)) =
          (1 - stepSize k) * (2 * ((j : ℝ) + 1) / ((k : ℝ) * (k + 1))) := by
        intro j
        unfold stepSize
        push_cast
        field_simp
        ring
      have hlast : 2 * ((k : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) + 1)) = stepSize k := by
        unfold stepSize
        push_cast
        field_simp
        ring
      rw [Finset.sum_range_succ, hlast, Finset.sum_congr rfl fun j _ => by rw [hcoef j],
        Finset.sum_congr rfl fun j _ => smul_smul (1 - stepSize k) _ (s j) |>.symm,
        ← Finset.smul_sum, ← ih, hrun.step k, sub_smul, one_smul, smul_sub]
      abel
  refine ⟨fun k => ?_, hw, fun k hk => ?_⟩
  · induction k with
    | zero => exact subset_convexHull ℝ _ (Set.mem_insert _ _)
    | succ k ih =>
      have hsub : insert (x 0) (s '' ↑(Finset.range k)) ⊆
          insert (x 0) (s '' ↑(Finset.range (k + 1))) := by
        refine Set.insert_subset_insert (Set.image_mono ?_)
        intro j hj
        simp only [Finset.coe_range, Set.mem_Iio] at hj ⊢
        omega
      have hs : s k ∈ convexHull ℝ (insert (x 0) (s '' ↑(Finset.range (k + 1)))) :=
        subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨k, by simp, rfl⟩)
      rw [hrun.step k]
      exact (convex_convexHull ℝ _).add_smul_sub_mem (convexHull_mono hsub ih) hs
        (stepSize_mem k)
  · have hk0 : (k : ℝ) * (k + 1) ≠ 0 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      positivity
    rw [hw k hk]
    refine (convex_convexHull ℝ _).sum_mem (fun j _ => by positivity) ?_
      (fun j hj => subset_convexHull ℝ _ ⟨j, by simpa using hj, rfl⟩)
    rw [← Finset.sum_div, sum_two_mul_succ, div_self hk0]

/-- **On the convex hull of a nonempty finite set $V$ of a real normed space, every continuous
linear functional has a minimizer in $V$.** Let $E$ be a real normed space, $V \subseteq E$ a
nonempty finite set and $\ell$ a continuous linear functional on $E$. Then there is a $v \in V$ with
$\ell(v) \le \ell(y)$ for every $y$ in the convex hull of $V$. So, when $K$ is the convex hull of
$V$, the linear steps of the conditional gradient method can be taken in $V$.

Source: derived here. Background: M. Frank and P. Wolfe, *An algorithm for quadratic programming*,
Naval Research Logistics Quarterly 3 (1956), 95–110 (not read; unverified); M. Jaggi, *Revisiting
Frank–Wolfe: Projection-free sparse convex optimization*, Proceedings of the 30th International
Conference on Machine Learning, PMLR 28(1) (2013), 427–435 (not read; unverified). -/
theorem linear_minimum_at_a_point {V : Finset E} (hV : V.Nonempty) (ℓ : E →L[ℝ] ℝ) :
    ∃ v ∈ V, ∀ y ∈ convexHull ℝ (↑V : Set E), ℓ v ≤ ℓ y := by
  obtain ⟨v, hv, hmin⟩ := V.exists_min_image ℓ hV
  refine ⟨v, hv, fun y hy => ?_⟩
  obtain ⟨w, hw, hwy⟩ := ((ℓ : E →ₗ[ℝ] ℝ).concaveOn (convex_convexHull ℝ (↑V : Set E))
    |>.exists_le_of_mem_convexHull (subset_convexHull ℝ _) hy)
  exact (hmin w hw).trans hwy

/-- **The sum of squares.** For $x \in \mathbb{R}^d$, the number $\sum_i x(i)^2$.

Source: introduced here. -/
noncomputable def sumSq {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, x i ^ 2

/-- **The derivative of the sum of squares.** For $x \in \mathbb{R}^d$, the linear functional
$v \mapsto \sum_i 2 x(i) v(i)$ on $\mathbb{R}^d$.

Source: introduced here. -/
noncomputable def sumSqDeriv {d : ℕ} (x : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i, (2 * x i) • ContinuousLinearMap.proj i

-- The derivative of the sum of squares, applied to a vector.
private theorem sumSqDeriv_apply {d : ℕ} (x v : Fin d → ℝ) :
    sumSqDeriv x v = ∑ i, 2 * x i * v i := by
  simp [sumSqDeriv]

-- A point of the simplex supported on at most `m` coordinates has a sum of squares at least
-- `1 / m`.
private theorem inv_card_le_sumSq {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ simplex d)
    {m : ℕ} (hm : (Finset.univ.filter fun i => x i ≠ 0).card ≤ m) : (1 : ℝ) / m ≤ sumSq x := by
  set T := Finset.univ.filter fun i => x i ≠ 0 with hT
  have hsumT : ∑ i ∈ T, x i = 1 := by
    rw [hT, Finset.sum_filter_ne_zero, hx.2]
  have hcs := sq_sum_le_card_mul_sum_sq (s := T) (f := x)
  rw [hsumT, one_pow] at hcs
  have hsq : ∑ i ∈ T, x i ^ 2 ≤ sumSq x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun i _ _ => sq_nonneg _
  have hTpos : 0 < (T.card : ℝ) := by
    rcases Nat.eq_zero_or_pos T.card with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hcs
      linarith
    · exact_mod_cast h
  have hmT : (T.card : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_le_iff₀ (lt_of_lt_of_le hTpos hmT)]
  nlinarith [sq_nonneg (sumSq x), mul_le_mul_of_nonneg_left hsq hTpos.le]

-- The sum of squares on the probability simplex: derivative and quadratic bound.
private theorem squares_on_simplex_aux {d : ℕ} :
    (∀ x : Fin d → ℝ, HasFDerivAt sumSq (sumSqDeriv x) x) ∧
    HasCurvatureBound (simplex d) sumSq sumSqDeriv 4 := by
  refine ⟨fun x => ?_, fun x hx s hs γ hγ => ?_⟩
  · have h := HasFDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (hasFDerivAt_apply (𝕜 := ℝ) i x).pow 2)
    refine h.congr_fderiv ?_
    ext v
    simp [sumSqDeriv]
  · -- the sum of squares along a segment is a quadratic in `γ`
    have hexp : sumSq (x + γ • (s - x)) =
        sumSq x + γ * sumSqDeriv x (s - x) + γ ^ 2 * ∑ i, (s i - x i) ^ 2 := by
      simp only [sumSq, sumSqDeriv_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hle : ∑ i, (s i - x i) ^ 2 ≤ 2 := by
      calc ∑ i, (s i - x i) ^ 2 ≤ ∑ i, (s i + x i) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h0s := hs.1 i
            have h0x := hx.1 i
            have h1s : s i ≤ 1 := (simplex_subset_Icc d hs).2 i
            have h1x : x i ≤ 1 := (simplex_subset_Icc d hx).2 i
            nlinarith
        _ = 2 := by rw [Finset.sum_add_distrib, hs.2, hx.2]; norm_num
    rw [hexp]
    have : γ ^ 2 * ∑ i, (s i - x i) ^ 2 ≤ γ ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left hle (sq_nonneg γ)
    linarith

-- Few vertices give a sum of squares at least `1 / (k + 1)`.
private theorem few_vertices_aux {d k : ℕ} :
    (∀ x ∈ simplex d, (Finset.univ.filter fun i => x i ≠ 0).card ≤ k + 1 →
      (1 : ℝ) / (k + 1) ≤ sumSq x) ∧
    ∀ {ε : ℝ} {x s : ℕ → Fin d → ℝ},
      IsConditionalGradientRun (simplex d) sumSqDeriv ε x s →
      (∃ i, x 0 = Pi.single i 1) → (∀ j, ∃ i, s j = Pi.single i 1) →
      (1 : ℝ) / (k + 1) ≤ sumSq (x k) := by
  refine ⟨fun x hx hcard => by exact_mod_cast inv_card_le_sumSq hx hcard, ?_⟩
  intro ε x s hrun h0 hs
  obtain ⟨i0, hi0⟩ := h0
  choose idx hidx using hs
  set J : Finset (Fin d) := insert i0 ((Finset.range k).image idx) with hJ
  have hJcard : J.card ≤ k + 1 := by
    calc J.card ≤ ((Finset.range k).image idx).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.range k).card + 1 := by gcongr; exact Finset.card_image_le
      _ = k + 1 := by rw [Finset.card_range]
  -- the points that vanish outside `J` form a convex set containing the generators
  have hZ : Convex ℝ {y : Fin d → ℝ | ∀ i ∉ J, y i = 0} := by
    intro y hy z hz a b _ _ _ i hi
    simp [hy i hi, hz i hi]
  have hgen : insert (x 0) (s '' ↑(Finset.range k)) ⊆ {y : Fin d → ℝ | ∀ i ∉ J, y i = 0} := by
    intro y hy i hi
    rcases hy with rfl | ⟨j, hj, rfl⟩
    · rw [hi0, Pi.single_apply, ite_eq_right]
      intro h
      exact hi (h ▸ Finset.mem_insert_self _ _)
    · rw [hidx j, Pi.single_apply, ite_eq_right]
      intro h
      exact hi (h ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem idx hj))
  have hxk := convexHull_min hgen hZ ((iterate_is_mixture hrun).1 k)
  have hsupp : (Finset.univ.filter fun i => x k i ≠ 0) ⊆ J := by
    intro i hi
    by_contra hiJ
    exact (Finset.mem_filter.1 hi).2 (hxk i hiJ)
  have hmem := run_mem (convex_simplex d) hrun k
  exact_mod_cast inv_card_le_sumSq hmem ((Finset.card_le_card hsupp).trans hJcard)

/-- **On the probability simplex of $\mathbb{R}^d$, the sum of squares $f(x) = \sum_i x(i)^2$ has
the derivative $v \mapsto \sum_i 2x(i) v(i)$ and the quadratic bound along segments with $C = 4$,
and every point with at most $k + 1$ nonzero coordinates has $f \ge 1/(k + 1)$, in particular the
$k$-th iterate of a run of the conditional gradient method from a vertex whose linear steps are
vertices.** Let $d$ and $k$ be natural numbers, let $\Delta$ be the set of the $x \in \mathbb{R}^d$
with $x(i) \ge 0$ and $\sum_i x(i) = 1$, whose vertices are the unit vectors $e_i$, and let
$f(x) = \sum_i x(i)^2$ and $f'(x)(v) = \sum_i 2x(i) v(i)$. Then:

1. $f'(x)$ is the derivative of $f$ at every $x \in \mathbb{R}^d$;
2. $f(x + \gamma(s - x)) \le f(x) + \gamma f'(x)(s - x) + 2\gamma^2$ for all $x, s \in \Delta$ and
   $\gamma \in [0, 1]$;
3. every $x \in \Delta$ with at most $k + 1$ nonzero coordinates has $f(x) \ge 1/(k + 1)$;
4. for every real number $\varepsilon$ and every run $x_0, x_1, \dots$ and $s_0, s_1, \dots$ in
   $\Delta$ with linear steps optimal up to $\varepsilon$ for $f'$, with $x_0$ and every $s_j$ unit
   vectors, $f(x_k) \ge 1/(k + 1)$.

Source: derived here, except that for $d = 2^n$, after identifying the $d$ coordinates with the
points of the Boolean cube $\{-1, 1\}^n$ and $x$ with the density $2^n x$, item 3 with the bound
$1/m$ for $m$ nonzero coordinates is the collision-energy lower bound for a density supported on one
set: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021
arXiv edition, Exercise 1.24, p. 38 (not read; unverified); the passage from $m$ to $k + 1 \ge m$ is
derived here. Background: M. Frank and P. Wolfe, *An algorithm for quadratic programming*, Naval
Research Logistics Quarterly 3 (1956), 95–110 (not read; unverified); M. Jaggi, *Revisiting
Frank–Wolfe: Projection-free sparse convex optimization*, Proceedings of the 30th International
Conference on Machine Learning, PMLR 28(1) (2013), 427–435 (not read; unverified). -/
theorem few_vertices_far_from_minimum {d : ℕ} (k : ℕ) :
    (∀ x : Fin d → ℝ, HasFDerivAt sumSq (sumSqDeriv x) x) ∧
    HasCurvatureBound (simplex d) sumSq sumSqDeriv 4 ∧
    (∀ x ∈ simplex d, (Finset.univ.filter fun i => x i ≠ 0).card ≤ k + 1 →
      (1 : ℝ) / (k + 1) ≤ sumSq x) ∧
    ∀ {ε : ℝ} {x s : ℕ → Fin d → ℝ},
      IsConditionalGradientRun (simplex d) sumSqDeriv ε x s →
      (∃ i, x 0 = Pi.single i 1) → (∀ j, ∃ i, s j = Pi.single i 1) →
      (1 : ℝ) / (k + 1) ≤ sumSq (x k) := by
  obtain ⟨h1, h2⟩ := squares_on_simplex_aux (d := d)
  exact ⟨h1, h2, (few_vertices_aux (k := k)).1, (few_vertices_aux (k := k)).2⟩

end MathlibExt.Analysis.Convex.ConditionalGradient
