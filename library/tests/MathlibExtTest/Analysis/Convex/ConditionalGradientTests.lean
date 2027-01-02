/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.ConditionalGradient

/-!
# Conditional gradient method: examples

Exact cases of the conditional gradient method, each theorem of the module called at least once:

* `one_point_set`: a set with one point; the run stays there;
* `linear_objective`: a linear function, with $C = 0$; the first step reaches a minimizer;
* `curvature_of_a_linear_function`: the Lipschitz bound with $L = 0$ gives $C = 0$;
* `gap_zero_gives_minimum`: with exact linear minimization, a gap $0$ certifies a minimizer;
* `rate_after_one_and_two_steps`, `exact_rate_after_one_and_two_steps`: the bounds
  $2C/3 + \varepsilon$ and $C/2 + \varepsilon$, and $2C/3$ and $C/2$ for exact steps;
* `gap_after_one_step`: the window at $n = 1$, a gap at most $2C$;
* `second_iterate`: $x_2 = \frac{1}{3}s_0 + \frac{2}{3}s_1$ and both hulls;
* `linear_step_at_a_vertex`: a linear step among the two vertices of a segment;
* `two_vertices`: the simplex of $\mathbb{R}^2$ with $\sum_i x_i^2$ from a vertex: $x_1 = e_2$,
  $x_2 = (2/3, 1/3)$ and $f(x_2) = 5/9$ against the least value $1/2$;
* `two_of_three_vertices`: two of the three vertices of the simplex of $\mathbb{R}^3$ give at least
  $1/2$, against the least value $1/3$.
-/

namespace MathlibExtTest.Analysis.Convex.ConditionalGradient

open Set MathlibExt.Analysis.Convex.ConditionalGradient
open MathlibExt.Analysis.Convex.ConstrainedOptimization (simplex simplexCenter
  sum_sq_simplexCenter isMinOn_sum_sq_simplex)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **On a set with one point $p$, every run of the conditional gradient method stays at $p$.** Let
$E$ be a real normed space, $p \in E$, $\varepsilon$ a real number and $f'(x)$ continuous linear
functionals on $E$, and let $x_0, x_1, \dots$ and $s_0, s_1, \dots$ be a run on $K = \{p\}$ with
linear steps optimal up to $\varepsilon$. Then $x_k = p$ for every $k$. -/
theorem one_point_set {p : E} {f' : E → E →L[ℝ] ℝ} {ε : ℝ} {x s : ℕ → E}
    (hrun : IsConditionalGradientRun {p} f' ε x s) : ∀ k, x k = p := by
  intro k
  induction k with
  | zero => exact hrun.start_mem
  | succ k ih =>
    rw [hrun.step k, ih, show s k = p from hrun.linear_mem k, sub_self, smul_zero, add_zero]

/-- **For a continuous linear function $\ell$, the quadratic bound along segments holds with
$C = 0$, and a run with exact linear steps has $x_1 = s_0$, a minimizer of $\ell$ over $K$.** Let
$E$ be a real normed space, $K \subseteq E$, $\ell$ a continuous linear functional on $E$ with the
derivative $\ell$ at every point, and let $x_0, x_1, \dots$ and $s_0, s_1, \dots$ be a run on $K$
with exact linear steps for $\ell$. Then the quadratic bound along segments holds for $\ell$ on $K$
with $C = 0$, $x_1 = s_0$ since $\gamma_0 = 1$, and $\ell(x_1) \le \ell(y)$ for every $y \in K$. -/
theorem linear_objective {K : Set E} (ℓ : E →L[ℝ] ℝ) {x s : ℕ → E}
    (hrun : IsConditionalGradientRun K (fun _ => ℓ) 0 x s) :
    HasCurvatureBound K ℓ (fun _ => ℓ) 0 ∧ x 1 = s 0 ∧ ∀ y ∈ K, ℓ (x 1) ≤ ℓ y := by
  have hx1 : x 1 = s 0 := by
    rw [hrun.step 0]
    norm_num [stepSize]
  refine ⟨fun x _ s _ γ _ => ?_, hx1, fun y hy => ?_⟩
  · simp
  · rw [hx1]
    simpa using hrun.linear_le 0 y hy

/-- **For a continuous linear function $\ell$ on a convex set $K$ of diameter at most $D$, the
quadratic bound along segments holds with $C = 0$.** Let $E$ be a real normed space, $K \subseteq E$
a convex set with $\|x - y\| \le D$ for $x, y \in K$, and $\ell$ a continuous linear functional on
$E$, which is its own derivative at every point, so that its derivative is $0$-Lipschitz. Then
$\ell(x + \gamma(s - x)) \le \ell(x) + \gamma \ell(s - x)$ for all $x, s \in K$ and
$\gamma \in [0, 1]$. -/
theorem curvature_of_a_linear_function {K : Set E} (hK : Convex ℝ K) (ℓ : E →L[ℝ] ℝ) {D : ℝ}
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) : HasCurvatureBound K ℓ (fun _ => ℓ) 0 := by
  have h := curvature_of_lipschitz_derivative (f := ℓ) (L := 0) hK (fun x _ => ℓ.hasFDerivAt)
    le_rfl (fun x _ y _ => by simp) hD
  simpa using h

/-- **For $f$ convex on $K$ and differentiable at $x \in K$, and a minimizer $s$ of $f'(x)$ over $K$
with gap $f'(x)(x - s) = 0$, the point $x$ minimizes $f$ over $K$.** Let $E$ be a real normed space,
$K \subseteq E$, $f : E \to \mathbb{R}$ convex on $K$ with derivative $f'(x)$ at $x \in K$, and
$s \in E$ with $f'(x)(s) \le f'(x)(y)$ for every $y \in K$ and $f'(x)(x - s) = 0$. Then
$f(x) \le f(y)$ for every $y \in K$. -/
theorem gap_zero_gives_minimum {K : Set E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    (hf : ConvexOn ℝ K f) {x s : E} (hx : x ∈ K) (hdiff : HasFDerivAt f (f' x) x)
    (hmin : ∀ y ∈ K, f' x s ≤ f' x y) (hgap : f' x (x - s) = 0) : ∀ y ∈ K, f x ≤ f y := by
  obtain ⟨-, h⟩ := gap_bounds_error (ε := 0) hf hx hdiff (by simpa using hmin)
  intro y hy
  have := h y hy
  linarith [this.1, this.2]

/-- **After one and two steps of the conditional gradient method with linear steps optimal up to
$\varepsilon$, the errors are at most $2C/3 + \varepsilon$ and $C/2 + \varepsilon$.** Let $E$ be a
real normed space, $K \subseteq E$, $f : E \to \mathbb{R}$ convex on $K$ and differentiable at the
points of $K$ with the quadratic bound along segments with constant $C$, $\varepsilon$ a real
number, for instance $\varepsilon > 0$, and let $x_0, x_1, \dots$ and $s_0, s_1, \dots$ be a run
with linear steps optimal up to $\varepsilon$. Then $f(x_1) - f(y) \le 2C/3 + \varepsilon$ and
$f(x_2) - f(y) \le C/2 + \varepsilon$ for every $y \in K$. -/
theorem rate_after_one_and_two_steps {K : Set E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {C ε : ℝ}
    {x s : ℕ → E} (hf : ConvexOn ℝ K f) (hdiff : ∀ y ∈ K, HasFDerivAt f (f' y) y)
    (hC : HasCurvatureBound K f f' C) (hrun : IsConditionalGradientRun K f' ε x s) {y : E}
    (hy : y ∈ K) : f (x 1) - f y ≤ 2 * C / 3 + ε ∧ f (x 2) - f y ≤ C / 2 + ε := by
  have h := (error_after_k_steps hf hdiff hC hrun).2.1
  have h1 := h 1 le_rfl y hy
  have h2 := h 2 (by norm_num) y hy
  norm_num at h1 h2
  constructor <;> linarith

/-- **After one and two steps of the conditional gradient method with exact linear steps, the errors
are at most $2C/3$ and $C/2$.** Let $E$ be a real normed space, $K \subseteq E$,
$f : E \to \mathbb{R}$ convex on $K$ and differentiable at the points of $K$ with the quadratic
bound along segments with constant $C$, and let $x_0, x_1, \dots$ and $s_0, s_1, \dots$ be a run
with exact linear steps. Then $f(x_1) - f(y) \le 2C/3$ and $f(x_2) - f(y) \le C/2$ for every
$y \in K$. -/
theorem exact_rate_after_one_and_two_steps {K : Set E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {C : ℝ}
    {x s : ℕ → E} (hf : ConvexOn ℝ K f) (hdiff : ∀ y ∈ K, HasFDerivAt f (f' y) y)
    (hC : HasCurvatureBound K f f' C) (hrun : IsConditionalGradientRun K f' 0 x s) {y : E}
    (hy : y ∈ K) : f (x 1) - f y ≤ 2 * C / 3 ∧ f (x 2) - f y ≤ C / 2 := by
  simpa using rate_after_one_and_two_steps hf hdiff hC hrun hy

/-- **With exact linear steps, the window $[1, 2)$ gives the gap at most $2C$ at the first step.**
Let $E$ be a real normed space, $K \subseteq E$, $f : E \to \mathbb{R}$ convex on $K$ and
differentiable at the points of $K$ with the quadratic bound along segments with constant $C$, and
let $x_0, x_1, \dots$ and $s_0, s_1, \dots$ be a run with exact linear steps. Then
$f'(x_1)(x_1 - s_1) \le 2C$. -/
theorem gap_after_one_step {K : Set E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {C : ℝ} {x s : ℕ → E}
    (hf : ConvexOn ℝ K f) (hdiff : ∀ y ∈ K, HasFDerivAt f (f' y) y)
    (hC : HasCurvatureBound K f f' C) (hrun : IsConditionalGradientRun K f' 0 x s) :
    f' (x 1) (x 1 - s 1) ≤ 2 * C := by
  obtain ⟨k, hk1, hk2, hgap⟩ := (error_after_k_steps hf hdiff hC hrun).2.2 rfl 1 le_rfl
  obtain rfl : k = 1 := by omega
  have : 6 * C / ((1 : ℕ) + 2) = 2 * C := by norm_num; ring
  linarith

/-- **The second iterate of the conditional gradient method is
$x_2 = \frac{1}{3}s_0 + \frac{2}{3}s_1$, in the convex hull of $x_0, s_0, s_1$ and in that of
$s_0, s_1$.** Let $E$ be a real normed space, $K \subseteq E$, $\varepsilon$ a real number, $f'(x)$
continuous linear functionals on $E$, and let $x_0, x_1, \dots$ and $s_0, s_1, \dots$ be a run with
linear steps optimal up to $\varepsilon$. Then $x_2$ lies in the convex hull of $x_0, s_0, s_1$,
$x_2 = \frac{1}{3}s_0 + \frac{2}{3}s_1$, and $x_2$ lies in the convex hull of $s_0, s_1$. -/
theorem second_iterate {K : Set E} {f' : E → E →L[ℝ] ℝ} {ε : ℝ} {x s : ℕ → E}
    (hrun : IsConditionalGradientRun K f' ε x s) :
    x 2 ∈ convexHull ℝ {x 0, s 0, s 1} ∧ x 2 = (1 / 3 : ℝ) • s 0 + (2 / 3 : ℝ) • s 1 ∧
    x 2 ∈ convexHull ℝ {s 0, s 1} := by
  obtain ⟨h1, h2, h3⟩ := iterate_is_mixture hrun
  have hr : s '' ↑(Finset.range 2) = {s 0, s 1} := by
    ext y
    simp only [Finset.coe_range, Set.mem_image, Set.mem_Iio, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      interval_cases j <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num, rfl⟩
      · exact ⟨1, by norm_num, rfl⟩
  have e1 := h1 2
  have e3 := h3 2 (by norm_num)
  rw [hr] at e1 e3
  refine ⟨e1, ?_, e3⟩
  rw [h2 2 (by norm_num)]
  norm_num [Finset.sum_range_succ]

/-- **On the segment between the unit vectors $e_1$ and $e_2$ of $\mathbb{R}^2$, every continuous
linear functional has a minimizer among $e_1$ and $e_2$.** Let $\ell$ be a continuous linear
functional on $\mathbb{R}^2$. Then $\ell(e_1) \le \ell(y)$ for every $y$ of the segment, or
$\ell(e_2) \le \ell(y)$ for every $y$ of the segment. -/
theorem linear_step_at_a_vertex (ℓ : (Fin 2 → ℝ) →L[ℝ] ℝ) :
    ∃ v ∈ ({Pi.single 0 1, Pi.single 1 1} : Finset (Fin 2 → ℝ)),
      ∀ y ∈ convexHull ℝ (↑({Pi.single 0 1, Pi.single 1 1} : Finset (Fin 2 → ℝ)) :
        Set (Fin 2 → ℝ)), ℓ v ≤ ℓ y :=
  linear_minimum_at_a_point (by simp) ℓ

/-- **On the probability simplex of $\mathbb{R}^2$ with $f(x) = x_1^2 + x_2^2$, the method from
$e_1$ moves to $x_1 = e_2$ and $x_2 = (2/3, 1/3)$, with $f(x_2) = 5/9$ above the least value $1/2$,
taken at the centre, and its two linear steps are minimizers.** Let $e_1 = (1, 0)$ and
$e_2 = (0, 1)$, $\gamma_0 = 1$ and $\gamma_1 = 2/3$, and $f'(x)(v) = 2x_1v_1 + 2x_2v_2$. Then
$e_1 + \gamma_0(e_2 - e_1) = e_2$, $e_2 + \gamma_1(e_1 - e_2) = (2/3, 1/3)$, $f(2/3, 1/3) = 5/9$,
the centre $(1/2, 1/2)$ minimizes $f$ on the simplex with $f = 1/2$, and
$f'(e_1)(e_2) \le f'(e_1)(y)$ and $f'(e_2)(e_1) \le f'(e_2)(y)$ for every $y$ of the simplex. -/
theorem two_vertices :
    (Pi.single 0 1 : Fin 2 → ℝ) + stepSize 0 • (Pi.single 1 1 - Pi.single 0 1) = Pi.single 1 1 ∧
    (Pi.single 1 1 : Fin 2 → ℝ) + stepSize 1 • (Pi.single 0 1 - Pi.single 1 1) = ![2 / 3, 1 / 3] ∧
    sumSq (![2 / 3, 1 / 3] : Fin 2 → ℝ) = 5 / 9 ∧
    IsMinOn (fun x : Fin 2 → ℝ => ∑ i, x i ^ 2) (simplex 2) (simplexCenter 2) ∧
    ∑ i, simplexCenter 2 i ^ 2 = 1 / 2 ∧
    (∀ y ∈ simplex 2, sumSqDeriv (Pi.single 0 1 : Fin 2 → ℝ) (Pi.single 1 1) ≤
      sumSqDeriv (Pi.single 0 1 : Fin 2 → ℝ) y) ∧
    (∀ y ∈ simplex 2, sumSqDeriv (Pi.single 1 1 : Fin 2 → ℝ) (Pi.single 0 1) ≤
      sumSqDeriv (Pi.single 1 1 : Fin 2 → ℝ) y) := by
  refine ⟨?_, ?_, ?_, isMinOn_sum_sq_simplex (by norm_num), ?_, fun y hy => ?_, fun y hy => ?_⟩
  · norm_num [stepSize]
  · ext i
    fin_cases i <;> norm_num [stepSize]
  · norm_num [sumSq]
  · rw [sum_sq_simplexCenter (by norm_num)]
    norm_num
  · have := hy.1 0
    simp [sumSqDeriv]
    linarith
  · have := hy.1 1
    simp [sumSqDeriv]
    linarith

/-- **On the probability simplex of $\mathbb{R}^3$, whose least value of the sum of squares is $1/3$
at the centre, every point with at most two nonzero coordinates has a sum of squares at least
$1/2$.** Let $x \in \mathbb{R}^3$ with $x_i \ge 0$, $x_1 + x_2 + x_3 = 1$ and at most two nonzero
coordinates. Then the centre $(1/3, 1/3, 1/3)$ has sum of squares $1/3$, and
$x_1^2 + x_2^2 + x_3^2 \ge 1/2$. -/
theorem two_of_three_vertices {x : Fin 3 → ℝ} (hx : x ∈ simplex 3)
    (hcard : (Finset.univ.filter fun i => x i ≠ 0).card ≤ 2) :
    ∑ i, simplexCenter 3 i ^ 2 = 1 / 3 ∧ 1 / 2 ≤ sumSq x := by
  have h := (few_vertices_far_from_minimum (d := 3) 1).2.2.1 x hx (by simpa using hcard)
  refine ⟨by rw [sum_sq_simplexCenter (by norm_num)]; norm_num, ?_⟩
  norm_num at h
  linarith

end MathlibExtTest.Analysis.Convex.ConditionalGradient
