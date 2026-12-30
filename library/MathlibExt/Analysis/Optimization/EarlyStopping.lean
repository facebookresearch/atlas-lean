/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.GradientDescentExponent
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Stopping early is a penalty on the distance to the start

A model is trained further on new data, but only for a few steps, so that it does not move far
from where it started. Another way is to train to the end with a penalty on the distance to the
start. How different are the two?

For a quadratic loss $f(w) = \frac{1}{2}\langle w, Hw\rangle - \langle b, w\rangle$ with $H$
symmetric and $0 \le \eta H \le 1$, compare $t$ steps of gradient descent of size $\eta$ from a
start $w_0$ with the minimizer $v_\lambda$ of $f(w) + \frac{\lambda}{2}\|w - w_0\|^2$.

* `quadratic`: the quadratic loss $f$.
* `gradient_steps`: the gradient of $f$ is $Hw - b$; the points of gradient descent from $w_0$
  are $w_0$ plus those from $0$ for $b - Hw_0$; from $0$, $w_t = \sum_{k<t}\eta(1 - \eta H)^k b$,
  and along an eigenvector $e$ of eigenvalue $h$,
  $h\langle w_t, e\rangle = (1 - (1 - \eta h)^t)\langle b, e\rangle$.
* `ridge_point`: for $\langle Hx, x\rangle \ge 0$ and $\lambda > 0$, the equation
  $Hv + \lambda(v - w_0) = b$ has exactly one solution, it is the only minimizer of
  $f(w) + \frac{\lambda}{2}\|w - w_0\|^2$, and along an eigenvector $e$ of eigenvalue $h$,
  $(h + \lambda)\langle v - w_0, e\rangle = \langle b - Hw_0, e\rangle$.
* `shrinkage_factors`: for $0 \le u \le 1$, every number $t$ of steps and $x = tu$,
  $x/(1 + x) \le 1 - (1 - u)^t \le \min(1, x) \le 2x/(1 + x)$, and for $t = 1$ and $u = 1$ the
  factor $1 - (1 - u)^t$ equals $2x/(1 + x)$.
* `steps_as_penalty`: for $0 \le \eta H \le 1$, $\eta > 0$, $t \ge 1$ and $\lambda = 1/(\eta t)$,
  along every eigenvector the coordinates of $w_t - w_0$ and $v_\lambda - w_0$ have a nonnegative
  product and $|v_\lambda - w_0| \le |w_t - w_0| \le 2|v_\lambda - w_0|$, coordinatewise and in
  norm.
* `error_bound`: in finitely many directions $j$ with $0 \le h_j$ and $\eta h_j \le 1$, $\eta > 0$,
  the estimate of a value $\beta_j$ from an observation with a noise of mean $0$ and finite variance
  has, with the factor of $t$ steps, a bias part not larger and a noise part at most $4$ times those
  with the factor of the penalty of weight $1/(\eta t)$; so the total mean squared error is at most
  $4$ times as large.
* `more_steps`: for $0 \le \eta H \le 1$ and $\eta > 0$, $\|w_t - w_0\|$ does not decrease with $t$,
  and $\|v_\lambda - w_0\|$ does not decrease when $\lambda > 0$ falls.

**Reading.** Let $0 \le \eta H \le 1$, $\eta > 0$ and $t \ge 1$. In every eigen-direction, the point
after $t$ steps of size $\eta$ is on the same side of the start as the minimizer with the penalty of
weight $1/(\eta t)$, and between one and two times as far from the start; in norm, too, it is
between one and two times as far from the start. Along an eigenvector of eigenvalue $h$, with the
start $0$, the coordinate of the point after $t$ steps times $h$ is the coordinate of $b$ times $1 -
(1 - \eta h)^t$.

Not claimed: losses that are not quadratic, stochastic gradients, how to choose $t$, and that the
constant $4$ is the best.

## References

* A. Ali, J. Z. Kolter and R. J. Tibshirani, *A Continuous-Time View of Early Stopping for Least
  Squares Regression*, AISTATS 2019, PMLR 89, 1370–1378 (arXiv:1810.10082v4), supplement S.1, proof
  of Lemma 3 (not read; unverified).
* Y. Yao, L. Rosasco and A. Caponnetto, *On Early Stopping in Gradient Descent Learning*,
  Constructive Approximation 26 (2007), 289–315, Proposition 4.2 (not read; unverified).
* G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed., Duxbury, 2002, equation (7.3.1)
  (not read; unverified).
* L. Landweber, *An iteration formula for Fredholm integral equations of the first kind*, Amer. J.
  Math. 73(3) (1951), 615–624 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Analysis.Optimization.EarlyStopping

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Quadratic loss.** For a real inner product space $E$, a linear map $H$ of $E$ and $b \in E$,
the function $f_b(w) = \frac{1}{2}\langle w, Hw\rangle - \langle b, w\rangle$ on $E$. When $E$ has
finite dimension and $H$ is symmetric, its gradient is $Hw - b$.

Source: introduced here. -/
noncomputable def quadratic (H : E →ₗ[ℝ] E) (b : E) (w : E) : ℝ :=
  ⟪w, H w⟫ / 2 - ⟪b, w⟫

-- The gradient of the quadratic loss is `H w - b`.
private theorem gradient_quadratic {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric) (b w : E) :
    gradient (quadratic H b) w = H w - b := by
  set H' : E →L[ℝ] E := LinearMap.toContinuousLinearMap H
  have h1 : HasFDerivAt (fun x : E => ⟪x, H' x⟫) _ w :=
    (hasFDerivAt_id w).inner ℝ H'.hasFDerivAt
  have h2 := (h1.mul_const (1 / 2 : ℝ)).sub ((innerSL ℝ b).hasFDerivAt (x := w))
  have hf : quadratic H b = fun x => ⟪x, H' x⟫ * (1 / 2) - innerSL ℝ b x := by
    funext x
    simp only [quadratic, innerSL_apply_apply, H', LinearMap.coe_toContinuousLinearMap']
    ring
  refine HasGradientAt.gradient ((hasGradientAt_iff_hasFDerivAt).2 ?_)
  rw [hf]
  refine h2.congr_fderiv ?_
  ext d
  simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, H',
    LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
  rw [← hH w d, inner_sub_left, real_inner_comm (H w) d]
  ring

-- The iterates from `w₀` are `w₀` plus the iterates from `0` for `b - H w₀`.
private theorem trajectory_translate {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric) (b w₀ : E) (η : ℝ)
    (t : ℕ) :
    gradientDescentTrajectory (quadratic H b) (fun _ => η) w₀ t - w₀ =
      gradientDescentTrajectory (quadratic H (b - H w₀)) (fun _ => η) 0 t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [gradientDescentTrajectory_succ, gradient_quadratic hH, gradientDescentTrajectory_succ,
      gradient_quadratic hH, ← ih, map_sub]
    module

-- The coordinate of the iterates from `0` along an eigenvector.
private theorem inner_trajectory {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric) (b : E) (η : ℝ) {e : E}
    {h : ℝ} (he : H e = h • e) (t : ℕ) :
    ⟪gradientDescentTrajectory (quadratic H b) (fun _ => η) 0 t, e⟫ =
      (∑ k ∈ range t, η * (1 - η * h) ^ k) * ⟪b, e⟫ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [gradientDescentTrajectory_succ, gradient_quadratic hH, inner_sub_left, real_inner_smul_left,
      inner_sub_left, hH, he,
      real_inner_smul_right, ih, sum_range_succ']
    have hs : ∑ k ∈ range t, η * (1 - η * h) ^ (k + 1) =
        (1 - η * h) * ∑ k ∈ range t, η * (1 - η * h) ^ k := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [hs]
    ring

-- `h` times the sum of the step weights is `1 - (1 - η h)^t`.
private theorem mul_sum_weights (η h : ℝ) (t : ℕ) :
    h * ∑ k ∈ range t, η * (1 - η * h) ^ k = 1 - (1 - η * h) ^ t := by
  rw [mul_sum]
  have e1 : ∀ k ∈ range t, h * (η * (1 - η * h) ^ k) =
      (1 - η * h) ^ k - (1 - η * h) ^ (k + 1) := fun k _ => by ring
  rw [sum_congr rfl e1, sum_range_sub']
  simp

/-- **For a symmetric linear map $H$ of a finite-dimensional real inner product space and $b \in E$,
the gradient of $f_b(w) = \frac{1}{2}\langle w, Hw\rangle - \langle b, w\rangle$ is $Hw - b$;
gradient descent with a constant step $\eta$ from $w_0$ is $w_0$ plus gradient descent from $0$ for
$b - Hw_0$; from $0$ the point after $t$ steps is $\sum_{k<t} \eta(I - \eta H)^k b$; and along an
eigenvector $e$ of eigenvalue $h$ its coordinate is
$\sum_{k<t} \eta(1 - \eta h)^k \langle b, e\rangle$, with $h$ times it equal to
$(1 - (1 - \eta h)^t)\langle b, e\rangle$.** Let $E$ be a finite-dimensional real inner product
space, $H$ a symmetric linear map of $E$ and $b \in E$, and let
$f_b(w) = \frac{1}{2}\langle w, Hw\rangle - \langle b, w\rangle$. For a step $\eta$ and a start
$w_0 \in E$, let $w_t(b, w_0)$ be the point after $t$ steps of gradient descent on $f_b$ with the
constant step $\eta$ from $w_0$: $w_0(b, w_0) = w_0$ and $w_{k+1} = w_k - \eta \nabla f_b(w_k)$. Let
$I$ be the identity of $E$. Then:

1. $\nabla f_b(w) = Hw - b$ for every $w \in E$;
2. $w_t(b, w_0) - w_0 = w_t(b - Hw_0, 0)$ for every $t$;
3. $w_t(b, 0) = \sum_{k=0}^{t-1} \eta (I - \eta H)^k b$ for every $t$;
4. for every $e \in E$ and real $h$ with $He = he$ and every $t$, with
   $S_t = \sum_{k=0}^{t-1} \eta(1 - \eta h)^k$,
   $\langle w_t(b, 0), e\rangle = S_t\langle b, e\rangle$ and
   $h\langle w_t(b, 0), e\rangle = (1 - (1 - \eta h)^t)\langle b, e\rangle$.

Source: items 3 and 4 for $H = X^\top X/n$, $b = X^\top y/n$ and the start $0$, with $X$ a real $n
\times p$ matrix and $y \in \mathbb{R}^n$, are derived in the eigenbasis of $H$ in A. Ali, J. Z.
Kolter and R. J. Tibshirani, *A Continuous-Time View of Early Stopping for Least Squares
Regression*, AISTATS 2019, PMLR 89, 1370–1378 (arXiv:1810.10082v4), supplement S.1, proof of Lemma 3
(not read; unverified); items 2 and 3 for positive operators are in Y. Yao, L. Rosasco and A.
Caponnetto, *On Early Stopping in Gradient Descent Learning*, Constructive Approximation 26 (2007),
289–315, Proposition 4.2 (not read; unverified). For $H = A^* A$ and $b = A^* y$, where $A^*$ is the
adjoint of a linear map $A$, gradient descent on such a quadratic is the iteration of L. Landweber,
*An iteration formula for Fredholm integral equations of the first kind*, Amer. J. Math. 73(3)
(1951), 615–624 (not read; unverified) for the equation $Aw = y$. Derived here: item 1, and items 2
to 4 for every symmetric $H$, every vector $b$, every step and every start, with their proofs. -/
theorem gradient_steps {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric) (b w₀ : E) (η : ℝ) :
    (∀ w, gradient (quadratic H b) w = H w - b) ∧
      (∀ t, gradientDescentTrajectory (quadratic H b) (fun _ => η) w₀ t - w₀ =
        gradientDescentTrajectory (quadratic H (b - H w₀)) (fun _ => η) 0 t) ∧
      (∀ t, gradientDescentTrajectory (quadratic H b) (fun _ => η) 0 t =
        ∑ k ∈ range t, η • (((LinearMap.id - η • H : E →ₗ[ℝ] E) ^ k) b)) ∧
      ∀ (e : E) (h : ℝ), H e = h • e → ∀ t,
        ⟪gradientDescentTrajectory (quadratic H b) (fun _ => η) 0 t, e⟫ =
            (∑ k ∈ range t, η * (1 - η * h) ^ k) * ⟪b, e⟫ ∧
          h * ⟪gradientDescentTrajectory (quadratic H b) (fun _ => η) 0 t, e⟫ =
            (1 - (1 - η * h) ^ t) * ⟪b, e⟫ := by
  refine ⟨gradient_quadratic hH b, trajectory_translate hH b w₀ η, fun t => ?_,
    fun e h he t => ⟨inner_trajectory hH b η he t, ?_⟩⟩
  · induction t with
    | zero => simp
    | succ t ih =>
      set A : E →ₗ[ℝ] E := LinearMap.id - η • H with hAdef
      rw [gradientDescentTrajectory_succ, gradient_quadratic hH, ih, sum_range_succ', pow_zero,
        one_apply_eq_self]
      have hA : ∀ k, (A ^ (k + 1)) b = A ((A ^ k) b) := fun k => by
        rw [pow_succ', mul_apply_eq_comp]
      simp only [hA, ← map_smul]
      rw [← map_sum, hAdef, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply]
      module
  · rw [inner_trajectory hH b η he t, ← mul_assoc, mul_sum_weights]

/-! ### The penalized minimizer -/

-- The penalized objective at `w` exceeds its value at a solution `v` of the penalized normal
-- equation by `⟪H (w - v), w - v⟫ / 2 + λ ‖w - v‖² / 2`.
omit [FiniteDimensional ℝ E] in
private theorem penalized_sub {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric) {b w₀ v : E} {lam : ℝ}
    (hv : H v + lam • (v - w₀) = b) (w : E) :
    quadratic H b w + lam / 2 * ‖w - w₀‖ ^ 2 - (quadratic H b v + lam / 2 * ‖v - w₀‖ ^ 2) =
      ⟪H (w - v), w - v⟫ / 2 + lam / 2 * ‖w - v‖ ^ 2 := by
  have hw : w = v + (w - v) := by abel
  set d := w - v
  rw [hw]
  have a1 : ⟪d, H v⟫ = ⟪v, H d⟫ := by rw [real_inner_comm, hH]
  have a2 : ⟪H v, v⟫ = ⟪v, H v⟫ := real_inner_comm _ _
  have a4 : ⟪H d, d⟫ = ⟪d, H d⟫ := real_inner_comm _ _
  have a5 : ⟪H v, d⟫ = ⟪v, H d⟫ := hH v d
  simp only [quadratic, map_add, inner_add_left, inner_add_right]
  rw [show v + d - w₀ = (v - w₀) + d by abel, ← hv]
  rw [@norm_add_sq_real, inner_add_left, inner_add_left]
  simp only [real_inner_smul_left]
  rw [a1, a2, a4, a5]
  ring

/-- **For a symmetric linear map $H$ of a finite-dimensional real inner product space with
$\langle Hx, x\rangle \ge 0$ for every $x$, vectors $b$ and $w_0$ and $\lambda > 0$, the equation
$Hv + \lambda(v - w_0) = b$ has exactly one solution $v$, which is the only minimizer of
$f_b(w) + \frac{\lambda}{2}\|w - w_0\|^2$, and along an eigenvector $e$ of eigenvalue $h$,
$(h + \lambda)\langle v - w_0, e\rangle = \langle b - Hw_0, e\rangle$.** Let $E$ be a
finite-dimensional real inner product space, $H$ a symmetric linear map of $E$ and $b \in E$, and
let $f_b(w) = \frac{1}{2}\langle w, Hw\rangle - \langle b, w\rangle$. Suppose
$\langle Hx, x\rangle \ge 0$ for every $x \in E$, and let $w_0 \in E$ and $\lambda > 0$. Write
$F(w) = f_b(w) + \frac{\lambda}{2}\|w - w_0\|^2$. Then:

1. there is exactly one $v \in E$ with $Hv + \lambda(v - w_0) = b$;
2. for every such $v$ and every $w \in E$, $F(v) \le F(w)$;
3. for every such $v$, every $w \in E$ with $F(w) \le F(v)$ is $v$;
4. for every such $v$, every $e \in E$ and real $h$ with $He = he$,
   $(h + \lambda)\langle v - w_0, e\rangle = \langle b - Hw_0, e\rangle$.

Source: derived here. -/
theorem ridge_point {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric) (hpos : ∀ x, 0 ≤ ⟪H x, x⟫) (b w₀ : E)
    {lam : ℝ} (hlam : 0 < lam) :
    (∃! v, H v + lam • (v - w₀) = b) ∧
      ∀ v, H v + lam • (v - w₀) = b →
        (∀ w, quadratic H b v + lam / 2 * ‖v - w₀‖ ^ 2 ≤
          quadratic H b w + lam / 2 * ‖w - w₀‖ ^ 2) ∧
        (∀ w, quadratic H b w + lam / 2 * ‖w - w₀‖ ^ 2 ≤
          quadratic H b v + lam / 2 * ‖v - w₀‖ ^ 2 → w = v) ∧
        ∀ (e : E) (h : ℝ), H e = h • e → (h + lam) * ⟪v - w₀, e⟫ = ⟪b - H w₀, e⟫ := by
  -- the map `H + λ` is injective, hence surjective
  set L : E →ₗ[ℝ] E := H + lam • LinearMap.id with hL
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : ⟪L x, x⟫ = 0 := by rw [hx, inner_zero_left]
    simp only [hL, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
    have h2 := hpos x
    have h3 : lam * ‖x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x‖]
    have h4 : ‖x‖ ^ 2 = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h hlam.ne'
      · exact h
    simpa using h4
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.1 hinj
  have heq : ∀ v, H v + lam • (v - w₀) = b ↔ L v = b + lam • w₀ := fun v => by
    simp only [hL, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_sub]
    constructor <;> intro h
    · rw [← h]; abel
    · rw [show H v + (lam • v - lam • w₀) = (H v + lam • v) - lam • w₀ by abel, h]; abel
  refine ⟨?_, fun v hv => ⟨fun w => ?_, fun w hw => ?_, fun e h he => ?_⟩⟩
  · obtain ⟨v, hv⟩ := hsurj (b + lam • w₀)
    exact ⟨v, (heq v).2 hv, fun v' hv' => hinj (((heq v').1 hv').trans hv.symm)⟩
  · have := penalized_sub hH hv w
    have h1 := hpos (w - v)
    have h2 : 0 ≤ lam / 2 * ‖w - v‖ ^ 2 := by positivity
    linarith
  · have := penalized_sub hH hv w
    have h1 := hpos (w - v)
    have h3 : lam / 2 * ‖w - v‖ ^ 2 ≤ 0 := by linarith
    have h4 : ‖w - v‖ ^ 2 = 0 := le_antisymm (by
      have : 0 < lam / 2 := by positivity
      nlinarith [sq_nonneg ‖w - v‖]) (sq_nonneg _)
    have : ‖w - v‖ = 0 := by simpa using h4
    rwa [norm_eq_zero, sub_eq_zero] at this
  · have h1 : ⟪H v + lam • (v - w₀), e⟫ = ⟪b, e⟫ := by rw [hv]
    have hHv : ⟪H v, e⟫ = h * ⟪v, e⟫ := by rw [hH, he, real_inner_smul_right]
    have hHw : ⟪H w₀, e⟫ = h * ⟪w₀, e⟫ := by rw [hH, he, real_inner_smul_right]
    rw [inner_add_left, real_inner_smul_left, hHv, inner_sub_left] at h1
    rw [inner_sub_left, inner_sub_left, hHw]
    linarith

/-! ### The two shrinkage factors -/

/-- **For $0 \le u \le 1$, every number $t$ of steps and $x = tu$,
$x/(1 + x) \le 1 - (1 - u)^t \le \min(1, x) \le 2x/(1 + x)$, and for $t = 1$ and $u = 1$ the factor
$1 - (1 - u)^t$ equals $2x/(1 + x)$.** Let $0 \le u \le 1$ be real, $t$ a natural number and
$x = tu$. Then:

1. $x/(1 + x) \le 1 - (1 - u)^t$;
2. $1 - (1 - u)^t \le \min(1, x)$;
3. $\min(1, x) \le 2x/(1 + x)$;
4. if $t = 1$ and $u = 1$, then $1 - (1 - u)^t = 2x/(1 + x)$.

Source: derived here. -/
theorem shrinkage_factors {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (t : ℕ) :
    t * u / (1 + t * u) ≤ 1 - (1 - u) ^ t ∧ 1 - (1 - u) ^ t ≤ min 1 (t * u) ∧
      min 1 (t * u) ≤ 2 * (t * u) / (1 + t * u) ∧
      (t = 1 → u = 1 → 1 - (1 - u) ^ t = 2 * (t * u) / (1 + t * u)) := by
  have hx : 0 ≤ (t : ℝ) * u := mul_nonneg (Nat.cast_nonneg t) hu0
  have hpos : 0 < 1 + (t : ℝ) * u := by linarith
  have h1u : 0 ≤ 1 - u := by linarith
  refine ⟨?_, le_min ?_ ?_, ?_, fun h1 h2 => ?_⟩
  · -- `(1 - u)^t (1 + t u) ≤ (1 - u)^t (1 + u)^t = (1 - u²)^t ≤ 1`
    have hb : 1 + (t : ℝ) * u ≤ (1 + u) ^ t := one_add_mul_le_pow (by linarith) t
    have hprod : (1 - u) ^ t * (1 + u) ^ t ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have hle : (1 - u) ^ t * (1 + t * u) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hb (pow_nonneg h1u t)).trans hprod
    rw [div_le_iff₀ hpos]
    nlinarith
  · have := pow_nonneg h1u t
    linarith
  · have hb : 1 + (t : ℝ) * (-u) ≤ (1 + -u) ^ t := one_add_mul_le_pow (by linarith) t
    rw [← sub_eq_add_neg] at hb
    linarith
  · rcases le_total ((t : ℝ) * u) 1 with h | h
    · rw [min_eq_right h, le_div_iff₀ hpos]
      nlinarith
    · rw [min_eq_left h, le_div_iff₀ hpos]
      linarith
  · subst h1 h2
    norm_num

/-! ### Steps as a penalty -/

-- The coordinate of a solution of the penalized normal equation along an eigenvector.
omit [FiniteDimensional ℝ E] in
private theorem inner_ridge {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric) {b w₀ v : E} {lam : ℝ}
    (hv : H v + lam • (v - w₀) = b) {e : E} {h : ℝ} (he : H e = h • e) :
    (h + lam) * ⟪v - w₀, e⟫ = ⟪b - H w₀, e⟫ := by
  have h1 : ⟪H v + lam • (v - w₀), e⟫ = ⟪b, e⟫ := by rw [hv]
  have hHv : ⟪H v, e⟫ = h * ⟪v, e⟫ := by rw [hH, he, real_inner_smul_right]
  have hHw : ⟪H w₀, e⟫ = h * ⟪w₀, e⟫ := by rw [hH, he, real_inner_smul_right]
  rw [inner_add_left, real_inner_smul_left, hHv, inner_sub_left] at h1
  rw [inner_sub_left, inner_sub_left, hHw]
  linarith

-- The sum of the step weights lies between `1 / (h + λ)` and `2 / (h + λ)` for `λ = 1 / (η t)`.
private theorem weights_bounds {η h : ℝ} (hη : 0 < η) (h0 : 0 ≤ h) (hηh : η * h ≤ 1) {t : ℕ}
    (ht : 1 ≤ t) :
    1 / (h + 1 / (η * t)) ≤ ∑ k ∈ range t, η * (1 - η * h) ^ k ∧
      ∑ k ∈ range t, η * (1 - η * h) ^ k ≤ 2 / (h + 1 / (η * t)) := by
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hηt : 0 < η * t := by positivity
  have e1 : 1 / (h + 1 / (η * t)) = η * t / (1 + t * (η * h)) := by
    field_simp
    ring
  have e2 : 2 / (h + 1 / (η * t)) = 2 * (η * t) / (1 + t * (η * h)) := by
    field_simp
    ring
  rw [e1, e2]
  rcases h0.eq_or_lt with hz | hpos
  · subst hz
    simp only [mul_zero, sub_zero, one_pow, mul_one, sum_const, card_range, nsmul_eq_mul,
      add_zero, div_one]
    constructor <;> nlinarith
  · obtain ⟨hl, -, hu, -⟩ := shrinkage_factors (u := η * h) (by positivity) hηh t
    have hm := mul_sum_weights η h t
    have hmin : min 1 ((t : ℝ) * (η * h)) ≤ 2 * (t * (η * h)) / (1 + t * (η * h)) := hu
    obtain ⟨-, hup, -⟩ := shrinkage_factors (u := η * h) (by positivity) hηh t
    have hS : 1 - (1 - η * h) ^ t ≤ 2 * (t * (η * h)) / (1 + t * (η * h)) := hup.trans hmin
    set S := ∑ k ∈ range t, η * (1 - η * h) ^ k
    have hD : 0 < 1 + t * (η * h) := by positivity
    rw [← hm] at hl hS
    constructor
    · rw [div_le_iff₀ hD]
      rw [div_le_iff₀ hD] at hl
      nlinarith
    · rw [le_div_iff₀ hD]
      rw [le_div_iff₀ hD] at hS
      nlinarith

/-- **For a symmetric linear map $H$ of a finite-dimensional real inner product space with
$0 \le \eta H \le 1$ and $\eta > 0$, $t \ge 1$ steps of gradient descent of size $\eta$ on $f_b$
from $w_0$ and the solution $v$ of $Hv + \frac{1}{\eta t}(v - w_0) = b$, along every eigenvector $e$
of $H$ the coordinates of $w_t - w_0$ and $v - w_0$ have a nonnegative product and
$|\langle v - w_0, e\rangle| \le |\langle w_t - w_0, e\rangle| \le 2|\langle v - w_0, e\rangle|$,
and $\|v - w_0\| \le \|w_t - w_0\| \le 2\|v - w_0\|$.** Let $E$ be a finite-dimensional real inner
product space, $H$ a symmetric linear map of $E$ and $b \in E$, and let
$f_b(w) = \frac{1}{2}\langle w, Hw\rangle - \langle b, w\rangle$. For a step $\eta$ and a start
$w_0 \in E$, let $w_t(b, w_0)$ be the point after $t$ steps of gradient descent on $f_b$ with the
constant step $\eta$ from $w_0$: $w_0(b, w_0) = w_0$ and $w_{k+1} = w_k - \eta \nabla f_b(w_k)$.
Suppose $\eta > 0$ and $0 \le \langle Hx, x\rangle$ and $\eta\langle Hx, x\rangle \le \|x\|^2$ for
every $x \in E$, that is, $0 \le \eta H \le 1$. Let $t \ge 1$, write $w_t = w_t(b, w_0)$, and let
$v \in E$ satisfy $Hv + \frac{1}{\eta t}(v - w_0) = b$. Then:

1. for every $e \in E$ and real $h$ with $He = he$,
   $\langle w_t - w_0, e\rangle\langle v - w_0, e\rangle \ge 0$ and
   $|\langle v - w_0, e\rangle| \le |\langle w_t - w_0, e\rangle| \le 2|\langle v - w_0, e\rangle|$;
2. $\|v - w_0\| \le \|w_t - w_0\|$;
3. $\|w_t - w_0\| \le 2\|v - w_0\|$.

Source: derived here. The comparison of early-stopped gradient descent with a quadratic penalty is
the subject of A. Ali, J. Z. Kolter and R. J. Tibshirani, *A Continuous-Time View of Early Stopping
for Least Squares Regression*, AISTATS 2019, PMLR 89, 1370–1378 (arXiv:1810.10082v4) (not read;
unverified), for gradient flow on least squares. -/
theorem steps_as_penalty {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric) {η : ℝ} (hη : 0 < η)
    (hH01 : ∀ x, 0 ≤ ⟪H x, x⟫ ∧ η * ⟪H x, x⟫ ≤ ‖x‖ ^ 2) (b w₀ : E) {t : ℕ} (ht : 1 ≤ t)
    {v : E} (hv : H v + (1 / (η * t)) • (v - w₀) = b) :
    let w := gradientDescentTrajectory (quadratic H b) (fun _ => η) w₀ t
    (∀ (e : E) (h : ℝ), H e = h • e →
      0 ≤ ⟪w - w₀, e⟫ * ⟪v - w₀, e⟫ ∧ |⟪v - w₀, e⟫| ≤ |⟪w - w₀, e⟫| ∧
        |⟪w - w₀, e⟫| ≤ 2 * |⟪v - w₀, e⟫|) ∧
      ‖v - w₀‖ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * ‖v - w₀‖ := by
  intro w
  have hηt : 0 < η * t := by
    have : (0 : ℝ) < t := by exact_mod_cast ht
    positivity
  -- the statement along one eigenvector
  have hdir : ∀ (e : E) (h : ℝ), H e = h • e →
      0 ≤ ⟪w - w₀, e⟫ * ⟪v - w₀, e⟫ ∧ |⟪v - w₀, e⟫| ≤ |⟪w - w₀, e⟫| ∧
        |⟪w - w₀, e⟫| ≤ 2 * |⟪v - w₀, e⟫| := by
    intro e h he
    rcases eq_or_ne e 0 with h0 | hne
    · subst h0
      simp
    have he2 : 0 < ‖e‖ ^ 2 := by positivity
    have hHe : ⟪H e, e⟫ = h * ‖e‖ ^ 2 := by
      rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq]
    obtain ⟨hp1, hp2⟩ := hH01 e
    rw [hHe] at hp1 hp2
    have hh0 : 0 ≤ h := by
      by_contra hneg
      push Not at hneg
      nlinarith
    have hηh : η * h ≤ 1 := by nlinarith
    have hw : ⟪w - w₀, e⟫ = (∑ k ∈ range t, η * (1 - η * h) ^ k) * ⟪b - H w₀, e⟫ := by
      simp only [w]
      rw [trajectory_translate hH, inner_trajectory hH _ η he]
    have hlam : 0 < h + 1 / (η * t) := by positivity
    have hvv : ⟪v - w₀, e⟫ = 1 / (h + 1 / (η * t)) * ⟪b - H w₀, e⟫ := by
      rw [← inner_ridge hH hv he, ← mul_assoc, one_div, inv_mul_cancel₀ hlam.ne', one_mul]
    obtain ⟨hlo, hhi⟩ := weights_bounds hη hh0 hηh ht
    set S := ∑ k ∈ range t, η * (1 - η * h) ^ k
    set c := 1 / (h + 1 / (η * t))
    have hc : 0 < c := by positivity
    have hS : 0 < S := lt_of_lt_of_le hc hlo
    rw [hw, hvv, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hS]
    refine ⟨?_, mul_le_mul_of_nonneg_right hlo (abs_nonneg _), ?_⟩
    · have : 0 ≤ S * c := by positivity
      nlinarith [sq_nonneg ⟪b - H w₀, e⟫]
    · have h2c : S ≤ 2 * c := by
        have : 2 / (h + 1 / (η * t)) = 2 * c := by simp only [c]; ring
        linarith
      nlinarith [abs_nonneg ⟪b - H w₀, e⟫]
  refine ⟨hdir, ?_⟩
  -- the norms, through an orthonormal basis of eigenvectors
  set B := hH.eigenvectorBasis rfl
  have hco : ∀ i, |⟪v - w₀, B i⟫| ≤ |⟪w - w₀, B i⟫| ∧ |⟪w - w₀, B i⟫| ≤ 2 * |⟪v - w₀, B i⟫| :=
    fun i => (hdir (B i) _ (hH.apply_eigenvectorBasis rfl i)).2
  have hsq1 : ‖v - w₀‖ ^ 2 ≤ ‖w - w₀‖ ^ 2 := by
    rw [← B.sum_sq_inner_left, ← B.sum_sq_inner_left]
    refine sum_le_sum fun i _ => ?_
    rw [← sq_abs, ← sq_abs ⟪w - w₀, B i⟫]
    exact pow_le_pow_left₀ (abs_nonneg _) (hco i).1 2
  have hsq2 : ‖w - w₀‖ ^ 2 ≤ (2 * ‖v - w₀‖) ^ 2 := by
    rw [mul_pow, ← B.sum_sq_inner_left, ← B.sum_sq_inner_left, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sq_abs, ← sq_abs ⟪v - w₀, B i⟫, show (2 : ℝ) ^ 2 * |⟪v - w₀, B i⟫| ^ 2 =
      (2 * |⟪v - w₀, B i⟫|) ^ 2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) (hco i).2 2
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq1,
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq2⟩

/-! ### The error in one direction -/

/-- **For finitely many directions $j$ with $0 \le h_j$ and $\eta h_j \le 1$, $\eta > 0$, true
values $\beta_j$ and noises $\xi_j$ of mean $0$ and finite variance on a probability space, the mean
squared error of the estimate $c(\beta_j + \xi_j)$ is $(1 - c)^2\beta_j^2 + c^2\mathrm{Var}(\xi_j)$;
for every number $t$ of steps the factor $q_j = 1 - (1 - \eta h_j)^t$ has a bias part at most that
of $r_j = \eta t h_j/(1 + \eta t h_j)$ and a noise part at most $4$ times that of $r_j$, so the
total mean squared error with the factors $q_j$ is at most $4$ times that with the factors $r_j$.**
Let $(\Omega, P)$ be a probability space and let a finite set of directions $j$ carry real numbers
$\beta_j$ and $h_j$ and square-integrable real random variables $\xi_j$ with $E\xi_j = 0$. Let
$\eta > 0$ with $0 \le h_j$ and $\eta h_j \le 1$ for every $j$, and let $t$ be a natural number.
Write $q_j = 1 - (1 - \eta h_j)^t$, $r_j = \eta t h_j/(1 + \eta t h_j)$ and
$\mathrm{err}_j(c) = E[(c(\beta_j + \xi_j) - \beta_j)^2]$. Then:

1. $\mathrm{err}_j(c) = (1 - c)^2\beta_j^2 + c^2\mathrm{Var}(\xi_j)$ for every $j$ and real $c$;
2. for every $j$, $(1 - q_j)^2\beta_j^2 \le (1 - r_j)^2\beta_j^2$ and
   $q_j^2\mathrm{Var}(\xi_j) \le 4r_j^2\mathrm{Var}(\xi_j)$;
3. $\sum_j \mathrm{err}_j(q_j) \le 4\sum_j \mathrm{err}_j(r_j)$.

Source: item 1 is a case of the decomposition of the mean squared error into the variance and the
squared bias: G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed., Duxbury, 2002, equation
(7.3.1) (not read; unverified). Derived here: items 2 and 3, with their proofs. -/
theorem error_bound {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] {ξ : ι → Ω → ℝ} (hξ : ∀ j, MemLp (ξ j) 2 μ) (hmean : ∀ j, μ[ξ j] = 0)
    (β h : ι → ℝ) {η : ℝ} (hη : 0 < η) (h0 : ∀ j, 0 ≤ h j) (hηh : ∀ j, η * h j ≤ 1) (t : ℕ) :
    let q : ι → ℝ := fun j => 1 - (1 - η * h j) ^ t
    let r : ι → ℝ := fun j => η * t * h j / (1 + η * t * h j)
    let err : ι → ℝ → ℝ := fun j c => ∫ ω, (c * (β j + ξ j ω) - β j) ^ 2 ∂μ
    (∀ j c, err j c = (1 - c) ^ 2 * β j ^ 2 + c ^ 2 * Var[ξ j; μ]) ∧
      (∀ j, (1 - q j) ^ 2 * β j ^ 2 ≤ (1 - r j) ^ 2 * β j ^ 2 ∧
        q j ^ 2 * Var[ξ j; μ] ≤ 4 * (r j ^ 2 * Var[ξ j; μ])) ∧
      ∑ j, err j (q j) ≤ 4 * ∑ j, err j (r j) := by
  intro q r err
  -- the mean squared error of a factor `c`
  have herr : ∀ j c, err j c = (1 - c) ^ 2 * β j ^ 2 + c ^ 2 * Var[ξ j; μ] := by
    intro j c
    have hi1 : Integrable (ξ j) μ := (hξ j).integrable one_le_two
    have hi2 : Integrable (fun ω => ξ j ω ^ 2) μ := (hξ j).integrable_sq
    have hvar : Var[ξ j; μ] = ∫ ω, ξ j ω ^ 2 ∂μ :=
      variance_of_integral_eq_zero (hξ j).aemeasurable (hmean j)
    have e : (fun ω => (c * (β j + ξ j ω) - β j) ^ 2) = fun ω =>
        (1 - c) ^ 2 * β j ^ 2 - 2 * (1 - c) * c * β j * ξ j ω + c ^ 2 * ξ j ω ^ 2 := by
      funext ω
      ring
    have h1 : Integrable (fun ω => (1 - c) ^ 2 * β j ^ 2 - 2 * (1 - c) * c * β j * ξ j ω) μ :=
      (integrable_const _).sub (hi1.const_mul _)
    have h2 : Integrable (fun ω => c ^ 2 * ξ j ω ^ 2) μ := hi2.const_mul _
    have h3 : Integrable (fun ω => 2 * (1 - c) * c * β j * ξ j ω) μ := hi1.const_mul _
    have hm : ∫ ω, ξ j ω ∂μ = 0 := hmean j
    simp only [err]
    rw [e, integral_add h1 h2, integral_sub (integrable_const _) h3]
    simp only [integral_const_mul, integral_const, hm, ← hvar]
    simp
  -- the bias part and the noise part
  have hparts : ∀ j, (1 - q j) ^ 2 * β j ^ 2 ≤ (1 - r j) ^ 2 * β j ^ 2 ∧
      q j ^ 2 * Var[ξ j; μ] ≤ 4 * (r j ^ 2 * Var[ξ j; μ]) := by
    intro j
    obtain ⟨hl, hu1, hu2, -⟩ := shrinkage_factors (u := η * h j) (by nlinarith [h0 j])
      (hηh j) t
    have hx : (t : ℝ) * (η * h j) = η * t * h j := by ring
    rw [hx] at hl hu1 hu2
    have hq0 : 0 ≤ q j := by
      have : (1 - η * h j) ^ t ≤ 1 := pow_le_one₀ (by linarith [hηh j]) (by nlinarith [h0 j])
      simp only [q]
      linarith
    have hq1 : 0 ≤ 1 - q j := by
      simp only [q]
      have := pow_nonneg (by linarith [hηh j] : (0 : ℝ) ≤ 1 - η * h j) t
      linarith
    have hr : 1 - q j ≤ 1 - r j := by simp only [q, r]; linarith
    have hqr : q j ≤ 2 * r j := by
      simp only [q, r]
      have : 2 * (η * ↑t * h j / (1 + η * ↑t * h j)) = 2 * (η * ↑t * h j) / (1 + η * ↑t * h j) := by
        ring
      rw [this]
      exact hu1.trans hu2
    refine ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq1 hr 2) (sq_nonneg _), ?_⟩
    have hv := variance_nonneg (ξ j) μ
    have : q j ^ 2 ≤ 4 * r j ^ 2 := by nlinarith
    nlinarith
  refine ⟨herr, hparts, ?_⟩
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [herr, herr]
  obtain ⟨h1, h2⟩ := hparts j
  have := mul_nonneg (sq_nonneg (1 - r j)) (sq_nonneg (β j))
  nlinarith

/-! ### More steps, less penalty -/

-- An eigenvector of `H` with `0 ≤ η H ≤ 1` has an eigenvalue `h` with `0 ≤ h` and `η h ≤ 1`.
omit [FiniteDimensional ℝ E] in
private theorem eigen_bounds {H : E →ₗ[ℝ] E} {η : ℝ}
    (hH01 : ∀ x, 0 ≤ ⟪H x, x⟫ ∧ η * ⟪H x, x⟫ ≤ ‖x‖ ^ 2) {e : E} (hne : e ≠ 0) {h : ℝ}
    (he : H e = h • e) : 0 ≤ h ∧ η * h ≤ 1 := by
  have he2 : 0 < ‖e‖ ^ 2 := by positivity
  have hHe : ⟪H e, e⟫ = h * ‖e‖ ^ 2 := by
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq]
  obtain ⟨hp1, hp2⟩ := hH01 e
  rw [hHe] at hp1 hp2
  have hh0 : 0 ≤ h := by
    by_contra hneg
    push Not at hneg
    nlinarith
  exact ⟨hh0, by nlinarith⟩

-- Two vectors whose coordinates in an orthonormal basis are ordered in absolute value have
-- ordered norms.
omit [FiniteDimensional ℝ E] in
private theorem norm_le_of_inner {n : ℕ} (B : OrthonormalBasis (Fin n) ℝ E) {x y : E}
    (h : ∀ i, |⟪x, B i⟫| ≤ |⟪y, B i⟫|) : ‖x‖ ≤ ‖y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← B.sum_sq_inner_left, ← B.sum_sq_inner_left]
  refine sum_le_sum fun i _ => ?_
  rw [← sq_abs, ← sq_abs ⟪y, B i⟫]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

-- The eigenvector equation for the orthonormal basis of eigenvectors, with real eigenvalues.
private theorem apply_basis {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric)
    (i : Fin (Module.finrank ℝ E)) :
    H (hH.eigenvectorBasis rfl i) = hH.eigenvalues rfl i • hH.eigenvectorBasis rfl i := by
  have := hH.apply_eigenvectorBasis rfl i
  rwa [RCLike.ofReal_real_eq_id, id] at this

/-- **For a symmetric linear map $H$ of a finite-dimensional real inner product space with
$0 \le \eta H \le 1$ and $\eta > 0$, the distance from the start of gradient descent of size $\eta$
on $f_b$ does not decrease with the number of steps, and for $0 < \lambda' \le \lambda$ the
solutions of $Hv + \lambda(v - w_0) = b$ and $Hv' + \lambda'(v' - w_0) = b$ satisfy
$\|v - w_0\| \le \|v' - w_0\|$.** Let $E$ be a finite-dimensional real inner product space, $H$ a
symmetric linear map of $E$ and $b \in E$, and let
$f_b(w) = \frac{1}{2}\langle w, Hw\rangle - \langle b, w\rangle$. For a step $\eta$ and a start
$w_0 \in E$, let $w_t(b, w_0)$ be the point after $t$ steps of gradient descent on $f_b$ with the
constant step $\eta$ from $w_0$: $w_0(b, w_0) = w_0$ and $w_{k+1} = w_k - \eta \nabla f_b(w_k)$.
Suppose $\eta > 0$ and $0 \le \langle Hx, x\rangle$ and $\eta\langle Hx, x\rangle \le \|x\|^2$ for
every $x \in E$, that is, $0 \le \eta H \le 1$. Then:

1. $\|w_t(b, w_0) - w_0\| \le \|w_{t+1}(b, w_0) - w_0\|$ for every $t$;
2. for all real $0 < \lambda' \le \lambda$ and $v, v' \in E$ with $Hv + \lambda(v - w_0) = b$ and
   $Hv' + \lambda'(v' - w_0) = b$, $\|v - w_0\| \le \|v' - w_0\|$.

Source: derived here. -/
theorem more_steps {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric) {η : ℝ} (hη : 0 < η)
    (hH01 : ∀ x, 0 ≤ ⟪H x, x⟫ ∧ η * ⟪H x, x⟫ ≤ ‖x‖ ^ 2) (b w₀ : E) :
    (∀ t, ‖gradientDescentTrajectory (quadratic H b) (fun _ => η) w₀ t - w₀‖ ≤
        ‖gradientDescentTrajectory (quadratic H b) (fun _ => η) w₀ (t + 1) - w₀‖) ∧
      ∀ {lam lam' : ℝ} {v v' : E}, 0 < lam' → lam' ≤ lam → H v + lam • (v - w₀) = b →
        H v' + lam' • (v' - w₀) = b → ‖v - w₀‖ ≤ ‖v' - w₀‖ := by
  set B := hH.eigenvectorBasis rfl
  have hB : ∀ i, 0 ≤ hH.eigenvalues rfl i ∧ η * hH.eigenvalues rfl i ≤ 1 := fun i =>
    eigen_bounds hH01 (B.orthonormal.ne_zero i) (apply_basis hH i)
  refine ⟨fun t => norm_le_of_inner B fun i => ?_, fun {lam lam' v v'} hlam' hle hv hv' =>
    norm_le_of_inner B fun i => ?_⟩
  · have he : H (B i) = hH.eigenvalues rfl i • B i := apply_basis hH i
    obtain ⟨h0, h1⟩ := hB i
    rw [trajectory_translate hH, trajectory_translate hH, inner_trajectory hH _ η he,
      inner_trajectory hH _ η he, abs_mul, abs_mul, sum_range_succ]
    have hq : 0 ≤ 1 - η * hH.eigenvalues rfl i := by linarith
    have hS : 0 ≤ ∑ k ∈ range t, η * (1 - η * hH.eigenvalues rfl i) ^ k :=
      sum_nonneg fun k _ => mul_nonneg hη.le (pow_nonneg hq k)
    have hT : 0 ≤ η * (1 - η * hH.eigenvalues rfl i) ^ t := mul_nonneg hη.le (pow_nonneg hq t)
    rw [abs_of_nonneg hS, abs_of_nonneg (add_nonneg hS hT)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hT) (abs_nonneg _)
  · have he : H (B i) = hH.eigenvalues rfl i • B i := apply_basis hH i
    obtain ⟨h0, -⟩ := hB i
    set μi := hH.eigenvalues rfl i
    have hlam : 0 < lam := lt_of_lt_of_le hlam' hle
    have hp : 0 < μi + lam' := by linarith
    have hp2 : 0 < μi + lam := by linarith
    have hv1 := inner_ridge hH hv he
    have hv2 := inner_ridge hH hv' he
    have e1 : ⟪v - w₀, B i⟫ = ⟪b - H w₀, B i⟫ / (μi + lam) := by
      rw [eq_div_iff hp2.ne', mul_comm, hv1]
    have e2 : ⟪v' - w₀, B i⟫ = ⟪b - H w₀, B i⟫ / (μi + lam') := by
      rw [eq_div_iff hp.ne', mul_comm, hv2]
    rw [e1, e2, abs_div, abs_div, abs_of_pos hp, abs_of_pos hp2]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hp (by linarith)

end MathlibExt.Analysis.Optimization.EarlyStopping
