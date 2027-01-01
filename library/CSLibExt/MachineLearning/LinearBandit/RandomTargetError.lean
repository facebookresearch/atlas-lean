/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.LeastSquares
import MathlibExt.Algebra.AffineRecurrenceConvergence

/-!
# Novelty measured by the error of predicting a fixed random function

An agent can measure how new a situation is by fixing a random function, training a second
function to predict it on the situations met so far, and calling a situation new while the
prediction is still bad. How fast does this error fall, compared with the uncertainty about noisy
rewards that exploration has to resolve?

**Setting.** Situations have features $x \in \mathbb{R}^\iota$ for a finite set $\iota$; the rows
$x_1, \dots, x_m$ of a matrix $X$ are the situations met, and $\Lambda = X^\top X + \lambda I$ is
invertible, for instance $\lambda > 0$. The target function is $x \mapsto x \cdot w^*$, with
targets $y = X w^* + z$ at the rows. Define the fit started at $w_0$ by
$\hat w = w_0 + \Lambda^{-1} X^\top (y - X w_0)$; when $\lambda > 0$ it minimizes
$\sum_k (y_k - x_k \cdot w)^2 + \lambda |w - w_0|^2$. On a measure space $(\Omega, \mu)$, put
$u = w_0 - w^*$. The coordinates of $u$ and $z$ are square-integrable and satisfy
$\int u_i u_j\, d\mu = \tau^2 [i = j]$, $\int z_k z_l\, d\mu = \sigma^2 [k = l]$ and
$\int u_i z_k\, d\mu = 0$, where $[\cdot]$ is $1$ when the condition holds and $0$ otherwise. Thus
all distinct coordinates in the two families are orthogonal in $L^2(\mu)$, with squared norms
$\tau^2$ and $\sigma^2$. These are raw second-moment identities; no centring is assumed. On a
probability space the integrals of squared errors are mean squared errors. They are covariance
statements only when the relevant means vanish.

* `fitFrom`: the fit $\hat w = w_0 + \Lambda^{-1} X^\top (y - X w_0)$ started at $w_0$.
* `fitFrom_spec`: for $\lambda > 0$ the fit minimizes the penalized sum of squares, and when
  $\Lambda$ is invertible $\hat w - w^* = \lambda \Lambda^{-1}(w_0 - w^*) + \Lambda^{-1} X^\top z$.
* `integral_sq_error`: when $\Lambda$ is invertible, with these raw second moments,
  $\int (x \cdot (\hat w - w^*))^2 = \lambda^2 \tau^2 |\Lambda^{-1}x|^2 +
  \sigma^2 (x^\top \Lambda^{-1} x - \lambda |\Lambda^{-1}x|^2)$; without noise this is
  $\lambda^2 \tau^2 |\Lambda^{-1}x|^2$, at most $\lambda \tau^2 x^\top \Lambda^{-1} x$ when
  $\lambda \tau^2 \ge 0$, and with $\sigma^2 = \lambda \tau^2$ it is
  $\sigma^2 x^\top \Lambda^{-1} x$; if the coordinates of $u$ and $z$ are moreover integrable with
  integral $0$, the error has integral $0$.
* `visitMatrix`: the indicator features of the situations visited.
* `integral_sq_error_visits`: with one indicator feature per situation, $n_a$ visits of $a$ and
  $\lambda + n_b \ne 0$ for every $b$, the integral of the squared error at $a$ is
  $(\tau^2 \lambda^2 + \sigma^2 n_a)/(\lambda + n_a)^2$: $\tau^2 (\lambda/(\lambda + n_a))^2$
  without noise and $\sigma^2/(\lambda + n_a)$ when $\sigma^2 = \lambda \tau^2$.
* `error_rates`: gradient steps with a constant learning rate $\alpha$ multiply the signed error by
  $1 - \alpha$; if $|1 - \alpha| < 1$, its magnitude tends to zero faster than every inverse power
  of the step count; and for all real $\beta, \tau, \lambda$ and $\sigma > 0$, eventually
  $\beta \tau \lambda/(\lambda + n) < \sigma/\sqrt n$.
* `integral_sq_disagreement`: when $\Lambda$ is invertible, two fits from starts $a, b$ and noises
  $z, z'$ such that, with a centre $c$, all distinct coordinates of $a - c$, $b - c$, $z$ and $z'$
  are orthogonal in $L^2(\mu)$, with squared norms $\tau_0^2$ for $a - c$ and $b - c$ and $\sigma^2$
  for $z$ and $z'$, disagree at $x$ with integral of squares $2(\lambda^2 \tau_0^2
  |\Lambda^{-1}x|^2 + \sigma^2 (x^\top \Lambda^{-1} x - \lambda |\Lambda^{-1}x|^2))$, which is
  $2 \sigma^2 x^\top \Lambda^{-1} x$ when $\sigma^2 = \lambda \tau_0^2$.

**Reading.** On a probability space, with one indicator feature per situation, $\lambda > 0$,
$\tau \ge 0$ and no target noise, the root mean squared prediction error after $n$ visits is
$\tau \lambda/(\lambda + n)$. The mean of $n \ge 1$ independent (or pairwise uncorrelated) rewards
with a common mean and variance $s^2$, $s > 0$, has standard error $s/\sqrt n$; hence every fixed
nonnegative multiple of the noiseless root mean squared error is eventually smaller. Under the
stated moment hypotheses, with $\lambda > 0$, $\sigma \ge 0$ and $\sigma^2 = \lambda \tau^2$, put
$q = x^\top \Lambda^{-1} x$. The mean squared error at $x$ is $\sigma^2 q$ and its root is
$\sigma \sqrt q$. Here $\sqrt q$ is the inverse-Gram norm of $x$ in an elliptical exploration bonus,
without its confidence multiplier. For indicator features the mean squared error is
$\sigma^2/(\lambda + n)$. For two fits to common targets under the hypotheses on their disagreement,
with $\sigma^2 = \lambda \tau_0^2$, the mean squared disagreement is $2 \sigma^2 q$ and its root is
$\sqrt 2\, \sigma \sqrt q$. With $\lambda = 1$ and nine visits the mean squared errors are
$\tau^2/100$ without noise and $\tau^2/10$ with matched noise. Not claimed: the regret of an agent
that uses this bonus, neural networks, features that change during training, and the best factor
$\beta$.

## References

* Y. Burda, H. Edwards, A. Storkey and O. Klimov, *Exploration by Random Network Distillation*,
  International Conference on Learning Representations (2019) (not read; unverified).
* I. Osband, J. Aslanides and A. Cassirer, *Randomized Prior Functions for Deep Reinforcement
  Learning*, Advances in Neural Information Processing Systems 31 (2018) (not read; unverified).
* R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, second edition,
  §14.2.2 (eqs. (14.2)–(14.3)) (not read; unverified).
* Xie, Zhang and Guo, *Convergence of a distributed least squares*, IEEE Trans. Automat.
  Control, accepted version 2020, DOI 10.1109/TAC.2020.3047989 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.LinearBandit.RandomTargetError

open Matrix MeasureTheory Finset Cslib.MachineLearning.LeastSquares

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- **The fit started at a given point.** For a real matrix $X$ with $m$ rows and columns indexed
by a finite set $\iota$, responses $y \in \mathbb{R}^m$, a real number $\lambda$ and a start
$w_0 \in \mathbb{R}^\iota$, the value is $w_0 + \Lambda^{-1} X^\top (y - X w_0)$ with
$\Lambda = X^\top X + \lambda I$, the inverse being taken to be $0$ when $\Lambda$ is not
invertible. For $\lambda > 0$ it is the minimizer of $\sum_k (y_k - x_k \cdot w)^2 +
\lambda |w - w_0|^2$ over $w$, where $x_k$ is row $k$ of $X$.

Source: introduced here. -/
noncomputable def fitFrom (X : Matrix (Fin m) ι ℝ) (y : Fin m → ℝ) (lam : ℝ) (w₀ : ι → ℝ) :
    ι → ℝ :=
  w₀ + ridgeEstimate X (y - X *ᵥ w₀) lam

omit [DecidableEq ι] in
-- The residual sum of squares after a shift of the start.
private theorem rss_add_shift (X : Matrix (Fin m) ι ℝ) (y : Fin m → ℝ) (w₀ θ : ι → ℝ) :
    rss X y (w₀ + θ) = rss X (y - X *ᵥ w₀) θ := by
  simp only [rss, mulVec_add, sub_add_eq_sub_sub]

-- The inverse regularized Gram matrix times the unregularized Gram matrix.
private theorem inv_mul_gram (X : Matrix (Fin m) ι ℝ) {lam : ℝ}
    (hΛ : IsUnit (Xᵀ * X + lam • 1)) :
    (Xᵀ * X + lam • 1)⁻¹ * (Xᵀ * X) = 1 - lam • (Xᵀ * X + lam • 1)⁻¹ := by
  have h := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hΛ)
  have hX : Xᵀ * X = (Xᵀ * X + lam • 1) - lam • 1 := by abel
  calc (Xᵀ * X + lam • 1)⁻¹ * (Xᵀ * X)
      = (Xᵀ * X + lam • 1)⁻¹ * ((Xᵀ * X + lam • 1) - lam • 1) := by rw [← hX]
    _ = 1 - lam • (Xᵀ * X + lam • 1)⁻¹ := by
      rw [Matrix.mul_sub, h, Matrix.mul_smul, Matrix.mul_one]

/-- **For $\lambda > 0$ the fit started at $w_0$ minimizes $\sum_k (y_k - x_k \cdot w)^2 +
\lambda |w - w_0|^2$, and when $\Lambda = X^\top X + \lambda I$ is invertible its error on targets
$y = Xw + z$ is $\lambda \Lambda^{-1}(w_0 - w) + \Lambda^{-1} X^\top z$.** Let $\iota$ be a finite
set of coordinates, let $X$ be a real matrix with $m$ rows $x_1, \dots, x_m \in \mathbb{R}^\iota$,
let $\lambda$ be a real number, let $w_0 \in \mathbb{R}^\iota$, and for $y \in \mathbb{R}^m$ let
$\hat w(y) = w_0 + \Lambda^{-1} X^\top (y - X w_0)$ with $\Lambda = X^\top X + \lambda I$. Then

1. if $\lambda > 0$, then for every $y \in \mathbb{R}^m$ and every $w \in \mathbb{R}^\iota$,
   $\sum_k (y_k - x_k \cdot \hat w(y))^2 + \lambda |\hat w(y) - w_0|^2 \le
   \sum_k (y_k - x_k \cdot w)^2 + \lambda |w - w_0|^2$;
2. if $\Lambda$ is invertible, then for every $w \in \mathbb{R}^\iota$ and $z \in \mathbb{R}^m$,
   $\hat w(X w + z) - w = \lambda \Lambda^{-1}(w_0 - w) + \Lambda^{-1} X^\top z$.

Source: derived here, except that item 2 for $\lambda > 0$ and $z = 0$ is, multiplied by
$\Lambda$, a case, for the initial matrix $\lambda^{-1} I$, of the noise-free case of the error
recursion (9) of Xie, Zhang and Guo, *Convergence of a distributed least squares*, IEEE Trans.
Automat. Control, accepted version 2020, DOI 10.1109/TAC.2020.3047989, with a single sensor (not
read; unverified). -/
theorem fitFrom_spec (X : Matrix (Fin m) ι ℝ) (lam : ℝ) (w₀ : ι → ℝ) :
    ((0 < lam) → ∀ (y : Fin m → ℝ) (w : ι → ℝ),
      rss X y (fitFrom X y lam w₀) + lam * ((fitFrom X y lam w₀ - w₀) ⬝ᵥ (fitFrom X y lam w₀ - w₀))
        ≤ rss X y w + lam * ((w - w₀) ⬝ᵥ (w - w₀))) ∧
    (IsUnit (Xᵀ * X + lam • 1) → ∀ (w : ι → ℝ) (z : Fin m → ℝ),
      fitFrom X (X *ᵥ w + z) lam w₀ - w =
        lam • ((Xᵀ * X + lam • 1)⁻¹ *ᵥ (w₀ - w)) + (Xᵀ * X + lam • 1)⁻¹ *ᵥ (Xᵀ *ᵥ z)) := by
  refine ⟨fun hlam y w => ?_, fun hΛ w z => ?_⟩
  · have h := ridge_le_ridgeEstimate X (y - X *ᵥ w₀) hlam (w - w₀)
    simp only [ridge] at h
    have h1 : fitFrom X y lam w₀ - w₀ = ridgeEstimate X (y - X *ᵥ w₀) lam := by
      simp [fitFrom]
    rw [h1, fitFrom, rss_add_shift]
    have h2 : rss X y w = rss X (y - X *ᵥ w₀) (w - w₀) := by
      rw [← rss_add_shift, add_sub_cancel]
    rw [h2]
    exact h
  · set Λ := Xᵀ * X + lam • (1 : Matrix ι ι ℝ)
    have hsplit : Xᵀ *ᵥ (X *ᵥ w + z - X *ᵥ w₀) = (Xᵀ * X) *ᵥ (w - w₀) + Xᵀ *ᵥ z := by
      simp only [← mulVec_mulVec, mulVec_add, mulVec_sub]
      abel
    simp only [fitFrom, ridgeEstimate]
    rw [hsplit, mulVec_add, mulVec_mulVec, inv_mul_gram X hΛ, sub_mulVec, one_mulVec,
      smul_mulVec, mulVec_sub, mulVec_sub]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [DecidableEq ι] in
-- A product of two sums, written as a double sum.
private theorem dot_mul_dot {κ : Type*} [Fintype κ] (p : ι → ℝ) (q : κ → ℝ) (u : ι → ℝ)
    (v : κ → ℝ) : (p ⬝ᵥ u) * (q ⬝ᵥ v) = ∑ i, ∑ k, p i * q k * (u i * v k) := by
  simp only [dotProduct, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

omit [DecidableEq ι] in
-- The integral of a double sum of products of families with prescribed mixed raw second moments.
private theorem integral_double_sum {κ : Type*} [Fintype κ] (p : ι → ℝ)
    (q : κ → ℝ) {u : Ω → ι → ℝ} {v : Ω → κ → ℝ} (hu : ∀ i, MemLp (fun ω => u ω i) 2 μ)
    (hv : ∀ k, MemLp (fun ω => v ω k) 2 μ) {f : ι → κ → ℝ}
    (huv : ∀ i k, ∫ ω, u ω i * v ω k ∂μ = f i k) :
    ∫ ω, ∑ i, ∑ k, p i * q k * (u ω i * v ω k) ∂μ = ∑ i, ∑ k, p i * q k * f i k := by
  have hint : ∀ i k, Integrable (fun ω => u ω i * v ω k) μ := fun i k =>
    (hu i).integrable_mul (hv k)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hint i k).const_mul _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => (hint i k).const_mul _]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, huv]

-- A double sum against the identity pattern.
private theorem sum_sum_ite {κ : Type*} [Fintype κ] [DecidableEq κ] (q : κ → ℝ) (t : ℝ) :
    ∑ k, ∑ l, q k * q l * (if k = l then t else 0) = t * (q ⬝ᵥ q) := by
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte, dotProduct, mul_sum]
  exact sum_congr rfl fun k _ => by ring

-- The integral of the square of a combination of two families with prescribed mixed raw second
-- moments.
private theorem integral_sq_combination {κ : Type*} [Fintype κ] [DecidableEq κ] (p : ι → ℝ)
    (q : κ → ℝ) {u : Ω → ι → ℝ} {v : Ω → κ → ℝ} {s t : ℝ}
    (hu : ∀ i, MemLp (fun ω => u ω i) 2 μ) (hv : ∀ k, MemLp (fun ω => v ω k) 2 μ)
    (huu : ∀ i j, ∫ ω, u ω i * u ω j ∂μ = if i = j then s else 0)
    (hvv : ∀ k l, ∫ ω, v ω k * v ω l ∂μ = if k = l then t else 0)
    (huv : ∀ i k, ∫ ω, u ω i * v ω k ∂μ = 0) :
    ∫ ω, (p ⬝ᵥ u ω + q ⬝ᵥ v ω) ^ 2 ∂μ = s * (p ⬝ᵥ p) + t * (q ⬝ᵥ q) := by
  have hexp : ∀ ω, (p ⬝ᵥ u ω + q ⬝ᵥ v ω) ^ 2 =
      (∑ i, ∑ j, p i * p j * (u ω i * u ω j)) +
        ((∑ i, ∑ k, (2 * p) i * q k * (u ω i * v ω k)) +
          ∑ k, ∑ l, q k * q l * (v ω k * v ω l)) := by
    intro ω
    rw [← dot_mul_dot, ← dot_mul_dot, ← dot_mul_dot]
    simp only [dotProduct, Pi.mul_apply, Pi.ofNat_apply]
    rw [show ∑ i, 2 * p i * u ω i = 2 * ∑ i, p i * u ω i by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring]
    ring
  have hintu : Integrable (fun ω => ∑ i, ∑ j, p i * p j * (u ω i * u ω j)) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hu i).integrable_mul (hu j)).const_mul _
  have hintuv : Integrable (fun ω => ∑ i, ∑ k, (2 * p) i * q k * (u ω i * v ω k)) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      ((hu i).integrable_mul (hv k)).const_mul _
  have hintv : Integrable (fun ω => ∑ k, ∑ l, q k * q l * (v ω k * v ω l)) μ :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      ((hv k).integrable_mul (hv l)).const_mul _
  have h2 : Integrable (fun ω => (∑ i, ∑ k, (2 * p) i * q k * (u ω i * v ω k)) +
      ∑ k, ∑ l, q k * q l * (v ω k * v ω l)) μ := hintuv.add hintv
  simp_rw [hexp]
  rw [integral_add hintu h2]
  rw [integral_add hintuv hintv, integral_double_sum p p hu hu huu,
    integral_double_sum (2 * p) q hu hv huv, integral_double_sum q q hv hv hvv,
    sum_sum_ite, sum_sum_ite]
  simp

-- The penalized matrix is symmetric, and so is its inverse.
private theorem transpose_inv_gram (X : Matrix (Fin m) ι ℝ) (lam : ℝ) :
    ((Xᵀ * X + lam • 1)⁻¹)ᵀ = (Xᵀ * X + lam • 1)⁻¹ := by
  rw [transpose_nonsing_inv, transpose_add, transpose_mul, transpose_transpose, transpose_smul,
    transpose_one]

-- Moving the inverse of the penalized matrix across a dot product.
private theorem dot_inv_gram (X : Matrix (Fin m) ι ℝ) (lam : ℝ) (x y : ι → ℝ) :
    x ⬝ᵥ ((Xᵀ * X + lam • 1)⁻¹ *ᵥ y) = ((Xᵀ * X + lam • 1)⁻¹ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec]
  congr 1
  conv_lhs => rw [← transpose_inv_gram X lam]
  exact vecMul_transpose _ _

-- The error at `x` as a combination of the start error and the noise.
private theorem error_eq (X : Matrix (Fin m) ι ℝ) {lam : ℝ} (hΛ : IsUnit (Xᵀ * X + lam • 1))
    (w₀ w : ι → ℝ) (z : Fin m → ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (fitFrom X (X *ᵥ w + z) lam w₀ - w) =
      (lam • ((Xᵀ * X + lam • 1)⁻¹ *ᵥ x)) ⬝ᵥ (w₀ - w) +
        (X *ᵥ ((Xᵀ * X + lam • 1)⁻¹ *ᵥ x)) ⬝ᵥ z := by
  rw [(fitFrom_spec X lam w₀).2 hΛ w z, dotProduct_add, dotProduct_smul, dot_inv_gram,
    dot_inv_gram, ← mulVec_dotProduct_eq, smul_dotProduct]

-- The squared length of the design times `Λ⁻¹ x`.
private theorem design_sq (X : Matrix (Fin m) ι ℝ) {lam : ℝ} (hΛ : IsUnit (Xᵀ * X + lam • 1))
    (x : ι → ℝ) :
    (X *ᵥ ((Xᵀ * X + lam • 1)⁻¹ *ᵥ x)) ⬝ᵥ (X *ᵥ ((Xᵀ * X + lam • 1)⁻¹ *ᵥ x)) =
      x ⬝ᵥ (Xᵀ * X + lam • 1)⁻¹ *ᵥ x -
        lam * ((Xᵀ * X + lam • 1)⁻¹ *ᵥ x ⬝ᵥ (Xᵀ * X + lam • 1)⁻¹ *ᵥ x) := by
  set v := (Xᵀ * X + lam • 1)⁻¹ *ᵥ x
  have hv : (Xᵀ * X + lam • 1) *ᵥ v = x := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hΛ), one_mulVec]
  have h1 : (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = v ⬝ᵥ ((Xᵀ * X) *ᵥ v) := by
    rw [← mulVec_mulVec]
    exact mulVec_dotProduct_eq X v (X *ᵥ v)
  have h2 : (Xᵀ * X) *ᵥ v = x - lam • v := by
    rw [← hv, add_mulVec, smul_mulVec, one_mulVec]
    abel
  rw [h1, h2, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm v x]

/-- **When $\Lambda = X^\top X + \lambda I$ is invertible and the coordinates of the start error
and the target noise, taken together, are pairwise orthogonal in $L^2(\mu)$, with squared norms
$\tau^2$ and $\sigma^2$, the error at $x$ of the fit to a random linear target has
$\int (x \cdot (\hat w - w^*))^2$ equal to
$\lambda^2 \tau^2 |\Lambda^{-1}x|^2 + \sigma^2 (x^\top \Lambda^{-1} x - \lambda |\Lambda^{-1}x|^2)$;
this is $\lambda^2\tau^2 |\Lambda^{-1}x|^2$ without noise and $\sigma^2 x^\top \Lambda^{-1} x$ when
$\sigma^2 = \lambda \tau^2$.** Let $\iota$ be a finite set of coordinates, let $X$ be a real matrix
with $m$ rows $x_1, \dots, x_m \in \mathbb{R}^\iota$, and let $\lambda$ be a real number such that
$\Lambda = X^\top X + \lambda I$ is invertible, for instance $\lambda > 0$. Let $\mu$ be a measure
on a set $\Omega$, let $w_0, w^* : \Omega \to \mathbb{R}^\iota$ and $z : \Omega \to \mathbb{R}^m$,
and put $u = w_0 - w^*$. The coordinates of $u$ and $z$ are square-integrable and satisfy
$\int u_i u_j\, d\mu = \tau^2 [i = j]$, $\int z_k z_l\, d\mu = \sigma^2 [k = l]$ and
$\int u_i z_k\, d\mu = 0$, where $[\cdot]$ is $1$ when the condition holds and $0$ otherwise. Thus
all distinct coordinates in the two families are orthogonal in $L^2(\mu)$, with squared norms
$\tau^2$ and $\sigma^2$; these are raw second-moment identities and no centring is assumed. On a
probability space the integrals of squared errors below are mean squared errors. The fit
$\hat w = w_0 + \Lambda^{-1} X^\top (y - X w_0)$ starts at $w_0$ and is trained on the targets
$y = X w^* + z$, the values of the target function $x \mapsto x \cdot w^*$ at the rows with the
noise $z$. Let $x \in \mathbb{R}^\iota$ and $v = \Lambda^{-1} x$. Then

1. $\int (x \cdot (\hat w - w^*))^2\, d\mu = \lambda^2 \tau^2 |v|^2 +
   \sigma^2 (x \cdot v - \lambda |v|^2)$;
2. if $\sigma^2 = 0$, this integral is $\lambda^2 \tau^2 |v|^2$;
3. if $\sigma^2 = 0$ and $\lambda \tau^2 \ge 0$, it is at most $\lambda \tau^2\, x \cdot v$;
4. if $\sigma^2 = \lambda \tau^2$, it is $\sigma^2\, x \cdot v$;
5. if the coordinates of $u$ and of $z$ are moreover integrable with integral $0$, then
   $\int x \cdot (\hat w - w^*)\, d\mu = 0$.

Source: derived here. -/
theorem integral_sq_error (X : Matrix (Fin m) ι ℝ) {lam : ℝ} (hΛ : IsUnit (Xᵀ * X + lam • 1))
    {w₀ wstar : Ω → ι → ℝ} {z : Ω → Fin m → ℝ} {τ2 σ2 : ℝ}
    (hu : ∀ i, MemLp (fun ω => w₀ ω i - wstar ω i) 2 μ)
    (huu : ∀ i j, ∫ ω, (w₀ ω i - wstar ω i) * (w₀ ω j - wstar ω j) ∂μ = if i = j then τ2 else 0)
    (hz : ∀ k, MemLp (fun ω => z ω k) 2 μ)
    (hzz : ∀ k l, ∫ ω, z ω k * z ω l ∂μ = if k = l then σ2 else 0)
    (huz : ∀ i k, ∫ ω, (w₀ ω i - wstar ω i) * z ω k ∂μ = 0) (x : ι → ℝ) :
    ∫ ω, (x ⬝ᵥ (fitFrom X (X *ᵥ wstar ω + z ω) lam (w₀ ω) - wstar ω)) ^ 2 ∂μ =
      lam ^ 2 * τ2 * ((Xᵀ * X + lam • 1)⁻¹ *ᵥ x ⬝ᵥ (Xᵀ * X + lam • 1)⁻¹ *ᵥ x) +
        σ2 * (x ⬝ᵥ (Xᵀ * X + lam • 1)⁻¹ *ᵥ x -
          lam * ((Xᵀ * X + lam • 1)⁻¹ *ᵥ x ⬝ᵥ (Xᵀ * X + lam • 1)⁻¹ *ᵥ x)) ∧
    (σ2 = 0 →
      ∫ ω, (x ⬝ᵥ (fitFrom X (X *ᵥ wstar ω + z ω) lam (w₀ ω) - wstar ω)) ^ 2 ∂μ =
        lam ^ 2 * τ2 * ((Xᵀ * X + lam • 1)⁻¹ *ᵥ x ⬝ᵥ (Xᵀ * X + lam • 1)⁻¹ *ᵥ x)) ∧
    (σ2 = 0 → 0 ≤ lam * τ2 →
      ∫ ω, (x ⬝ᵥ (fitFrom X (X *ᵥ wstar ω + z ω) lam (w₀ ω) - wstar ω)) ^ 2 ∂μ ≤
        lam * τ2 * (x ⬝ᵥ (Xᵀ * X + lam • 1)⁻¹ *ᵥ x)) ∧
    (σ2 = lam * τ2 →
      ∫ ω, (x ⬝ᵥ (fitFrom X (X *ᵥ wstar ω + z ω) lam (w₀ ω) - wstar ω)) ^ 2 ∂μ =
        σ2 * (x ⬝ᵥ (Xᵀ * X + lam • 1)⁻¹ *ᵥ x)) ∧
    ((∀ i, Integrable (fun ω => w₀ ω i - wstar ω i) μ) → (∀ k, Integrable (fun ω => z ω k) μ) →
      (∀ i, ∫ ω, (w₀ ω i - wstar ω i) ∂μ = 0) → (∀ k, ∫ ω, z ω k ∂μ = 0) →
      ∫ ω, x ⬝ᵥ (fitFrom X (X *ᵥ wstar ω + z ω) lam (w₀ ω) - wstar ω) ∂μ = 0) := by
  set v := (Xᵀ * X + lam • 1)⁻¹ *ᵥ x with hvdef
  have hpt : ∀ ω, x ⬝ᵥ (fitFrom X (X *ᵥ wstar ω + z ω) lam (w₀ ω) - wstar ω) =
      (lam • v) ⬝ᵥ (w₀ ω - wstar ω) + (X *ᵥ v) ⬝ᵥ z ω := fun ω =>
    error_eq X hΛ (w₀ ω) (wstar ω) (z ω) x
  have hmain : ∫ ω, (x ⬝ᵥ (fitFrom X (X *ᵥ wstar ω + z ω) lam (w₀ ω) - wstar ω)) ^ 2 ∂μ =
      lam ^ 2 * τ2 * (v ⬝ᵥ v) + σ2 * (x ⬝ᵥ v - lam * (v ⬝ᵥ v)) := by
    simp_rw [hpt]
    rw [integral_sq_combination (lam • v) (X *ᵥ v) (u := fun ω => w₀ ω - wstar ω) hu hz
      (fun i j => by simpa using huu i j) hzz (fun i k => by simpa using huz i k),
      design_sq X hΛ x, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hXv := design_sq X hΛ x
  have hnn : 0 ≤ x ⬝ᵥ v - lam * (v ⬝ᵥ v) := by
    rw [← hXv]
    exact sum_nonneg fun i _ => mul_self_nonneg _
  refine ⟨hmain, fun h0 => by rw [hmain, h0]; ring, fun h0 hlt => ?_, fun h => ?_,
    fun hiu hiz hmu hmz => ?_⟩
  · rw [hmain, h0]
    nlinarith [mul_nonneg hlt hnn]
  · rw [hmain, h]
    ring
  · simp_rw [hpt]
    simp only [dotProduct, Pi.sub_apply]
    rw [integral_add (integrable_finsetSum _ fun i _ => (hiu i).const_mul _)
      (integrable_finsetSum _ fun k _ => (hiz k).const_mul _),
      integral_finsetSum _ fun i _ => (hiu i).const_mul _,
      integral_finsetSum _ fun k _ => (hiz k).const_mul _]
    simp [integral_const_mul, hmu, hmz]

/-- **Indicator features of the situations visited.** For a finite set $\iota$ of situations and
a sequence $s_1, \dots, s_m$ of visited situations, the matrix with $m$ rows whose row $k$ is the
indicator of $s_k$: entry $(k, i)$ is $1$ when $s_k = i$ and $0$ otherwise.

Source: introduced here. -/
def visitMatrix (s : Fin m → ι) : Matrix (Fin m) ι ℝ :=
  Matrix.of fun k i => if s k = i then 1 else 0

omit [Fintype ι] in
-- The visit counts as the Gram matrix of the indicator features.
private theorem gram_visitMatrix (s : Fin m → ι) :
    (visitMatrix s)ᵀ * visitMatrix s = diagonal fun b => (#{k | s k = b} : ℝ) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [transpose_apply, visitMatrix, of_apply, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    have h : ∀ k, (if s k = i then (1 : ℝ) else 0) * (if s k = i then 1 else 0) =
        if s k = i then 1 else 0 := fun k => by split_ifs <;> simp
    simp only [h, ↓reduceIte]
    rw [sum_boole]
  · simp only [hij, ↓reduceIte]
    refine sum_eq_zero fun k _ => ?_
    split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) hij | simp

/-- **With one indicator feature per situation, $n_a$ visits of $a$ and $\lambda + n_b \ne 0$ for
every situation $b$, the error at $a$ of the fit to a random target, when the coordinates of the
start error and the target noise, taken together, are pairwise orthogonal in $L^2(\mu)$ with squared
norms $\tau^2$ and $\sigma^2$, has
$\int (\hat w_a - w^*_a)^2 = (\tau^2 \lambda^2 + \sigma^2 n_a)/(\lambda + n_a)^2$; this is
$\tau^2 (\lambda/(\lambda + n_a))^2$ without noise and $\sigma^2/(\lambda + n_a)$ when
$\sigma^2 = \lambda \tau^2$.** Let $\iota$ be a finite set of situations, let $s_1, \dots, s_m$ be
the situations visited, let $X$ be the matrix whose row $k$ is the indicator of $s_k$, let $n_b$ be
the number of $k$ with $s_k = b$, and let $\lambda$ be a real number with $\lambda + n_b \ne 0$ for
every $b$, for instance $\lambda > 0$, so that $\Lambda = X^\top X + \lambda I$ is invertible. Let
$\mu$ be a measure on a set $\Omega$, let $w_0, w^* : \Omega \to \mathbb{R}^\iota$ and
$z : \Omega \to \mathbb{R}^m$, and put $u = w_0 - w^*$. The coordinates of $u$ and $z$ are
square-integrable and satisfy $\int u_i u_j\, d\mu = \tau^2 [i = j]$,
$\int z_k z_l\, d\mu = \sigma^2 [k = l]$ and $\int u_i z_k\, d\mu = 0$, where $[\cdot]$ is $1$ when
the condition holds and $0$ otherwise. Thus all distinct coordinates in the two families are
orthogonal in $L^2(\mu)$, with squared norms $\tau^2$ and $\sigma^2$; these are raw second-moment
identities and no centring is assumed. On a probability space the integrals of squared errors below
are mean squared errors. The fit $\hat w = w_0 + \Lambda^{-1} X^\top (y - X w_0)$ starts at $w_0$
and is trained on the targets $y = X w^* + z$, the values of the target function
$x \mapsto x \cdot w^*$ at the rows with the noise $z$. For every situation $a$,

1. $\int (\hat w_a - w^*_a)^2\, d\mu = (\tau^2 \lambda^2 + \sigma^2 n_a)/(\lambda + n_a)^2$;
2. if $\sigma^2 = 0$, this integral is $\tau^2 (\lambda/(\lambda + n_a))^2$;
3. if $\sigma^2 = \lambda \tau^2$, it is $\sigma^2/(\lambda + n_a)$.

Source: derived here. -/
theorem integral_sq_error_visits (s : Fin m → ι) {lam : ℝ}
    (hΛ : ∀ a, lam + #{k | s k = a} ≠ 0)
    {w₀ wstar : Ω → ι → ℝ} {z : Ω → Fin m → ℝ} {τ2 σ2 : ℝ}
    (hu : ∀ i, MemLp (fun ω => w₀ ω i - wstar ω i) 2 μ)
    (huu : ∀ i j, ∫ ω, (w₀ ω i - wstar ω i) * (w₀ ω j - wstar ω j) ∂μ = if i = j then τ2 else 0)
    (hz : ∀ k, MemLp (fun ω => z ω k) 2 μ)
    (hzz : ∀ k l, ∫ ω, z ω k * z ω l ∂μ = if k = l then σ2 else 0)
    (huz : ∀ i k, ∫ ω, (w₀ ω i - wstar ω i) * z ω k ∂μ = 0) (a : ι) :
    ∫ ω, (fitFrom (visitMatrix s) (visitMatrix s *ᵥ wstar ω + z ω) lam (w₀ ω) a - wstar ω a) ^ 2
        ∂μ = (τ2 * lam ^ 2 + σ2 * #{k | s k = a}) / (lam + #{k | s k = a}) ^ 2 ∧
    (σ2 = 0 →
      ∫ ω, (fitFrom (visitMatrix s) (visitMatrix s *ᵥ wstar ω + z ω) lam (w₀ ω) a - wstar ω a) ^ 2
        ∂μ = τ2 * (lam / (lam + #{k | s k = a})) ^ 2) ∧
    (σ2 = lam * τ2 →
      ∫ ω, (fitFrom (visitMatrix s) (visitMatrix s *ᵥ wstar ω + z ω) lam (w₀ ω) a - wstar ω a) ^ 2
        ∂μ = σ2 / (lam + #{k | s k = a})) := by
  set X := visitMatrix s
  set d : ι → ℝ := fun b => lam + #{k | s k = b}
  have hgram : Xᵀ * X + lam • 1 = diagonal d := by
    rw [gram_visitMatrix]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, diagonal_apply, d,
      smul_eq_mul]
    split_ifs <;> ring
  have hunit : IsUnit (Xᵀ * X + lam • 1) := by
    rw [hgram, isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
    exact prod_ne_zero_iff.2 fun b _ => hΛ b
  have hinv : (Xᵀ * X + lam • 1)⁻¹ *ᵥ Pi.single a 1 = Pi.single a (1 / d a) := by
    have h1 : (Xᵀ * X + lam • 1) *ᵥ Pi.single a (1 / d a) = Pi.single a 1 := by
      rw [hgram]
      ext b
      rw [mulVec_diagonal]
      simp only [Pi.single_apply]
      split_ifs with h
      · subst h
        exact mul_one_div_cancel (hΛ b)
      · simp
    rw [← h1, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hunit), one_mulVec]
  have herr : ∀ ω, fitFrom X (X *ᵥ wstar ω + z ω) lam (w₀ ω) a - wstar ω a =
      Pi.single a 1 ⬝ᵥ (fitFrom X (X *ᵥ wstar ω + z ω) lam (w₀ ω) - wstar ω) := fun ω => by
    rw [single_dotProduct, one_mul, Pi.sub_apply]
  obtain ⟨hmain, -, -, -, -⟩ := integral_sq_error X hunit hu huu hz hzz huz (Pi.single a 1)
  simp_rw [herr]
  rw [hmain, hinv]
  simp only [dotProduct_single, Pi.single_eq_same, d]
  have hd := hΛ a
  refine ⟨?_, fun h0 => ?_, fun h => ?_⟩
  · field_simp
    ring
  · rw [h0]
    field_simp
    ring
  · rw [h]
    field_simp
    ring

/-- **Gradient steps with a constant learning rate $\alpha$ toward a target multiply the signed
error by $1 - \alpha$, so that for $|1 - \alpha| < 1$ its magnitude tends to zero faster than every
inverse power of the step count; and for all real $\beta, \tau, \lambda$ and every $\sigma > 0$,
eventually $\beta \tau \lambda/(\lambda + n) < \sigma/\sqrt n$.** Let $\alpha$ and $y$ be real
numbers and let $v_0, v_1, \dots$ satisfy $v_{k+1} = v_k + \alpha (y - v_k)$. Then

1. $v_n - y = (1 - \alpha)^n (v_0 - y)$ for every $n$;
2. if $|1 - \alpha| < 1$, then $n^k (1 - \alpha)^n \to 0$ as $n \to \infty$ for every $k$;
3. for all real numbers $\beta$, $\tau$, $\lambda$ and every $\sigma > 0$ there is $N$ such that
   $\beta \tau \lambda/(\lambda + n) < \sigma/\sqrt n$ for every $n \ge N$.

On a probability space, with one indicator feature per situation, $\lambda > 0$, $\tau \ge 0$,
$\beta \ge 0$ and no target noise, the left-hand side of item 3 is $\beta$ times the root mean
squared error $\tau \lambda/(\lambda + n)$ of the fit to a random target after $n \ge 1$ visits,
and $\sigma/\sqrt n$ is the standard error of the mean of $n$ pairwise uncorrelated rewards with a
common mean and variance $\sigma^2$.

Source: derived here, except that item 1 is the closed form of the one-component specialization
of the Rescorla–Wagner update in R. S. Sutton and A. G. Barto, *Reinforcement Learning: An
Introduction*, second edition, §14.2.2 (eqs. (14.2)–(14.3)) (not read; unverified). -/
theorem error_rates (α y : ℝ) (v : ℕ → ℝ) (hv : ∀ k, v (k + 1) = v k + α * (y - v k)) :
    (∀ n, v n - y = (1 - α) ^ n * (v 0 - y)) ∧
    (|1 - α| < 1 → ∀ k : ℕ,
      Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ k * (1 - α) ^ n) Filter.atTop (nhds 0)) ∧
    ∀ (β τ lam : ℝ) {σ : ℝ}, 0 < σ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      β * τ * lam / (lam + n) < σ / Real.sqrt n := by
  refine ⟨fun n => ?_, fun h k => tendsto_pow_const_mul_const_pow_of_abs_lt_one k h,
    fun β τ lam σ hσ => ?_⟩
  · rw [MathlibExt.AffineRecurrence.errorCorrection_eq α y hv n]
    ring
  · set c := β * τ * lam
    refine ⟨⌈(2 * |c| / σ) ^ 2⌉₊ + ⌈2 * |lam|⌉₊ + 1, fun n hn => ?_⟩
    have h1 : (⌈(2 * |c| / σ) ^ 2⌉₊ : ℝ) + ⌈2 * |lam|⌉₊ + 1 ≤ n := by exact_mod_cast hn
    have h2 := Nat.le_ceil ((2 * |c| / σ) ^ 2)
    have h3 := Nat.le_ceil (2 * |lam|)
    have hc0 : (0 : ℝ) ≤ ⌈(2 * |c| / σ) ^ 2⌉₊ := Nat.cast_nonneg _
    have hl0 : (0 : ℝ) ≤ ⌈2 * |lam|⌉₊ := Nat.cast_nonneg _
    have hn1 : (1 : ℝ) ≤ n := by linarith
    have hnpos : (0 : ℝ) < n := by linarith
    have hlam : (n : ℝ) / 2 < lam + n := by
      have := neg_abs_le lam
      linarith
    have hsq : 2 * |c| / σ < Real.sqrt n := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * |c| / σ)]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
    have hnn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
    have hstep1 : c / (lam + n) ≤ 2 * |c| / n := by
      rw [div_le_div_iff₀ (by linarith) hnpos]
      have := le_abs_self c
      have := abs_nonneg c
      nlinarith
    have hstep2 : 2 * |c| / n < σ / Real.sqrt n := by
      rw [div_lt_div_iff₀ hnpos hsqrt]
      have : 2 * |c| < σ * Real.sqrt n := by
        rw [div_lt_iff₀ hσ] at hsq
        linarith
      nlinarith
    exact hstep1.trans_lt hstep2

-- The difference of two fits from different starts and noises.
private theorem fitFrom_sub (X : Matrix (Fin m) ι ℝ) {lam : ℝ} (hΛ : IsUnit (Xᵀ * X + lam • 1))
    (y : Fin m → ℝ) (a b : ι → ℝ) (z z' : Fin m → ℝ) :
    fitFrom X (y + z) lam a - fitFrom X (y + z') lam b =
      lam • ((Xᵀ * X + lam • 1)⁻¹ *ᵥ (a - b)) + (Xᵀ * X + lam • 1)⁻¹ *ᵥ (Xᵀ *ᵥ (z - z')) := by
  have hsplit : Xᵀ *ᵥ (y + z - X *ᵥ a) - Xᵀ *ᵥ (y + z' - X *ᵥ b) =
      Xᵀ *ᵥ (z - z') - (Xᵀ * X) *ᵥ (a - b) := by
    simp only [← mulVec_mulVec, mulVec_add, mulVec_sub]
    abel
  have h : fitFrom X (y + z) lam a - fitFrom X (y + z') lam b =
      (a - b) + (Xᵀ * X + lam • 1)⁻¹ *ᵥ (Xᵀ *ᵥ (z - z') - (Xᵀ * X) *ᵥ (a - b)) := by
    rw [← hsplit, mulVec_sub]
    simp only [fitFrom, ridgeEstimate]
    abel
  rw [h, mulVec_sub, mulVec_mulVec (a - b) (Xᵀ * X + lam • 1)⁻¹ (Xᵀ * X), inv_mul_gram X hΛ,
    sub_mulVec, one_mulVec, smul_mulVec]
  abel

-- The integral of a product of two differences.
private theorem integral_diff_mul_diff {f₁ f₂ g₁ g₂ : Ω → ℝ} (hf₁ : MemLp f₁ 2 μ)
    (hf₂ : MemLp f₂ 2 μ) (hg₁ : MemLp g₁ 2 μ) (hg₂ : MemLp g₂ 2 μ) :
    ∫ ω, (f₁ ω - f₂ ω) * (g₁ ω - g₂ ω) ∂μ =
      ∫ ω, f₁ ω * g₁ ω ∂μ - ∫ ω, f₁ ω * g₂ ω ∂μ - ∫ ω, f₂ ω * g₁ ω ∂μ + ∫ ω, f₂ ω * g₂ ω ∂μ := by
  have e : ∀ ω, (f₁ ω - f₂ ω) * (g₁ ω - g₂ ω) =
      f₁ ω * g₁ ω - f₁ ω * g₂ ω - f₂ ω * g₁ ω + f₂ ω * g₂ ω := fun ω => by ring
  simp_rw [e]
  have i11 : Integrable (fun ω => f₁ ω * g₁ ω) μ := hf₁.integrable_mul hg₁
  have i12 : Integrable (fun ω => f₁ ω * g₂ ω) μ := hf₁.integrable_mul hg₂
  have i21 : Integrable (fun ω => f₂ ω * g₁ ω) μ := hf₂.integrable_mul hg₁
  have i22 : Integrable (fun ω => f₂ ω * g₂ ω) μ := hf₂.integrable_mul hg₂
  have j1 : Integrable (fun ω => f₁ ω * g₁ ω - f₁ ω * g₂ ω) μ := i11.sub i12
  have j2 : Integrable (fun ω => f₁ ω * g₁ ω - f₁ ω * g₂ ω - f₂ ω * g₁ ω) μ := j1.sub i21
  rw [integral_add j2 i22, integral_sub j1 i21, integral_sub i11 i12]

/-- **When $\Lambda = X^\top X + \lambda I$ is invertible, two fits started at $a$ and $b$ and
trained on common targets with noises $z$ and $z'$, such that for a centre $c$ all distinct
coordinates of $a - c$, $b - c$, $z$ and $z'$ are orthogonal in $L^2(\mu)$, with squared norms
$\tau_0^2$ for $a - c$ and $b - c$ and $\sigma^2$ for $z$ and $z'$, disagree at $x$ with
$\int (x \cdot (\hat w - \hat w'))^2$ twice the sum of $\lambda^2 \tau_0^2 |\Lambda^{-1}x|^2$ and
$\sigma^2 (x^\top \Lambda^{-1} x - \lambda |\Lambda^{-1}x|^2)$, which is
$2\sigma^2 x^\top \Lambda^{-1} x$ when $\sigma^2 = \lambda \tau_0^2$.** Let $\iota$ be a finite set
of coordinates, let $X$ be a real matrix with $m$ rows $x_1, \dots, x_m \in \mathbb{R}^\iota$, and
let $\lambda$ be a real number such that $\Lambda = X^\top X + \lambda I$ is invertible, for
instance $\lambda > 0$. Let $\mu$ be a measure on a set $\Omega$, let $c \in \mathbb{R}^\iota$, let
$a, b : \Omega \to \mathbb{R}^\iota$ and $z, z' : \Omega \to \mathbb{R}^m$, and put
$\alpha = a - c$ and $\beta = b - c$. The coordinates of $\alpha$, $\beta$, $z$ and $z'$ are
square-integrable and all distinct members of these families are orthogonal in $L^2(\mu)$,
with squared norm $\tau_0^2$ for $\alpha$ and $\beta$ and $\sigma^2$ for $z$ and $z'$:
$\int \alpha_i \alpha_j\, d\mu = \int \beta_i \beta_j\, d\mu = \tau_0^2 [i = j]$,
$\int \alpha_i \beta_j\, d\mu = 0$,
$\int z_k z_l\, d\mu = \int z'_k z'_l\, d\mu = \sigma^2 [k = l]$, $\int z_k z'_l\, d\mu = 0$,
$\int \alpha_i z_k\, d\mu = \int \alpha_i z'_k\, d\mu = 0$ and
$\int \beta_i z_k\, d\mu = \int \beta_i z'_k\, d\mu = 0$, where $[\cdot]$ is $1$ when the condition
holds and $0$ otherwise. On a probability space these hold, for example, for mutually independent
starts and noise vectors, each start with mean $c$ and covariance $\tau_0^2 I$ and each noise vector
with mean zero and covariance $\sigma^2 I$; the integrals of squares are then mean squares. For
targets $y \in \mathbb{R}^m$ let $\hat w = a + \Lambda^{-1} X^\top (y + z - X a)$ and
$\hat w' = b + \Lambda^{-1} X^\top (y + z' - X b)$, let $x \in \mathbb{R}^\iota$ and
$v = \Lambda^{-1} x$. Then

1. $\int (x \cdot (\hat w - \hat w'))^2\, d\mu = 2(\lambda^2 \tau_0^2 |v|^2 +
   \sigma^2 (x \cdot v - \lambda |v|^2))$;
2. if $\sigma^2 = \lambda \tau_0^2$, this integral is $2 \sigma^2\, x \cdot v$.

Source: derived here. -/
theorem integral_sq_disagreement (X : Matrix (Fin m) ι ℝ) {lam : ℝ}
    (hΛ : IsUnit (Xᵀ * X + lam • 1)) (y : Fin m → ℝ) (c : ι → ℝ)
    {a b : Ω → ι → ℝ} {z z' : Ω → Fin m → ℝ} {τ2 σ2 : ℝ}
    (ha : ∀ i, MemLp (fun ω => a ω i - c i) 2 μ) (hb : ∀ i, MemLp (fun ω => b ω i - c i) 2 μ)
    (haa : ∀ i j, ∫ ω, (a ω i - c i) * (a ω j - c j) ∂μ = if i = j then τ2 else 0)
    (hbb : ∀ i j, ∫ ω, (b ω i - c i) * (b ω j - c j) ∂μ = if i = j then τ2 else 0)
    (hab : ∀ i j, ∫ ω, (a ω i - c i) * (b ω j - c j) ∂μ = 0)
    (hz : ∀ k, MemLp (fun ω => z ω k) 2 μ) (hz' : ∀ k, MemLp (fun ω => z' ω k) 2 μ)
    (hzz : ∀ k l, ∫ ω, z ω k * z ω l ∂μ = if k = l then σ2 else 0)
    (hzz' : ∀ k l, ∫ ω, z' ω k * z' ω l ∂μ = if k = l then σ2 else 0)
    (hzz'' : ∀ k l, ∫ ω, z ω k * z' ω l ∂μ = 0)
    (haz : ∀ i k, ∫ ω, (a ω i - c i) * z ω k ∂μ = 0)
    (haz' : ∀ i k, ∫ ω, (a ω i - c i) * z' ω k ∂μ = 0)
    (hbz : ∀ i k, ∫ ω, (b ω i - c i) * z ω k ∂μ = 0)
    (hbz' : ∀ i k, ∫ ω, (b ω i - c i) * z' ω k ∂μ = 0) (x : ι → ℝ) :
    ∫ ω, (x ⬝ᵥ (fitFrom X (y + z ω) lam (a ω) - fitFrom X (y + z' ω) lam (b ω))) ^ 2 ∂μ =
      2 * (lam ^ 2 * τ2 * ((Xᵀ * X + lam • 1)⁻¹ *ᵥ x ⬝ᵥ (Xᵀ * X + lam • 1)⁻¹ *ᵥ x) +
        σ2 * (x ⬝ᵥ (Xᵀ * X + lam • 1)⁻¹ *ᵥ x -
          lam * ((Xᵀ * X + lam • 1)⁻¹ *ᵥ x ⬝ᵥ (Xᵀ * X + lam • 1)⁻¹ *ᵥ x))) ∧
    (σ2 = lam * τ2 →
      ∫ ω, (x ⬝ᵥ (fitFrom X (y + z ω) lam (a ω) - fitFrom X (y + z' ω) lam (b ω))) ^ 2 ∂μ =
        2 * σ2 * (x ⬝ᵥ (Xᵀ * X + lam • 1)⁻¹ *ᵥ x)) := by
  set v := (Xᵀ * X + lam • 1)⁻¹ *ᵥ x with hvdef
  set D : Ω → ι → ℝ := fun ω i => (a ω i - c i) - (b ω i - c i)
  set Z : Ω → Fin m → ℝ := fun ω k => z ω k - z' ω k
  have hpt : ∀ ω, x ⬝ᵥ (fitFrom X (y + z ω) lam (a ω) - fitFrom X (y + z' ω) lam (b ω)) =
      (lam • v) ⬝ᵥ D ω + (X *ᵥ v) ⬝ᵥ Z ω := fun ω => by
    have hDω : D ω = a ω - b ω := by
      ext i
      simp [D]
    have hZω : Z ω = z ω - z' ω := rfl
    rw [fitFrom_sub X hΛ, dotProduct_add, dotProduct_smul, dot_inv_gram, dot_inv_gram,
      ← mulVec_dotProduct_eq, smul_dotProduct, hDω, hZω]
  have hD : ∀ i, MemLp (fun ω => D ω i) 2 μ := fun i => (ha i).sub (hb i)
  have hZ : ∀ k, MemLp (fun ω => Z ω k) 2 μ := fun k => (hz k).sub (hz' k)
  have hDD : ∀ i j, ∫ ω, D ω i * D ω j ∂μ = if i = j then 2 * τ2 else 0 := fun i j => by
    rw [integral_diff_mul_diff (ha i) (hb i) (ha j) (hb j), haa, hbb, hab,
      show ∫ ω, (b ω i - c i) * (a ω j - c j) ∂μ = 0 by simp_rw [mul_comm]; exact hab j i]
    split_ifs <;> ring
  have hZZ : ∀ k l, ∫ ω, Z ω k * Z ω l ∂μ = if k = l then 2 * σ2 else 0 := fun k l => by
    rw [integral_diff_mul_diff (hz k) (hz' k) (hz l) (hz' l), hzz, hzz', hzz'',
      show ∫ ω, z' ω k * z ω l ∂μ = 0 by simp_rw [mul_comm]; exact hzz'' l k]
    split_ifs <;> ring
  have hDZ : ∀ i k, ∫ ω, D ω i * Z ω k ∂μ = 0 := fun i k => by
    rw [integral_diff_mul_diff (ha i) (hb i) (hz k) (hz' k), haz, haz', hbz, hbz']
    ring
  have hmain : ∫ ω, (x ⬝ᵥ (fitFrom X (y + z ω) lam (a ω) - fitFrom X (y + z' ω) lam (b ω))) ^ 2
      ∂μ = 2 * (lam ^ 2 * τ2 * (v ⬝ᵥ v) + σ2 * (x ⬝ᵥ v - lam * (v ⬝ᵥ v))) := by
    simp_rw [hpt]
    rw [integral_sq_combination (lam • v) (X *ᵥ v) hD hZ hDD hZZ hDZ, design_sq X hΛ x,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨hmain, fun h => ?_⟩
  rw [hmain, h]
  ring

end Cslib.MachineLearning.LinearBandit.RandomTargetError
