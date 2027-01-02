/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.GaussianProcessMarginalLikelihood
public import MathlibExt.Combinatorics.InfiniteWord.Factor
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Order.Chebyshev

/-!
# Optimism with a kernel: regret from the determinant of the kernel matrix

The actions lie in an arbitrary set $X$ with a kernel $k : X \times X \to \mathbb{R}$; nothing is
assumed on the dimension of features. The actions $x_0, x_1, \dots$ are played in turn. After the
points $x_0, \dots, x_{t-1}$, with kernel matrix $K_t = (k(x_i, x_j))_{i, j < t}$, vector
$k_t(y) = (k(x_j, y))_{j < t}$ and regularization $\lambda > 0$, the width of an action $y$ is
$$\sigma_t^2(y) = k(y, y) - k_t(y)^\top (K_t + \lambda I)^{-1} k_t(y),$$
the formula of the posterior variance of Gaussian-process regression with noise variance $\lambda$
(and $\sigma_0^2(y) = k(y, y)$).

* `width_nonneg_le`: if $\lambda > 0$ and $K_{t+1}$ is positive semidefinite, then
  $0 \le \sigma_t^2(x_t) \le k(x_t, x_t)$.
* `sum_log_width`: if $\lambda > 0$ and $K_T$ is positive semidefinite, then
  $\sum_{t < T} \log(1 + \sigma_t^2(x_t) / \lambda) = \log \det(I + K_T / \lambda)$.
* `kernel_ucb_regret`: let $T \ge 1$, $\lambda > 0$, $\kappa > 0$, $K_T$ positive semidefinite,
  $k(x_t, x_t) \le \kappa$ for $t < T$, radii with $b_t \le b_{T-1}$ for $t < T$ and
  $b_{T-1} \ge 0$, estimates $\mu_t : X \to \mathbb{R}$, and a comparator $x^\star$ with, for every
  $t < T$, $f(x^\star) \le \mu_t(x^\star) + b_t \sigma_t(x^\star)$ (optimism at the comparator),
  $\mu_t(x^\star) + b_t \sigma_t(x^\star) \le \mu_t(x_t) + b_t \sigma_t(x_t)$ (the optimistic
  choice), and $\mu_t(x_t) - b_t \sigma_t(x_t) \le f(x_t)$ (confidence at the action played). Then
  $\sum_{t < T} (f(x^\star) - f(x_t)) \le 2 b_{T-1} \sqrt{T C \log \det(I + K_T / \lambda)}$ with
  $C = \kappa / \log(1 + \kappa / \lambda)$.

The confidence is a hypothesis, not a probabilistic statement; it is assumed only at the comparator
(from above) and at the actions played (from below).

## Implementation notes

The points are the values of a sequence $x : \mathbb{N} \to X$ on $\{0, \dots, t - 1\}$. Splitting
$\{0, \dots, t\}$ into $\{0, \dots, t - 1\}$ and $\{t\}$ writes $K_{t+1}$ in blocks, with the new
column $k_t(x_t)$ and the corner $k(x_t, x_t)$; the Schur complement of $K_t + \lambda I$ in
$K_{t+1} + \lambda I$ is $\lambda + \sigma_t^2(x_t)$, so
$\det(K_{t+1} + \lambda I) = \det(K_t + \lambda I)(\lambda + \sigma_t^2(x_t))$, and the
determinant identity follows by induction. The width is nonnegative because it is the Schur
complement of $K_t + \lambda I$ in the positive semidefinite matrix
$K_{t+1} + \mathrm{diag}(\lambda I, 0)$. In the regret, each round loses at most
$2 b_t \sigma_t(x_t)$; the Cauchy–Schwarz inequality and
$\sigma^2 \le C \log(1 + \sigma^2 / \lambda)$ for $0 \le \sigma^2 \le \kappa$ (concavity of the
logarithm) conclude.

## References

* N. Srinivas, A. Krause, S. M. Kakade and M. Seeger, *Gaussian Process Optimization in the Bandit
  Setting: No Regret and Experimental Design*, ICML 2010 (not read; unverified).
* M. Valko, N. Korda, R. Munos, I. Flaounas and N. Cristianini, *Finite-Time Analysis of
  Kernelised Contextual Bandits*, UAI 2013 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.KernelUCB

open Finset Matrix Cslib.MachineLearning.GaussianProcessRegression

attribute [local simp] InfiniteWord.initial

variable {X : Type*}

/-- **The first points of a sequence.** For a set $X$, points $x_0, x_1, \dots$ of $X$ and a natural
number $t$, the first $t$ points are the family $(x_j)_{j < t}$, indexed by $\{0, \dots, t - 1\}$;
it is empty for $t = 0$.

Source: notation for `InfiniteWord.initial`. -/
abbrev points (x : ℕ → X) (t : ℕ) : Fin t → X := InfiniteWord.initial x t

/-- **Width of an action after the first points.** Let $X$ be a set, $k : X \times X \to
\mathbb{R}$, $\lambda$ a real, and $x_0, x_1, \dots$ points of $X$. With $K_t = (k(x_i, x_j))_{i, j
< t}$ and $k_t(y) = (k(x_j, y))_{j < t}$, the width of $y \in X$ after the first $t$ points is
$\sigma_t^2(y) = k(y, y) - k_t(y)^\top (K_t + \lambda I)^{-1} k_t(y)$, where the inverse of a
singular matrix is read as $0$; for $t = 0$ it is $k(y, y)$.

Source: the posterior variance of Gaussian-process regression with noise variance $\lambda$, used as
the width of optimistic choices with a kernel by N. Srinivas, A. Krause, S. M. Kakade and M. Seeger,
*Gaussian Process Optimization in the Bandit Setting: No Regret and Experimental Design*, ICML 2010
(not read; unverified) and by M. Valko, N. Korda, R. Munos, I. Flaounas and N. Cristianini,
*Finite-Time Analysis of Kernelised Contextual Bandits*, UAI 2013 (not read; unverified). -/
noncomputable def width (k : X → X → ℝ) (lam : ℝ) (x : ℕ → X) (t : ℕ) (y : X) : ℝ :=
  k y y - (fun j : Fin t => k (x j) y) ⬝ᵥ
    ((kernelMatrix k (points x t) (points x t) + lam • 1)⁻¹ *ᵥ fun j : Fin t => k (x j) y)

/-! ### The Schur step -/

section Schur

variable {k : X → X → ℝ} {x : ℕ → X} {t : ℕ}

-- The column `(k(x_j, x_t))_j` of the new point.
private def col (k : X → X → ℝ) (x : ℕ → X) (t : ℕ) : Matrix (Fin t) (Fin 1) ℝ :=
  fun j _ => k (x j) (x t)

-- The points `x 0, …, x t`, reindexed by `Fin t ⊕ Fin 1`, are the old points and the new one.
private lemma points_succ_comp (x : ℕ → X) (t : ℕ) :
    points x (t + 1) ∘ finSumFinEquiv = Sum.elim (points x t) fun _ : Fin 1 => x t := by
  funext z
  rcases z with j | j
  · simp [points]
  · simp [points, Fin.natAdd, Fin.fin_one_eq_zero j]

-- A positive semidefinite kernel matrix is symmetric on the points.
private lemma symm_of_posSemidef (hK : (kernelMatrix k (points x (t + 1))
    (points x (t + 1))).PosSemidef) {a b : ℕ} (ha : a ≤ t) (hb : b ≤ t) :
    k (x a) (x b) = k (x b) (x a) := by
  have h := congrFun (congrFun hK.1 ⟨b, by omega⟩) ⟨a, by omega⟩
  simpa [kernelMatrix, points] using h

-- The kernel matrix of `x 0, …, x t` plus a diagonal `(λ I, μ)` in block form.
private lemma submatrix_eq_fromBlocks (hK : (kernelMatrix k (points x (t + 1))
    (points x (t + 1))).PosSemidef) (lam : ℝ) (D : ℝ) :
    (kernelMatrix k (points x (t + 1)) (points x (t + 1))).submatrix finSumFinEquiv
        finSumFinEquiv + fromBlocks (lam • 1) 0 0 (D • 1) =
      fromBlocks (kernelMatrix k (points x t) (points x t) + lam • 1) (col k x t)
        (col k x t)ᴴ (of fun _ _ => k (x t) (x t) + D) := by
  ext z w
  rcases z with i | i <;> rcases w with j | j
  · simp [kernelMatrix, points, fromBlocks_apply₁₁]
  · simp [kernelMatrix, points, col, Fin.natAdd, fromBlocks_apply₁₂]
  · have h := symm_of_posSemidef hK le_rfl j.isLt.le
    simpa [kernelMatrix, points, col, Fin.natAdd, fromBlocks_apply₂₁, Fin.fin_one_eq_zero i]
      using h
  · simp [kernelMatrix, points, Fin.natAdd, Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j,
      fromBlocks_apply₂₂]

-- The Schur complement of the block form is `D + σ_t²(x_t)`.
private lemma schur_entry (lam D : ℝ) :
    (of fun _ _ => k (x t) (x t) + D : Matrix (Fin 1) (Fin 1) ℝ) - (col k x t)ᴴ *
      (kernelMatrix k (points x t) (points x t) + lam • 1)⁻¹ * col k x t =
      of fun _ _ => D + width k lam x t (x t) := by
  ext i j
  simp only [Matrix.sub_apply, of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, col,
    star_trivial, width, dotProduct, mulVec, sum_mul, mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]
  ring

end Schur

-- The kernel matrix of the first `t` points is a principal submatrix of that of the first
-- `t + 1`.
private lemma kernelMatrix_castSucc (k : X → X → ℝ) (x : ℕ → X) (t : ℕ) :
    (kernelMatrix k (points x (t + 1)) (points x (t + 1))).submatrix Fin.castSucc Fin.castSucc =
      kernelMatrix k (points x t) (points x t) := by
  ext i j
  simp [kernelMatrix, points]

-- The regularized kernel matrix is positive definite.
private lemma posDef_gram {k : X → X → ℝ} {lam : ℝ} (hlam : 0 < lam) {x : ℕ → X} {t : ℕ}
    (hK : (kernelMatrix k (points x (t + 1)) (points x (t + 1))).PosSemidef) :
    (kernelMatrix k (points x t) (points x t) + lam • 1).PosDef := by
  have hKt := hK.submatrix Fin.castSucc
  rw [kernelMatrix_castSucc] at hKt
  exact posDef_kernelMatrix_add k _ hKt hlam

-- The block form of the kernel matrix of `x 0, …, x t` plus `diag (λ I, D)`, and its Schur
-- complement.
private lemma block_schur {k : X → X → ℝ} {x : ℕ → X} {t : ℕ}
    (hK : (kernelMatrix k (points x (t + 1)) (points x (t + 1))).PosSemidef) (lam D : ℝ) :
    let A := kernelMatrix k (points x t) (points x t) + lam • 1
    (kernelMatrix k (points x (t + 1)) (points x (t + 1))).submatrix finSumFinEquiv
        finSumFinEquiv + fromBlocks (lam • 1) 0 0 (D • 1) =
      fromBlocks A (col k x t) (col k x t)ᴴ (of fun _ _ => k (x t) (x t) + D) ∧
    (of fun _ _ => k (x t) (x t) + D : Matrix (Fin 1) (Fin 1) ℝ) - (col k x t)ᴴ * A⁻¹ *
      col k x t = of fun _ _ => D + width k lam x t (x t) :=
  ⟨submatrix_eq_fromBlocks hK lam D, schur_entry lam D⟩

-- **Schur step.** `det (K_{t+1} + λ I) = det (K_t + λ I) · (λ + σ_t²(x_t))`.
private lemma det_succ {k : X → X → ℝ} {lam : ℝ} (hlam : 0 < lam) {x : ℕ → X} {t : ℕ}
    (hK : (kernelMatrix k (points x (t + 1)) (points x (t + 1))).PosSemidef) :
    (kernelMatrix k (points x (t + 1)) (points x (t + 1)) + lam • 1).det =
      (kernelMatrix k (points x t) (points x t) + lam • 1).det *
        (lam + width k lam x t (x t)) := by
  have hA := posDef_gram hlam hK
  let := invertibleOfIsUnitDet _ hA.det_pos.ne'.isUnit
  obtain ⟨h1, h2⟩ := block_schur hK lam lam
  have hsub : (kernelMatrix k (points x (t + 1)) (points x (t + 1)) + lam • 1).submatrix
      finSumFinEquiv finSumFinEquiv = (kernelMatrix k (points x (t + 1))
        (points x (t + 1))).submatrix finSumFinEquiv finSumFinEquiv +
          fromBlocks (lam • 1) 0 0 (lam • 1) := by
    rw [show (kernelMatrix k (points x (t + 1)) (points x (t + 1)) + lam • 1).submatrix
        finSumFinEquiv finSumFinEquiv = (kernelMatrix k (points x (t + 1))
          (points x (t + 1))).submatrix finSumFinEquiv finSumFinEquiv +
            (lam • (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ)).submatrix finSumFinEquiv
              finSumFinEquiv from rfl]
    congr 1
    ext z w
    rcases z with i | i <;> rcases w with j | j <;>
      simp [Matrix.one_apply, Fin.ext_iff, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂] <;> omega
  rw [← det_submatrix_equiv_self finSumFinEquiv, hsub, h1, det_fromBlocks₁₁,
    invOf_eq_nonsing_inv, h2, det_fin_one, of_apply]

/-! ### The width -/

/-- **For $\lambda > 0$ and a positive semidefinite kernel matrix $K_{t+1}$, the width of kernel UCB
at the next point $x_t$ lies between $0$ and $k(x_t, x_t)$.** Let $k : X \times X \to \mathbb{R}$ be
a function on a set $X$, let $\lambda > 0$, and let $x_0, x_1, \dots$ be points of $X$. For $t \ge
0$ let $K_t = (k(x_i, x_j))_{i, j < t}$, $k_t(y) = (k(x_j, y))_{j < t}$ and $\sigma_t^2(y) = k(y,
y) - k_t(y)^\top (K_t + \lambda I)^{-1} k_t(y)$. If $K_{t+1}$ is positive semidefinite, then $0 \le
\sigma_t^2(x_t) \le k(x_t, x_t)$.

Source: derived here; it is the fact, standard for Gaussian-process regression, that a posterior
variance lies between $0$ and the prior variance. -/
theorem width_nonneg_le {k : X → X → ℝ} {lam : ℝ} (hlam : 0 < lam) {x : ℕ → X} {t : ℕ}
    (hK : (kernelMatrix k (points x (t + 1)) (points x (t + 1))).PosSemidef) :
    0 ≤ width k lam x t (x t) ∧ width k lam x t (x t) ≤ k (x t) (x t) := by
  have hA := posDef_gram hlam hK
  let := invertibleOfIsUnitDet _ hA.det_pos.ne'.isUnit
  refine ⟨?_, ?_⟩
  · -- The Schur complement of a positive semidefinite block matrix is nonnegative.
    obtain ⟨h1, h2⟩ := block_schur hK lam 0
    have hpsd : ((kernelMatrix k (points x (t + 1)) (points x (t + 1))).submatrix finSumFinEquiv
        finSumFinEquiv + fromBlocks (lam • 1) 0 0 ((0 : ℝ) • 1)).PosSemidef := by
      refine (hK.submatrix _).add ?_
      rw [zero_smul, smul_one_eq_diagonal, ← diagonal_zero, fromBlocks_diagonal]
      refine PosSemidef.diagonal fun z => ?_
      rcases z with _ | _ <;> simp [hlam.le]
    rw [h1, PosDef.fromBlocks₁₁ _ _ hA, h2] at hpsd
    have := hpsd.diag_nonneg (i := 0)
    simpa using this
  · -- The inverse of a positive definite matrix gives a nonnegative quadratic form.
    have h := hA.inv.posSemidef.dotProduct_mulVec_nonneg fun j : Fin t => k (x j) (x t)
    simp only [star_trivial] at h
    unfold width
    linarith

/-! ### The determinant -/

-- The kernel matrix of the first `t ≤ T` points is a principal submatrix of that of the first `T`.
private lemma posSemidef_of_le {k : X → X → ℝ} {x : ℕ → X} {t T : ℕ} (htT : t ≤ T)
    (hK : (kernelMatrix k (points x T) (points x T)).PosSemidef) :
    (kernelMatrix k (points x t) (points x t)).PosSemidef := by
  have h := hK.submatrix (Fin.castLE htT)
  have e : (kernelMatrix k (points x T) (points x T)).submatrix (Fin.castLE htT)
      (Fin.castLE htT) = kernelMatrix k (points x t) (points x t) := by
    ext i j
    simp [kernelMatrix, points]
  rwa [e] at h

-- `det (K_T + λ I) = λ^T ∏_{t < T} (1 + σ_t²(x_t) / λ)`.
private lemma det_eq_prod {k : X → X → ℝ} {lam : ℝ} (hlam : 0 < lam) {x : ℕ → X} {T : ℕ}
    (hK : (kernelMatrix k (points x T) (points x T)).PosSemidef) :
    (kernelMatrix k (points x T) (points x T) + lam • 1).det =
      lam ^ T * ∏ t ∈ range T, (1 + width k lam x t (x t) / lam) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [det_succ hlam hK, ih (posSemidef_of_le (Nat.le_succ T) hK), prod_range_succ, pow_succ]
    field_simp

/-- **For $\lambda > 0$ and a positive semidefinite kernel matrix $K_T$, the numbers $\log(1 +
\sigma_t^2(x_t)/\lambda)$, $t < T$, add up to $\log \det(I + K_T/\lambda)$.** Let $k : X \times X
\to \mathbb{R}$ be a function on a set $X$, let $\lambda > 0$, and let $x_0, x_1, \dots$ be points
of $X$. For $t \ge 0$ let $K_t = (k(x_i, x_j))_{i, j < t}$, $k_t(y) = (k(x_j, y))_{j < t}$ and
$\sigma_t^2(y) = k(y, y) - k_t(y)^\top (K_t + \lambda I)^{-1} k_t(y)$. If $K_T$ is positive
semidefinite, then $$\sum_{t < T} \log\Bigl(1 + \frac{\sigma_t^2(x_t)}{\lambda}\Bigr) = \log
\det\Bigl(I + \frac{1}{\lambda} K_T\Bigr).$$

Source: the identity is known from N. Srinivas, A. Krause, S. M. Kakade and M. Seeger, *Gaussian
Process Optimization in the Bandit Setting: No Regret and Experimental Design*, ICML 2010, where
both sides, halved, are the information gain of the observations of a Gaussian process with noise
variance $\lambda$ (not read; unverified). Derived here: the statement for every function $k$ whose
matrix $K_T$ is positive semidefinite, with its proof. -/
theorem sum_log_width {k : X → X → ℝ} {lam : ℝ} (hlam : 0 < lam) {x : ℕ → X} {T : ℕ}
    (hK : (kernelMatrix k (points x T) (points x T)).PosSemidef) :
    ∑ t ∈ range T, Real.log (1 + width k lam x t (x t) / lam) =
      Real.log (1 + lam⁻¹ • kernelMatrix k (points x T) (points x T)).det := by
  have hpos : ∀ t ∈ range T, 0 < 1 + width k lam x t (x t) / lam := fun t ht => by
    have := (width_nonneg_le hlam (posSemidef_of_le (mem_range.1 ht) hK)).1
    positivity
  have hdet : (1 + lam⁻¹ • kernelMatrix k (points x T) (points x T)).det =
      ∏ t ∈ range T, (1 + width k lam x t (x t) / lam) := by
    have e : (1 : Matrix (Fin T) (Fin T) ℝ) + lam⁻¹ • kernelMatrix k (points x T) (points x T) =
        lam⁻¹ • (kernelMatrix k (points x T) (points x T) + lam • 1) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, add_comm]
    rw [e, det_smul, det_eq_prod hlam hK, Fintype.card_fin, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hlam.ne', one_pow, one_mul]
  rw [hdet, Real.log_prod fun t ht => (hpos t ht).ne']

/-! ### The regret -/

-- Concavity of the logarithm: `u log (1 + κ/λ) ≤ κ log (1 + u/λ)` for `0 ≤ u ≤ κ`.
private lemma mul_log_le {u κ lam : ℝ} (hlam : 0 < lam) (hu : 0 ≤ u) (huκ : u ≤ κ) (hκ : 0 < κ) :
    u * Real.log (1 + κ / lam) ≤ κ * Real.log (1 + u / lam) := by
  have hs0 : 0 ≤ u / κ := div_nonneg hu hκ.le
  have hs1 : u / κ ≤ 1 := (div_le_one hκ).2 huκ
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 one_pos)
    (Set.mem_Ioi.2 (by positivity : (0 : ℝ) < 1 + κ / lam)) (sub_nonneg.2 hs1) hs0
    (by ring : 1 - u / κ + u / κ = 1)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hc
  have e : (1 - u / κ) * 1 + u / κ * (1 + κ / lam) = 1 + u / lam := by
    field_simp
    ring
  rw [e] at hc
  have := mul_le_mul_of_nonneg_left hc hκ.le
  rw [← mul_assoc, mul_div_cancel₀ _ hκ.ne'] at this
  exact this

/-- **For $\lambda > 0$, $\kappa > 0$, a positive semidefinite kernel matrix $K_T$, $k(x_t, x_t) \le
\kappa$ and radii $b_t \le b_{T-1}$ with $b_{T-1} \ge 0$, an optimistic choice with a kernel whose
confidence bounds of radius $b_t$ hold at the comparator and at the actions played has regret at
most $2 b_{T-1} \sqrt{T \kappa \log\det(I + K_T/\lambda) / \log(1 + \kappa/\lambda)}$ over $T \ge 1$
rounds.** Let $k : X \times X \to \mathbb{R}$ be a function on a set $X$, let $\lambda > 0$, and let
$x_0, x_1, \dots$ be points of $X$. For $t \ge 0$ let $K_t = (k(x_i, x_j))_{i, j < t}$, $k_t(y) =
(k(x_j, y))_{j < t}$ and $\sigma_t^2(y) = k(y, y) - k_t(y)^\top (K_t + \lambda I)^{-1} k_t(y)$. Let
$T \ge 1$ and $\kappa > 0$ with $K_T$ positive semidefinite and $k(x_t, x_t) \le \kappa$ for $t <
T$. Let $f : X \to \mathbb{R}$, let $\mu_t : X \to \mathbb{R}$ and $b_t \in \mathbb{R}$ with $b_t
\le b_{T-1}$ for $t < T$ and $b_{T-1} \ge 0$, and let $x^\star \in X$ satisfy, for every $t < T$,

1. $f(x^\star) \le \mu_t(x^\star) + b_t \sigma_t(x^\star)$,
2. $\mu_t(x^\star) + b_t \sigma_t(x^\star) \le \mu_t(x_t) + b_t \sigma_t(x_t)$,
3. $\mu_t(x_t) - b_t \sigma_t(x_t) \le f(x_t)$,

where $\sigma_t(y) = \sqrt{\sigma_t^2(y)}$ (read as $0$ when $\sigma_t^2(y) < 0$). Then
$$\sum_{t < T} \bigl(f(x^\star) - f(x_t)\bigr) \le
  2 b_{T-1} \sqrt{T \, \frac{\kappa}{\log(1 + \kappa / \lambda)} \,
    \log \det\Bigl(I + \frac{1}{\lambda} K_T\Bigr)}.$$

Source: given the confidence bounds, the argument is that of the regret bounds of N. Srinivas, A.
Krause, S. M. Kakade and M. Seeger, *Gaussian Process Optimization in the Bandit Setting: No Regret
and Experimental Design*, ICML 2010 (not read; unverified) and of M. Valko, N. Korda, R. Munos, I.
Flaounas and N. Cristianini, *Finite-Time Analysis of Kernelised Contextual Bandits*, UAI 2013 (not
read; unverified). Derived here: the confidence bounds assumed only at the comparator, from above,
and at the actions played, from below, and a general bound $\kappa$ on the diagonal. -/
theorem kernel_ucb_regret {k : X → X → ℝ} {lam κ : ℝ} (hlam : 0 < lam) {x : ℕ → X} {T : ℕ}
    (hK : (kernelMatrix k (points x T) (points x T)).PosSemidef)
    (hkx : ∀ t < T, k (x t) (x t) ≤ κ) {f : X → ℝ} {μ : ℕ → X → ℝ} {b : ℕ → ℝ}
    (hb : ∀ t < T, b t ≤ b (T - 1)) (hb0 : 0 ≤ b (T - 1)) {xs : X}
    (hopt : ∀ t < T, f xs ≤ μ t xs + b t * √(width k lam x t xs))
    (hchoice : ∀ t < T, μ t xs + b t * √(width k lam x t xs) ≤
      μ t (x t) + b t * √(width k lam x t (x t)))
    (hlow : ∀ t < T, μ t (x t) - b t * √(width k lam x t (x t)) ≤ f (x t)) :
    ∑ t ∈ range T, (f xs - f (x t)) ≤
      2 * b (T - 1) * √(T * (κ / Real.log (1 + κ / lam)) *
        Real.log (1 + lam⁻¹ • kernelMatrix k (points x T) (points x T)).det) := by
  set w : ℕ → ℝ := fun t => width k lam x t (x t) with hw
  have hw01 : ∀ t ∈ range T, 0 ≤ w t ∧ w t ≤ κ := fun t ht => by
    have h := width_nonneg_le hlam (posSemidef_of_le (mem_range.1 ht) hK)
    exact ⟨h.1, h.2.trans (hkx t (mem_range.1 ht))⟩
  -- One round loses at most `2 b_{T-1} σ_t(x_t)`.
  have hround : ∑ t ∈ range T, (f xs - f (x t)) ≤ 2 * b (T - 1) * ∑ t ∈ range T, √(w t) := by
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    have htT := mem_range.1 ht
    have h1 := hopt t htT
    have h2 := hchoice t htT
    have h3 := hlow t htT
    have h4 : b t * √(w t) ≤ b (T - 1) * √(w t) :=
      mul_le_mul_of_nonneg_right (hb t htT) (Real.sqrt_nonneg _)
    simp only [hw] at h4 ⊢
    linarith
  -- Cauchy–Schwarz.
  have hcs : ∑ t ∈ range T, √(w t) ≤ √(T * ∑ t ∈ range T, w t) := by
    refine Real.le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq).trans (le_of_eq ?_))
    rw [card_range]
    congr 1
    exact sum_congr rfl fun t ht => Real.sq_sqrt (hw01 t ht).1
  refine hround.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  rcases le_or_gt κ 0 with hκ | hκ
  · -- A nonpositive bound on the diagonal forces zero widths.
    have h0 : ∑ t ∈ range T, √(w t) = 0 := sum_eq_zero fun t ht => by
      rw [le_antisymm ((hw01 t ht).2.trans hκ) (hw01 t ht).1, Real.sqrt_zero]
    rw [h0]
    exact Real.sqrt_nonneg _
  · -- Each width is at most `C log (1 + σ²/λ)`.
    have hL : 0 < Real.log (1 + κ / lam) := Real.log_pos (by
      have : 0 < κ / lam := div_pos hκ hlam
      linarith)
    have hsum : ∑ t ∈ range T, w t ≤ κ / Real.log (1 + κ / lam) *
        Real.log (1 + lam⁻¹ • kernelMatrix k (points x T) (points x T)).det := by
      rw [← sum_log_width hlam hK, mul_sum]
      refine sum_le_sum fun t ht => ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hL]
      exact mul_log_le hlam (hw01 t ht).1 (hw01 t ht).2 hκ
    refine hcs.trans (Real.sqrt_le_sqrt ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg T)

end Cslib.MachineLearning.Bandit.KernelUCB
