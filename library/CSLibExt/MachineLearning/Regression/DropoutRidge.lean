/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.LeastSquares
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dropout in linear regression

Dropout keeps each input of each example with probability $q$, $0 < q < 1$, independently of the
other inputs, and multiplies the kept inputs by $1/q$. What does it do to least squares? For random
masks of mean $q$, mean square $q$ and mean products $q^2$ within each example, it adds in mean to
the residual sum of squares the penalty $\frac{1-q}{q} \sum_j w_j^2 \sum_k X_{kj}^2$, a ridge
penalty in which each weight is scaled by the norm of its column. For a design without a zero
column, the fit therefore does not change when a feature is multiplied by a nonzero number, while
that of ridge regression can, and with one feature the dropout estimate is $q$ times the
least-squares estimate.

Throughout, $X$ is a real design matrix with $m$ rows (the examples) and columns indexed by a
finite type $\iota$ (the features), $y \in \mathbb{R}^m$ the responses, $w \in \mathbb{R}^\iota$
the weights, and $0 < q$ the keep probability. The dropout objective is
$J(w) = \sum_k (y_k - (Xw)_k)^2 + \frac{1-q}{q} \sum_j w_j^2 \sum_k X_{kj}^2$.

* `dropoutObjective` is $J$, and `dropoutEstimate` is the ridge estimate, with the coefficient
  $\frac{1-q}{q}$, of the matrix of the columns of $X$ divided by their norms
  $s_j = (\sum_k X_{kj}^2)^{1/2}$, divided coordinate by coordinate by $s$.
* `expected_dropout_loss`: for random masks $M_{kj}$ with $\mathbb{E} M_{kj} = q$,
  $\mathbb{E} M_{kj}^2 = q$ and $\mathbb{E} M_{kj} M_{kl} = q^2$ for $j \ne l$ (all integrable),
  the mean of $\sum_k (y_k - \frac{1}{q} \sum_j M_{kj} X_{kj} w_j)^2$ is $J(w)$.
* `dropout_estimate_spec`: for $0 < q < 1$ and a design with a nonzero entry in every column,
  $J(w)$ is the ridge objective of the normalized columns at the weights $s_j w_j$, and the dropout
  estimate is the unique minimizer of $J$.
* `dropout_fit_scale_invariant`: for $0 < q < 1$, a design with a nonzero entry in every column
  and nonzero numbers $a_j$, multiplying the column $j$ by $a_j$ changes $J$ only by dividing the
  weights by the $a_j$, and leaves the fitted values $X \hat w$ unchanged.
* `dropout_one_feature`: with one feature $x \ne 0$ and $0 < q < 1$, the dropout estimate is
  $q\, (\sum_k x_k y_k) / \sum_k x_k^2$.
* `ridge_fit_changes_with_scale`: with one example of response $1$, ridge regression with the
  coefficient $1$ fits $1/2$ with the feature $1$ and $4/5$ with the feature $2$, while dropout with
  any $0 < q < 1$ fits $q$ with both.

**Reading.** With one example of response $1$ and one feature, ridge regression with the coefficient
$1$ fits $1/2$ when the feature is $1$ and $4/5$ when the feature is $2$, while dropout with
$0 < q < 1$ fits $q$ in both cases: rescaling a feature changes how much ridge regression shrinks
the fit, and not how much dropout does.

## References

* N. Srivastava, G. Hinton, A. Krizhevsky, I. Sutskever and R. Salakhutdinov, *Dropout: a simple
  way to prevent neural networks from overfitting*, Journal of Machine Learning Research 15 (2014).
* S. Wager, S. Wang and P. Liang, *Dropout training as adaptive regularization*, Advances in Neural
  Information Processing Systems 26 (2013).
-/

@[expose] public section

namespace Cslib.MachineLearning.DropoutRidge

open Matrix Finset Real MeasureTheory Cslib.MachineLearning.LeastSquares

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- **The dropout objective.** For a real design matrix $X$ with $m$ rows and columns indexed by a
finite type $\iota$, responses $y \in \mathbb{R}^m$, a keep probability $q$ and weights
$w \in \mathbb{R}^\iota$, it is the residual sum of squares plus
$\frac{1-q}{q} \sum_j w_j^2 \sum_k X_{kj}^2$. For $q = 0$ the coefficient $\frac{1-q}{q}$ is $0$, by
the convention $x/0 = 0$, and the objective is the residual sum of squares.

Source: in substance, the objective of dropout in linear regression in S. Wager, S. Wang and
P. Liang, *Dropout training as adaptive regularization*, Advances in Neural Information Processing
Systems 26 (2013), and in N. Srivastava, G. Hinton, A. Krizhevsky, I. Sutskever and
R. Salakhutdinov, *Dropout: a simple way to prevent neural networks from overfitting*, Journal of
Machine Learning Research 15 (2014), in the section on marginalizing dropout. -/
noncomputable def dropoutObjective (X : Matrix (Fin m) ι ℝ) (y : Fin m → ℝ) (q : ℝ) (w : ι → ℝ) :
    ℝ :=
  rss X y w + (1 - q) / q * ∑ j, w j ^ 2 * ∑ k, X k j ^ 2

/-- **The dropout estimate.** With the column norms $s_j = (\sum_k X_{kj}^2)^{1/2}$ and the matrix
$\tilde X$ of the columns of $X$ divided by their norms, it is the ridge estimate of $\tilde X$ with
the coefficient $\frac{1-q}{q}$, divided coordinate by coordinate by $s$. A zero column has
$s_j = 0$; by the convention $x/0 = 0$ its column of $\tilde X$ and its coordinate of the estimate
are $0$, and for $q = 0$ the coefficient is $0$.

Source: introduced here as notation. -/
noncomputable def dropoutEstimate [DecidableEq ι] (X : Matrix (Fin m) ι ℝ) (y : Fin m → ℝ)
    (q : ℝ) : ι → ℝ :=
  fun j => ridgeEstimate (Matrix.of fun k n => X k n / √(∑ l, X l n ^ 2)) y ((1 - q) / q) j /
    √(∑ l, X l j ^ 2)

/-- **In mean, dropout with keep probability $q > 0$ adds to the residual sum of squares the penalty
$\frac{1-q}{q} \sum_j w_j^2 \sum_k X_{kj}^2$, for masks of mean $q$, mean square $q$ and mean
products $q^2$ within each example.** Let $X$ be a real matrix with $m$ rows and columns indexed by
a finite type $\iota$, $y \in \mathbb{R}^m$, $w \in \mathbb{R}^\iota$ and $q > 0$. Let $\mu$ be a
probability measure on $\Omega$ and $M_{kj} : \Omega \to \mathbb{R}$ masks such that $M_{kj}$ and
$M_{kj} M_{kl}$ are integrable, $\mathbb{E} M_{kj} = q$, $\mathbb{E} M_{kj}^2 = q$ and
$\mathbb{E} M_{kj} M_{kl} = q^2$ for $j \ne l$, for every example $k$ and features $j$, $l$. Then
$$
\mathbb{E} \sum_k \Bigl(y_k - \frac{1}{q} \sum_j M_{kj} X_{kj} w_j\Bigr)^2
  = \sum_k (y_k - (Xw)_k)^2 + \frac{1-q}{q} \sum_j w_j^2 \sum_k X_{kj}^2.
$$

Source: in substance, S. Wager, S. Wang and P. Liang, *Dropout training as adaptive
regularization*, Advances in Neural Information Processing Systems 26 (2013), and N. Srivastava,
G. Hinton, A. Krizhevsky, I. Sutskever and R. Salakhutdinov, *Dropout: a simple way to prevent
neural networks from overfitting*, Journal of Machine Learning Research 15 (2014), for linear
regression; written here with integrals and conditions on the first two moments of the masks only,
and the proof is derived here. -/
theorem expected_dropout_loss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Matrix (Fin m) ι ℝ) (y : Fin m → ℝ) (w : ι → ℝ) {q : ℝ}
    (hq : 0 < q) (M : Ω → Fin m → ι → ℝ)
    (h1 : ∀ k j, Integrable (fun ω => M ω k j) μ)
    (h2 : ∀ k j l, Integrable (fun ω => M ω k j * M ω k l) μ)
    (hmean : ∀ k j, ∫ ω, M ω k j ∂μ = q) (hsq : ∀ k j, ∫ ω, M ω k j * M ω k j ∂μ = q)
    (hcross : ∀ k j l, j ≠ l → ∫ ω, M ω k j * M ω k l ∂μ = q ^ 2) :
    ∫ ω, ∑ k, (y k - q⁻¹ * ∑ j, M ω k j * X k j * w j) ^ 2 ∂μ = dropoutObjective X y q w := by
  classical
  -- the square, expanded into terms linear in the masks and in their products
  have hexp : ∀ k ω, (y k - q⁻¹ * ∑ j, M ω k j * X k j * w j) ^ 2 =
      y k ^ 2 - 2 * y k * q⁻¹ * ∑ j, M ω k j * (X k j * w j) +
        q⁻¹ ^ 2 * ∑ j, ∑ l, M ω k j * M ω k l * (X k j * w j * (X k l * w l)) := by
    intro k ω
    have e : (∑ j, M ω k j * X k j * w j) ^ 2 =
        ∑ j, ∑ l, M ω k j * M ω k l * (X k j * w j * (X k l * w l)) := by
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
      ring
    have e2 : ∑ j, M ω k j * X k j * w j = ∑ j, M ω k j * (X k j * w j) :=
      sum_congr rfl fun j _ => by ring
    rw [sub_sq, mul_pow, e, ← e2]
    ring
  have hA : ∀ k, Integrable (fun ω => ∑ j, M ω k j * (X k j * w j)) μ :=
    fun k => integrable_finsetSum _ fun j _ => (h1 k j).mul_const _
  have hB : ∀ k, Integrable
      (fun ω => ∑ j, ∑ l, M ω k j * M ω k l * (X k j * w j * (X k l * w l))) μ :=
    fun k => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
      (h2 k j l).mul_const _
  have hterm : ∀ k, Integrable (fun ω => (y k - q⁻¹ * ∑ j, M ω k j * X k j * w j) ^ 2) μ := by
    intro k
    simp_rw [hexp k]
    exact ((integrable_const _).sub ((hA k).const_mul _)).add ((hB k).const_mul _)
  have hk : ∀ k, ∫ ω, (y k - q⁻¹ * ∑ j, M ω k j * X k j * w j) ^ 2 ∂μ =
      (y k - (X *ᵥ w) k) ^ 2 + (1 - q) / q * ∑ j, X k j ^ 2 * w j ^ 2 := by
    intro k
    simp_rw [hexp k]
    have iA : Integrable (fun ω => 2 * y k * q⁻¹ * ∑ j, M ω k j * (X k j * w j)) μ :=
      (hA k).const_mul _
    have iB : Integrable (fun ω => q⁻¹ ^ 2 *
        ∑ j, ∑ l, M ω k j * M ω k l * (X k j * w j * (X k l * w l))) μ := (hB k).const_mul _
    have iC : Integrable (fun ω => y k ^ 2 - 2 * y k * q⁻¹ * ∑ j, M ω k j * (X k j * w j)) μ :=
      (integrable_const _).sub iA
    rw [integral_add iC iB, integral_sub (integrable_const _) iA, integral_const,
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => (h1 k j).mul_const _,
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (h2 k j l).mul_const _]
    simp only [integral_mul_const, hmean, probReal_univ, one_smul]
    have hpair : ∀ j, ∫ ω, ∑ l, M ω k j * M ω k l * (X k j * w j * (X k l * w l)) ∂μ =
        q ^ 2 * ∑ l, X k j * w j * (X k l * w l) + (q - q ^ 2) * (X k j ^ 2 * w j ^ 2) := by
      intro j
      rw [integral_finsetSum _ fun l _ => (h2 k j l).mul_const _]
      simp only [integral_mul_const]
      rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add _ _ (mem_univ j), hsq,
        sum_congr rfl fun l hl => by rw [hcross k j l (Ne.symm (ne_of_mem_erase hl))], mul_add,
        mul_sum]
      ring
    simp only [hpair]
    set P := (X *ᵥ w) k with hP
    have hXw : P = ∑ j, X k j * w j := rfl
    have e1 : ∑ j, q * (X k j * w j) = q * P := by rw [← mul_sum, hXw]
    have e2 : ∑ j, (q ^ 2 * ∑ l, X k j * w j * (X k l * w l) + (q - q ^ 2) * (X k j ^ 2 * w j ^ 2))
        = q ^ 2 * P ^ 2 + (q - q ^ 2) * ∑ j, X k j ^ 2 * w j ^ 2 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hXw, sq (∑ j, X k j * w j), sum_mul_sum]
    rw [e1, e2]
    have hq' : q ≠ 0 := hq.ne'
    field_simp
    ring
  rw [integral_finsetSum _ fun k _ => hterm k]
  simp only [hk]
  rw [dropoutObjective, rss_eq_sum, sum_add_distrib, ← mul_sum, sum_comm]
  congr 2
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

omit [Fintype ι] in
-- The column norms are positive when every column has a nonzero entry.
private lemma colNorm_pos {X : Matrix (Fin m) ι ℝ} (hX : ∀ j, ∃ k, X k j ≠ 0) (j : ι) :
    0 < √(∑ k, X k j ^ 2) := by
  obtain ⟨k, hk⟩ := hX j
  refine Real.sqrt_pos.2 (lt_of_lt_of_le (pow_pos (abs_pos.2 hk) 2 |>.trans_eq (sq_abs _)) ?_)
  exact single_le_sum (f := fun k => X k j ^ 2) (fun k _ => sq_nonneg _) (mem_univ k)

-- The dropout objective is the ridge objective of the normalized columns.
private lemma objective_eq_ridge {q : ℝ} {X : Matrix (Fin m) ι ℝ} (y : Fin m → ℝ)
    (hX : ∀ j, ∃ k, X k j ≠ 0) (w : ι → ℝ) :
    dropoutObjective X y q w = ridge (Matrix.of fun k n => X k n / √(∑ l, X l n ^ 2)) y
      ((1 - q) / q) fun j => √(∑ k, X k j ^ 2) * w j := by
  have hs := colNorm_pos hX
  have hmul : (Matrix.of fun k n => X k n / √(∑ l, X l n ^ 2)) *ᵥ
      (fun j => √(∑ k, X k j ^ 2) * w j) = X *ᵥ w := by
    funext k
    simp only [mulVec, dotProduct, Matrix.of_apply]
    refine sum_congr rfl fun i _ => ?_
    have := (hs i).ne'
    field_simp
  rw [dropoutObjective, ridge, rss, rss, hmul]
  congr 2
  simp only [dotProduct]
  refine sum_congr rfl fun j _ => ?_
  rw [show √(∑ k, X k j ^ 2) * w j * (√(∑ k, X k j ^ 2) * w j) =
      w j ^ 2 * √(∑ k, X k j ^ 2) ^ 2 by ring,
    Real.sq_sqrt (sum_nonneg fun k _ => sq_nonneg _)]

variable [DecidableEq ι]

/-- **For $0 < q < 1$ and a design without a zero column, the dropout objective has a unique
minimizer, the ridge estimate of the normalized columns divided by their norms.** Let $X$ be a real
matrix with $m$ rows and columns indexed by a finite type $\iota$, with a nonzero entry in every
column, $y \in \mathbb{R}^m$ and $0 < q < 1$. Let $s_j = (\sum_k X_{kj}^2)^{1/2}$,
$\tilde X_{kj} = X_{kj} / s_j$, $c = \frac{1-q}{q}$, and
$J(w) = \sum_k (y_k - (Xw)_k)^2 + c \sum_j w_j^2 \sum_k X_{kj}^2$. Let
$\hat w_j = \hat\theta_j / s_j$, where
$\hat\theta = (\tilde X^\top \tilde X + c I)^{-1} \tilde X^\top y$ is the ridge estimate of
$\tilde X$ with the coefficient $c$. Then:

1. $J(w) = \sum_k (y_k - (\tilde X v)_k)^2 + c \sum_j v_j^2$ with $v_j = s_j w_j$, for every $w$;
2. $J(\hat w) \le J(w)$ for every $w$;
3. if $J(w) \le J(\hat w)$, then $w = \hat w$.

Source: in substance, S. Wager, S. Wang and P. Liang, *Dropout training as adaptive
regularization*, Advances in Neural Information Processing Systems 26 (2013), where dropout in
linear regression is a ridge penalty scaled by the diagonal of $X^\top X$, and N. Srivastava,
G. Hinton, A. Krizhevsky, I. Sutskever and R. Salakhutdinov, *Dropout: a simple way to prevent
neural networks from overfitting*, Journal of Machine Learning Research 15 (2014), where it is
written as ridge regression in the weights multiplied by $q$, each weight penalized by the norm of
its column; written here through the ridge estimate of the normalized columns, and the proof is
derived here. -/
theorem dropout_estimate_spec {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (X : Matrix (Fin m) ι ℝ)
    (y : Fin m → ℝ) (hX : ∀ j, ∃ k, X k j ≠ 0) :
    (∀ w, dropoutObjective X y q w = ridge (Matrix.of fun k n => X k n / √(∑ l, X l n ^ 2)) y
      ((1 - q) / q) fun j => √(∑ k, X k j ^ 2) * w j) ∧
    (∀ w, dropoutObjective X y q (dropoutEstimate X y q) ≤ dropoutObjective X y q w) ∧
    (∀ w, dropoutObjective X y q w ≤ dropoutObjective X y q (dropoutEstimate X y q) →
      w = dropoutEstimate X y q) := by
  have hs := colNorm_pos hX
  have hc : 0 < (1 - q) / q := div_pos (by linarith) hq0
  have hest : (fun j => √(∑ k, X k j ^ 2) * dropoutEstimate X y q j) =
      ridgeEstimate (Matrix.of fun k n => X k n / √(∑ l, X l n ^ 2)) y ((1 - q) / q) := by
    funext j
    have := (hs j).ne'
    simp only [dropoutEstimate]
    field_simp
  refine ⟨objective_eq_ridge y hX, fun w => ?_, fun w hw => ?_⟩
  · rw [objective_eq_ridge y hX, objective_eq_ridge y hX, hest]
    exact ridge_le_ridgeEstimate _ y hc _
  · rw [objective_eq_ridge y hX, objective_eq_ridge y hX, hest] at hw
    have h := eq_ridgeEstimate_of_ridge_le _ y hc hw
    rw [← hest] at h
    funext j
    have hj := congrFun h j
    exact mul_left_cancel₀ (hs j).ne' hj

/-- **For $0 < q < 1$ and a design without a zero column, the fit of dropout does not change when a
feature is multiplied by a nonzero number.** Let $X$ be a real matrix with $m$ rows and columns
indexed by a finite type $\iota$, with a nonzero entry in every column, $y \in \mathbb{R}^m$,
$0 < q < 1$, and $a_j \ne 0$ for every $j$. Let $J_X$ be the dropout objective of $X$ and
$\hat w(X)$ its minimizer, and let $XA$ be $X$ with its column $j$ multiplied by $a_j$. Then:

1. $J_{XA}(v)$ is $J_X$ at the weights $a_j v_j$, for every $v$;
2. $XA\, \hat w(XA) = X \hat w(X)$.

Source: in substance, S. Wager, S. Wang and P. Liang, *Dropout training as adaptive
regularization*, Advances in Neural Information Processing Systems 26 (2013), where dropout in
linear regression is a ridge penalty applied after a scaling of the features; the statement on
rescaled features and its proof are derived here. -/
theorem dropout_fit_scale_invariant {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (X : Matrix (Fin m) ι ℝ)
    (y : Fin m → ℝ) (hX : ∀ j, ∃ k, X k j ≠ 0) (a : ι → ℝ) (ha : ∀ j, a j ≠ 0) :
    (∀ v, dropoutObjective (X * diagonal a) y q v = dropoutObjective X y q fun j => a j * v j) ∧
    (X * diagonal a) *ᵥ dropoutEstimate (X * diagonal a) y q = X *ᵥ dropoutEstimate X y q := by
  have hobj : ∀ v, dropoutObjective (X * diagonal a) y q v =
      dropoutObjective X y q fun j => a j * v j := by
    intro v
    have hmv : (X * diagonal a) *ᵥ v = X *ᵥ fun j => a j * v j := by
      rw [← mulVec_mulVec]
      congr 1
      funext j
      exact mulVec_diagonal _ _ _
    rw [dropoutObjective, dropoutObjective, rss, rss, hmv]
    congr 2
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_diagonal, mul_pow, ← sum_mul]
    ring
  refine ⟨hobj, ?_⟩
  have hXa : ∀ j, ∃ k, (X * diagonal a) k j ≠ 0 := by
    intro j
    obtain ⟨k, hk⟩ := hX j
    exact ⟨k, by rw [mul_diagonal]; exact mul_ne_zero hk (ha j)⟩
  obtain ⟨-, hmin, -⟩ := dropout_estimate_spec hq0 hq1 X y hX
  obtain ⟨-, -, huniq⟩ := dropout_estimate_spec hq0 hq1 (X * diagonal a) y hXa
  set u : ι → ℝ := fun j => dropoutEstimate X y q j / a j with hu
  have hau : (fun j => a j * u j) = dropoutEstimate X y q := by
    funext j
    have := ha j
    simp only [hu]
    field_simp
  have hu_eq : u = dropoutEstimate (X * diagonal a) y q := by
    refine huniq u ?_
    rw [hobj, hobj, hau]
    exact hmin _
  rw [← hu_eq, ← mulVec_mulVec]
  congr 1
  rw [← hau]
  funext j
  exact mulVec_diagonal _ _ _

/-- **With one feature other than $0$ and $0 < q < 1$, the dropout estimate is $q$ times the
least-squares estimate.** Let $X$ be a real matrix with $m$ rows and one column $x \ne 0$,
$y \in \mathbb{R}^m$ and $0 < q < 1$. Then the minimizer of the dropout objective is
$q\, (\sum_k x_k y_k) / \sum_k x_k^2$.

Source: derived here, with its proof. -/
theorem dropout_one_feature {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (X : Matrix (Fin m) (Fin 1) ℝ)
    (y : Fin m → ℝ) (hX : ∃ k, X k 0 ≠ 0) :
    dropoutEstimate X y q 0 = q * ((∑ k, X k 0 * y k) / ∑ k, X k 0 ^ 2) := by
  have hX' : ∀ j, ∃ k, X k j ≠ 0 := fun j => by rw [Subsingleton.elim j 0]; exact hX
  have ha : 0 < ∑ k, X k 0 ^ 2 := by
    have := colNorm_pos hX' 0
    exact Real.sqrt_pos.1 this
  obtain ⟨-, -, huniq⟩ := dropout_estimate_spec hq0 hq1 X y hX'
  set a := ∑ k, X k 0 ^ 2 with hadef
  set b := ∑ k, X k 0 * y k with hbdef
  -- the objective as a quadratic in the single weight
  have hJ : ∀ w : Fin 1 → ℝ, dropoutObjective X y q w =
      ∑ k, y k ^ 2 - 2 * w 0 * b + w 0 ^ 2 * a / q := by
    intro w
    rw [dropoutObjective, rss_eq_sum, Fin.sum_univ_one]
    simp only [mulVec, dotProduct, Fin.sum_univ_one]
    have e : ∑ k, (y k - X k 0 * w 0) ^ 2 = ∑ k, y k ^ 2 - 2 * w 0 * b + w 0 ^ 2 * a := by
      rw [hadef, hbdef, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      ring
    rw [e]
    field_simp
    ring
  have h := huniq (fun _ => q * (b / a)) (by
    rw [hJ, hJ]
    have : 0 ≤ a / q * (dropoutEstimate X y q 0 - q * (b / a)) ^ 2 := by positivity
    have e : ∑ k, y k ^ 2 - 2 * dropoutEstimate X y q 0 * b + dropoutEstimate X y q 0 ^ 2 * a / q -
        (∑ k, y k ^ 2 - 2 * (q * (b / a)) * b + (q * (b / a)) ^ 2 * a / q) =
        a / q * (dropoutEstimate X y q 0 - q * (b / a)) ^ 2 := by
      field_simp
      ring
    linarith)
  exact (congrFun h 0).symm

/-- **With one example of response $1$ and one feature, the fit of ridge regression with the
coefficient $1$ changes when the feature is rescaled, and the fit of dropout with $0 < q < 1$ does
not.** With one example of response $1$ and one feature, ridge regression with the coefficient $1$
fits $1/2$ when the feature is $1$ and $4/5$ when the feature is $2$, while the minimizer of the
dropout objective with $0 < q < 1$ fits $q$ in both cases.

Source: derived here, with its proof. -/
theorem ridge_fit_changes_with_scale {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    !![(1 : ℝ)] *ᵥ ridgeEstimate !![(1 : ℝ)] ![1] 1 = ![1 / 2] ∧
    !![(2 : ℝ)] *ᵥ ridgeEstimate !![(2 : ℝ)] ![1] 1 = ![4 / 5] ∧
    !![(1 : ℝ)] *ᵥ dropoutEstimate !![(1 : ℝ)] ![1] q = ![q] ∧
    !![(2 : ℝ)] *ᵥ dropoutEstimate !![(2 : ℝ)] ![1] q = ![q] := by
  -- the ridge objective of one example and one feature `x`, with the response `1`
  have hR : ∀ (x : ℝ) (θ : Fin 1 → ℝ), ridge !![x] ![1] 1 θ = (1 - x * θ 0) ^ 2 + θ 0 ^ 2 := by
    intro x θ
    simp only [ridge, rss, dotProduct, mulVec, Fin.sum_univ_one, Pi.sub_apply]
    simp
    ring
  have hfun : ∀ (x c : ℝ) (v : Fin 1 → ℝ), v 0 = c → !![x] *ᵥ v = ![x * c] := by
    intro x c v hv
    funext k
    fin_cases k
    simp [mulVec, dotProduct, hv]
  have e1 : ridgeEstimate !![(1 : ℝ)] ![1] 1 = ![1 / 2] := by
    refine (eq_ridgeEstimate_of_ridge_le _ _ one_pos ?_).symm
    rw [hR, hR]
    simp only [Matrix.cons_val_zero]
    nlinarith [sq_nonneg (ridgeEstimate !![(1 : ℝ)] ![1] 1 0 - 1 / 2)]
  have e2 : ridgeEstimate !![(2 : ℝ)] ![1] 1 = ![2 / 5] := by
    refine (eq_ridgeEstimate_of_ridge_le _ _ one_pos ?_).symm
    rw [hR, hR]
    simp only [Matrix.cons_val_zero]
    nlinarith [sq_nonneg (ridgeEstimate !![(2 : ℝ)] ![1] 1 0 - 2 / 5)]
  have d1 := dropout_one_feature hq0 hq1 !![(1 : ℝ)] ![1] ⟨0, by simp⟩
  have d2 := dropout_one_feature hq0 hq1 !![(2 : ℝ)] ![1] ⟨0, by simp⟩
  simp only [Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
    Matrix.cons_val_fin_one] at d1 d2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, hfun 1 (1 / 2) _ rfl]
    norm_num
  · rw [e2, hfun 2 (2 / 5) _ rfl]
    norm_num
  · rw [hfun 1 _ _ d1]
    norm_num
  · rw [hfun 2 _ _ d2]
    congr 1
    norm_num
    field_simp

end Cslib.MachineLearning.DropoutRidge
