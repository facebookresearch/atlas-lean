/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import MathlibExt.Analysis.Convex.GradientDescent

/-!
# Gradient descent with old gradients

In asynchronous training the gradient that is applied now was computed at the parameters of up to
$\tau$ steps ago. How much smaller must the step be, and what does the delay cost?

**Setting.** $E$ is a real Hilbert space and $f : E \to \mathbb{R}$ is differentiable with an
$L$-Lipschitz gradient, $L > 0$, and bounded below by $f_*$. The steps are
$x_{k+1} = x_k - \eta \nabla f(x_{j(k)})$ with $\eta > 0$ and $k - \tau \le j(k) \le k$: each
applied gradient was computed at most $\tau$ steps ago, and the delays may change from step to step
in any way, chosen before or during the run. The first points may also be given as a history, with
the rule from a step $s$ on.

* `sum_norm_gradient_sq_le_of_history`: from a history $x_0, \dots, x_s$, if
  $\eta L + (\eta L \tau)^2 \le 1$, then $\sum_{s \le k < n} |\nabla f(x_k)|^2 \le
  2 (f(x_s) - f_*) / \eta + L^2 \tau^2 \sum_{i < s} |x_{i+1} - x_i|^2$.
* `sum_norm_gradient_sq_le`: if $\eta L + (\eta L \tau)^2 \le 1$, then
  $\sum_{k < n} |\nabla f(x_k)|^2 \le 2 (f(x_0) - f_*) / \eta$, the bound for fresh gradients.
* `average_norm_gradient_sq_le`: the step $\eta = 1 / (L (1 + \tau))$ satisfies the condition, and
  the mean of the squared gradient norms at the first $n$ points is at most
  $2 L (1 + \tau) (f(x_0) - f_*) / n$.
* `quadratic_oscillation`: for $f(y) = L y^2 / 2$ on $\mathbb{R}$ and the constant delay $\tau$, the
  step with $\eta L = 2 \sin(\pi / (4 \tau + 2)) \le 2 / (1 + \tau)$ has a run from a history
  $x_0, \dots, x_\tau$ with $|f'(x_k)| = L$ at every multiple $k$ of $2 \tau + 1$.

**Reading.** For an $L$-smooth function bounded below and gradients at most $\tau$ steps old, every
step with $\eta L + (\eta L \tau)^2 \le 1$, for instance $\eta = 1 / (L (1 + \tau))$, keeps the sum
of the squared gradient norms at most $2 (f(x_0) - f_*) / \eta$, as for fresh gradients with that
step; with $\eta = 1 / (L (1 + \tau))$ the delay costs a factor $1 + \tau$ in the bound on the mean
of the squared gradient norms. For the quadratic $L y^2 / 2$ with the constant delay $\tau$, the
step $\eta L = 2 \sin(\pi / (4 \tau + 2)) \le 2 / (1 + \tau)$ has a run from a history with gradient
norm $L$ at every multiple of $2 \tau + 1$.

**Not claimed:** noise in the gradients, convergence of the points or of $f(x_k)$ to the least
value, that every step larger than the condition allows fails, and steps adapted to the delay that
is seen.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, §9.3.1
  (the bound `f(x⁺) ≤ f(x) - ‖∇f(x)‖² / (2M)` for the step `1 / M`) (not read; unverified); cf.
  Y. Nesterov, *Introductory Lectures on Convex Optimization*, Kluwer, 2004, Ch. 1 (the gradient
  method) (not read; unverified).
* A. Khaled and P. Richtárik,
  [*Better Theory for SGD in the Nonconvex World*](https://arxiv.org/abs/2002.03329v3), §4.5,
  Lemma 1, eq. (14), and §10.1 (proof), where the lower bound is the infimum (not read; unverified).
* J. N. Tsitsiklis, D. P. Bertsekas and M. Athans, *Distributed asynchronous
  deterministic and stochastic gradient optimization algorithms*, IEEE Transactions on Automatic
  Control 31 (1986), 803–812 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.GradientDescentWithOldGradients

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- A sum of consecutive differences over `[m, n)`.
private theorem sum_Ico_diff_eq {M : Type*} [AddCommGroup M] (F : ℕ → M) {m n : ℕ} (h : m ≤ n) :
    ∑ i ∈ Ico m n, (F (i + 1) - F i) = F n - F m := by
  rw [sum_Ico_eq_sum_range]
  have := sum_range_sub (fun k => F (m + k)) (n - m)
  simp only [← add_assoc] at this
  rw [this, Nat.add_sub_cancel' h, add_zero]

-- Each index is counted at most `τ` times when the windows of the last `τ` steps are added up.
private theorem sum_window_le {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (τ s n : ℕ) :
    ∑ k ∈ Ico s n, ∑ i ∈ Ico (k - τ) k, a i ≤ τ * ∑ i ∈ range n, a i := by
  have hwin : ∀ k ∈ Ico s n, ∑ i ∈ Ico (k - τ) k, a i =
      ∑ i ∈ range n, if k - τ ≤ i ∧ i < k then a i else 0 := fun k hk => by
    rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_Ico, mem_filter, mem_range]
    have := (mem_Ico.1 hk).2
    omega
  calc ∑ k ∈ Ico s n, ∑ i ∈ Ico (k - τ) k, a i
      = ∑ k ∈ Ico s n, ∑ i ∈ range n, if k - τ ≤ i ∧ i < k then a i else 0 := sum_congr rfl hwin
    _ ≤ ∑ k ∈ range n, ∑ i ∈ range n, if k - τ ≤ i ∧ i < k then a i else 0 := by
        refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ =>
          sum_nonneg fun i _ => ?_
        · simp only [mem_Ico, mem_range] at hk ⊢
          exact hk.2
        · split_ifs
          · exact ha i
          · exact le_rfl
    _ = ∑ i ∈ range n, ∑ k ∈ range n, if k - τ ≤ i ∧ i < k then a i else 0 := sum_comm
    _ = ∑ i ∈ range n, (#{k ∈ range n | k - τ ≤ i ∧ i < k} : ℝ) * a i := by
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ range n, (τ : ℝ) * a i := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (ha i)
        have hsub : {k ∈ range n | k - τ ≤ i ∧ i < k} ⊆ Ioc i (i + τ) := fun k hk => by
          simp only [mem_filter, mem_range, mem_Ioc] at hk ⊢
          omega
        have := card_le_card hsub
        rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at this
        exact_mod_cast this
    _ = τ * ∑ i ∈ range n, a i := (mul_sum _ _ _).symm

-- The gradient at an old point differs from the current one by at most `L √τ` times the
-- root of the sum of the squared steps in between.
private theorem norm_gradient_drift_sq_le {f : E → ℝ} {L : ℝ} (hL : 0 < L)
    (hsmooth : LipschitzWith ⟨L, hL.le⟩ (gradient f)) (x : ℕ → E) {k m τ : ℕ} (hm : m ≤ k)
    (hτ : k ≤ m + τ) :
    ‖gradient f (x k) - gradient f (x m)‖ ^ 2 ≤
      L ^ 2 * τ * ∑ i ∈ Ico (k - τ) k, ‖x (i + 1) - x i‖ ^ 2 := by
  have hlip : ‖gradient f (x k) - gradient f (x m)‖ ≤ L * ‖x k - x m‖ := by
    have := hsmooth.dist_le_mul (x k) (x m)
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this
  have htel : x k - x m = ∑ i ∈ Ico m k, (x (i + 1) - x i) := (sum_Ico_diff_eq x hm).symm
  have hnorm : ‖x k - x m‖ ≤ ∑ i ∈ Ico m k, ‖x (i + 1) - x i‖ := by
    rw [htel]
    exact norm_sum_le _ _
  have hcs : (∑ i ∈ Ico m k, ‖x (i + 1) - x i‖) ^ 2 ≤
      #(Ico m k) * ∑ i ∈ Ico m k, ‖x (i + 1) - x i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  have hcard : (#(Ico m k) : ℝ) ≤ τ := by
    rw [Nat.card_Ico]
    exact_mod_cast (by omega : k - m ≤ τ)
  have hsub : ∑ i ∈ Ico m k, ‖x (i + 1) - x i‖ ^ 2 ≤ ∑ i ∈ Ico (k - τ) k, ‖x (i + 1) - x i‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (by omega) le_rfl)
      fun i _ _ => sq_nonneg _
  have h0 : 0 ≤ ‖gradient f (x k) - gradient f (x m)‖ := norm_nonneg _
  calc ‖gradient f (x k) - gradient f (x m)‖ ^ 2 ≤ (L * ‖x k - x m‖) ^ 2 :=
        pow_le_pow_left₀ h0 hlip 2
    _ ≤ (L * ∑ i ∈ Ico m k, ‖x (i + 1) - x i‖) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hL.le (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hnorm hL.le) 2
    _ = L ^ 2 * (∑ i ∈ Ico m k, ‖x (i + 1) - x i‖) ^ 2 := by ring
    _ ≤ L ^ 2 * (τ * ∑ i ∈ Ico m k, ‖x (i + 1) - x i‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (sq_nonneg L)
        exact mul_le_mul_of_nonneg_right hcard (sum_nonneg fun i _ => sq_nonneg _)
    _ ≤ L ^ 2 * (τ * ∑ i ∈ Ico (k - τ) k, ‖x (i + 1) - x i‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg τ))
          (sq_nonneg L)
    _ = _ := by ring

-- One step with an old gradient: the descent lemma with `⟪u, v⟫ = (‖u‖² + ‖v‖² - ‖u - v‖²) / 2`.
private theorem step_le {f : E → ℝ} {L η : ℝ} (hL : 0 < L) (hdiff : Differentiable ℝ f)
    (hsmooth : LipschitzWith ⟨L, hL.le⟩ (gradient f)) (y z : E) :
    f (y - η • gradient f z) ≤ f y - η / 2 * ‖gradient f y‖ ^ 2 -
      η / 2 * (1 - η * L) * ‖gradient f z‖ ^ 2 +
      η / 2 * ‖gradient f y - gradient f z‖ ^ 2 := by
  have h := MetaMathlibExt.gradientDescent_descent_lemma hL.le hdiff hsmooth y
    (-(η • gradient f z))
  rw [← sub_eq_add_neg, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at h
  have hpol := norm_sub_sq_real (gradient f y) (gradient f z)
  rw [hpol]
  linarith

/-- **For an $L$-smooth function bounded below by $f_*$ on a real Hilbert space, a given history
$x_0, \dots, x_s$ and, from the step $s$ on, steps with gradients at most $\tau$ steps old, if
$\eta > 0$ and $\eta L + (\eta L \tau)^2 \le 1$, the squared gradient norms at the points from $s$
on add up to at most $2 (f(x_s) - f_*) / \eta + L^2 \tau^2 \sum_{i < s} |x_{i+1} - x_i|^2$.**

Let $f : E \to \mathbb{R}$ be differentiable with $L$-Lipschitz gradient, $L > 0$, and $f \ge f_*$
everywhere. Let the points $x_0, \dots, x_s$ be arbitrary and, for every $k \ge s$,
$x_{k+1} = x_k - \eta \nabla f(x_{j(k)})$ with $k - \tau \le j(k) \le k$; the delays $k - j(k)$ may
change from step to step and $j(k)$ may point into the history. If $\eta > 0$ and
$\eta L + (\eta L \tau)^2 \le 1$, then for every $n$,
$$\sum_{s \le k < n} |\nabla f(x_k)|^2 \le \frac{2 (f(x_s) - f_*)}{\eta} +
L^2 \tau^2 \sum_{i < s} |x_{i+1} - x_i|^2.$$

Source: derived here, except that for $\tau = 0$, where the condition is $0 < \eta \le 1 / L$,
$j(k) = k$ and the term of the history vanishes, the bound is the sum over the steps $k \ge s$ of
the sufficient decrease of a gradient step: S. Boyd and L. Vandenberghe, *Convex Optimization*,
Cambridge University Press, 2004, §9.3.1 (the bound `f(x⁺) ≤ f(x) - ‖∇f(x)‖² / (2M)` for the step
`1 / M`) (not read; unverified); cf. Y. Nesterov, *Introductory Lectures on Convex Optimization*,
Kluwer, 2004, Ch. 1 (the gradient method) (not read; unverified). For $n = s + 1$ the bound also
follows from $|\nabla f(x)|^2 \le 2 L (f(x) - f_*)$, since $\eta L \le 1$ and the term of the
history is nonnegative: A. Khaled and P. Richtárik, [*Better Theory for SGD in the Nonconvex
World*](https://arxiv.org/abs/2002.03329v3), §4.5, Lemma 1, eq. (14), and §10.1 (proof), where the
lower bound is the infimum (not read; unverified). -/
theorem sum_norm_gradient_sq_le_of_history {f : E → ℝ} {L η fLow : ℝ} {τ s : ℕ} (hL : 0 < L)
    (hdiff : Differentiable ℝ f) (hsmooth : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hLow : ∀ y, fLow ≤ f y) (hη : 0 < η) (hcond : η * L + (η * L * τ) ^ 2 ≤ 1)
    (x : ℕ → E) (j : ℕ → ℕ) (hj : ∀ k, s ≤ k → j k ≤ k ∧ k ≤ j k + τ)
    (hx : ∀ k, s ≤ k → x (k + 1) = x k - η • gradient f (x (j k))) (n : ℕ) :
    ∑ k ∈ Ico s n, ‖gradient f (x k)‖ ^ 2 ≤
      2 * (f (x s) - fLow) / η + L ^ 2 * τ ^ 2 * ∑ i ∈ range s, ‖x (i + 1) - x i‖ ^ 2 := by
  set D : ℕ → ℝ := fun i => ‖x (i + 1) - x i‖ ^ 2 with hDdef
  have hD0 : ∀ i, 0 ≤ D i := fun i => sq_nonneg _
  have hDs : 0 ≤ ∑ i ∈ range s, D i := sum_nonneg fun i _ => hD0 i
  have hfs : 0 ≤ f (x s) - fLow := sub_nonneg.2 (hLow _)
  rcases le_or_gt n s with hns | hsn
  · rw [Ico_eq_empty_of_le hns, sum_empty]
    have : 0 ≤ 2 * (f (x s) - fLow) / η := div_nonneg (by linarith) hη.le
    have : 0 ≤ L ^ 2 * τ ^ 2 * ∑ i ∈ range s, D i := by positivity
    linarith
  set G := ∑ k ∈ Ico s n, ‖gradient f (x k)‖ ^ 2 with hGdef
  set H := ∑ k ∈ Ico s n, ‖gradient f (x (j k))‖ ^ 2 with hHdef
  set W := ∑ k ∈ Ico s n, ∑ i ∈ Ico (k - τ) k, D i with hWdef
  have hstep : ∀ k ∈ Ico s n, f (x (k + 1)) - f (x k) ≤
      -(η / 2 * ‖gradient f (x k)‖ ^ 2) - η / 2 * (1 - η * L) * ‖gradient f (x (j k))‖ ^ 2 +
        η / 2 * (L ^ 2 * τ * ∑ i ∈ Ico (k - τ) k, D i) := fun k hk => by
    have hks : s ≤ k := (mem_Ico.1 hk).1
    have h1 := step_le (η := η) hL hdiff hsmooth (x k) (x (j k))
    have h2 := norm_gradient_drift_sq_le hL hsmooth x (hj k hks).1 (hj k hks).2
    rw [← hx k hks] at h1
    have h3 : η / 2 * ‖gradient f (x k) - gradient f (x (j k))‖ ^ 2 ≤
        η / 2 * (L ^ 2 * τ * ∑ i ∈ Ico (k - τ) k, D i) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hsum : f (x n) - f (x s) ≤ -(η / 2 * G) - η / 2 * (1 - η * L) * H +
      η / 2 * (L ^ 2 * τ * W) := by
    rw [← sum_Ico_diff_eq (fun k => f (x k)) hsn.le]
    refine (sum_le_sum hstep).trans (le_of_eq ?_)
    simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← mul_sum, hGdef, hHdef, hWdef]
  have hwin : W ≤ τ * ∑ i ∈ range n, D i := sum_window_le hD0 τ s n
  have hsplit : ∑ i ∈ range n, D i = ∑ i ∈ range s, D i + ∑ i ∈ Ico s n, D i :=
    (sum_range_add_sum_Ico _ hsn.le).symm
  have hDh : ∑ i ∈ Ico s n, D i = η ^ 2 * H := by
    rw [hHdef, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hxi := hx i (mem_Ico.1 hi).1
    simp only [hDdef, hxi, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
  have hH0 : 0 ≤ H := sum_nonneg fun k _ => sq_nonneg _
  have hcond' : η ^ 2 * L ^ 2 * τ ^ 2 ≤ 1 - η * L := by nlinarith [hcond]
  have hHterm : η / 2 * (L ^ 2 * τ ^ 2 * η ^ 2) * H ≤ η / 2 * (1 - η * L) * H := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith [hcond']) ?_) hH0
    positivity
  have hWterm : η / 2 * (L ^ 2 * τ * W) ≤
      η / 2 * (L ^ 2 * τ * (τ * (∑ i ∈ range s, D i + η ^ 2 * H))) := by
    rw [← hDh, ← hsplit]
    gcongr
  have hlow : fLow ≤ f (x n) := hLow _
  have key : η / 2 * G ≤ f (x s) - fLow + η / 2 * (L ^ 2 * τ ^ 2 * ∑ i ∈ range s, D i) := by
    nlinarith [hsum, hHterm, hWterm, hlow]
  calc G = 2 / η * (η / 2 * G) := by field_simp
    _ ≤ 2 / η * (f (x s) - fLow + η / 2 * (L ^ 2 * τ ^ 2 * ∑ i ∈ range s, D i)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by
        field_simp

/-- **For an $L$-smooth function bounded below by $f_*$ on a real Hilbert space and the steps
$x_{k+1} = x_k - \eta \nabla f(x_{j(k)})$ with gradients at most $\tau$ steps old, if $\eta > 0$ and
$\eta L + (\eta L \tau)^2 \le 1$, the squared gradient norms add up to at most
$2 (f(x_0) - f_*) / \eta$, the bound for fresh gradients.**

Let $f : E \to \mathbb{R}$ be differentiable with $L$-Lipschitz gradient, $L > 0$, $f \ge f_*$
everywhere, and $x_{k+1} = x_k - \eta \nabla f(x_{j(k)})$ for every $k$, with
$k - \tau \le j(k) \le k$; the delays may change from step to step. If $\eta > 0$ and
$\eta L + (\eta L \tau)^2 \le 1$, then $\sum_{k < n} |\nabla f(x_k)|^2 \le 2 (f(x_0) - f_*) / \eta$
for every $n$.

Source: derived here, except that for $\tau = 0$, where the condition is $0 < \eta \le 1 / L$ and
the steps are those of gradient descent, the bound is the sum over the steps of the sufficient
decrease of a gradient step: S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge
University Press, 2004, §9.3.1 (the bound `f(x⁺) ≤ f(x) - ‖∇f(x)‖² / (2M)` for the step `1 / M`)
(not read; unverified); cf. Y. Nesterov, *Introductory Lectures on Convex Optimization*, Kluwer,
2004, Ch. 1 (the gradient method) (not read; unverified). For $n = 1$ the bound also follows from
$|\nabla f(x)|^2 \le 2 L (f(x) - f_*)$, since $\eta L \le 1$: A. Khaled and P. Richtárik, [*Better
Theory for SGD in the Nonconvex World*](https://arxiv.org/abs/2002.03329v3), §4.5, Lemma 1, eq.
(14), and §10.1 (proof), where the lower bound is the infimum (not read; unverified). -/
theorem sum_norm_gradient_sq_le {f : E → ℝ} {L η fLow : ℝ} {τ : ℕ} (hL : 0 < L)
    (hdiff : Differentiable ℝ f) (hsmooth : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hLow : ∀ y, fLow ≤ f y) (hη : 0 < η) (hcond : η * L + (η * L * τ) ^ 2 ≤ 1)
    (x : ℕ → E) (j : ℕ → ℕ) (hj : ∀ k, j k ≤ k ∧ k ≤ j k + τ)
    (hx : ∀ k, x (k + 1) = x k - η • gradient f (x (j k))) (n : ℕ) :
    ∑ k ∈ range n, ‖gradient f (x k)‖ ^ 2 ≤ 2 * (f (x 0) - fLow) / η := by
  have h := sum_norm_gradient_sq_le_of_history (s := 0) hL hdiff hsmooth hLow hη hcond x j
    (fun k _ => hj k) (fun k _ => hx k) n
  simp only [range_zero, sum_empty, mul_zero, add_zero] at h
  rwa [← range_eq_Ico] at h

/-- **For an $L$-smooth function bounded below by $f_*$ on a real Hilbert space and gradients at
most $\tau$ steps old, the step $\eta = 1 / (L (1 + \tau))$ satisfies
$\eta L + (\eta L \tau)^2 \le 1$, and the mean of the squared gradient norms at the first $n$ points
is at most $2 L (1 + \tau) (f(x_0) - f_*) / n$.**

Let $f : E \to \mathbb{R}$ be differentiable with $L$-Lipschitz gradient, $L > 0$, $f \ge f_*$
everywhere, and $x_{k+1} = x_k - \nabla f(x_{j(k)}) / (L (1 + \tau))$ for every $k$, with
$k - \tau \le j(k) \le k$. Then:

1. $\eta = 1 / (L (1 + \tau))$ satisfies $\eta L + (\eta L \tau)^2 \le 1$;
2. $\frac{1}{n} \sum_{k < n} |\nabla f(x_k)|^2 \le 2 L (1 + \tau) (f(x_0) - f_*) / n$ for every
   $n \ge 1$ (for $n = 0$ both sides are $0$ in Lean).

The delay multiplies by $1 + \tau$ the bound $2 L (f(x_0) - f_*) / n$ of the step $1 / L$ with fresh
gradients.

Source: derived here, except that for $\tau = 0$, the step $1 / L$ of gradient descent, item 2 is
the sum over the steps of the sufficient decrease of a gradient step: S. Boyd and L. Vandenberghe,
*Convex Optimization*, Cambridge University Press, 2004, §9.3.1 (the bound
`f(x⁺) ≤ f(x) - ‖∇f(x)‖² / (2M)` for the step `1 / M`) (not read; unverified); cf. Y. Nesterov,
*Introductory Lectures on Convex Optimization*, Kluwer, 2004, Ch. 1 (the gradient method) (not read;
unverified). For $n = 1$ item 2 also follows from $|\nabla f(x)|^2 \le 2 L (f(x) - f_*)$: A. Khaled
and P. Richtárik, [*Better Theory for SGD in the Nonconvex
World*](https://arxiv.org/abs/2002.03329v3), §4.5, Lemma 1, eq. (14), and §10.1 (proof), where the
lower bound is the infimum (not read; unverified). -/
theorem average_norm_gradient_sq_le {f : E → ℝ} {L fLow : ℝ} {τ : ℕ} (hL : 0 < L)
    (hdiff : Differentiable ℝ f) (hsmooth : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hLow : ∀ y, fLow ≤ f y) (x : ℕ → E) (j : ℕ → ℕ) (hj : ∀ k, j k ≤ k ∧ k ≤ j k + τ)
    (hx : ∀ k, x (k + 1) = x k - (1 / (L * (1 + τ))) • gradient f (x (j k))) (n : ℕ) :
    1 / (L * (1 + τ)) * L + (1 / (L * (1 + τ)) * L * τ) ^ 2 ≤ 1 ∧
    (∑ k ∈ range n, ‖gradient f (x k)‖ ^ 2) / n ≤ 2 * L * (1 + τ) * (f (x 0) - fLow) / n := by
  have hτ : (0 : ℝ) < 1 + τ := by positivity
  have hcoef : 1 / (L * (1 + τ)) * L = 1 / (1 + τ) := by field_simp
  have hcond : 1 / (L * (1 + τ)) * L + (1 / (L * (1 + τ)) * L * τ) ^ 2 ≤ 1 := by
    rw [hcoef]
    have hfrac : 1 / (1 + (τ : ℝ)) + (1 / (1 + τ) * τ) ^ 2 =
        (1 + τ + (τ : ℝ) ^ 2) / (1 + τ) ^ 2 := by
      field_simp
    rw [hfrac, div_le_one (by positivity)]
    nlinarith [sq_nonneg (τ : ℝ)]
  have hη : 0 < 1 / (L * (1 + τ)) := by positivity
  have h := sum_norm_gradient_sq_le hL hdiff hsmooth hLow hη hcond x j hj hx n
  refine ⟨hcond, div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)⟩
  calc ∑ k ∈ range n, ‖gradient f (x k)‖ ^ 2 ≤ 2 * (f (x 0) - fLow) / (1 / (L * (1 + τ))) := h
    _ = 2 * L * (1 + τ) * (f (x 0) - fLow) := by field_simp

/-- **For $f(y) = L y^2 / 2$ on $\mathbb{R}$ with $L > 0$ and the constant delay $\tau$, the step
$\eta$ with $\eta L = 2 \sin(\pi / (4 \tau + 2))$ has, from the history $x_0, \dots, x_\tau$, the
run $x_k = \cos(k \pi / (2 \tau + 1))$, which satisfies $x_{k+1} = x_k - \eta f'(x_{k - \tau})$ for
every $k \ge \tau$ and has $|f'(x_k)| = L$ at every multiple $k$ of $2 \tau + 1$, and this step
satisfies $\eta L \le 2 / (1 + \tau)$.**

With $\theta = \pi / (2 \tau + 1)$, $\eta = 2 \sin(\theta / 2) / L$ and $x_k = \cos(k \theta)$:

1. $x_{k+1} = x_k - \eta f'(x_{k - \tau})$ for every $k \ge \tau$, where $f'(y) = L y$; the run
   starts from the history $x_0, \dots, x_\tau$;
2. $|f'(x_{m (2 \tau + 1)})| = L$ for every $m$;
3. $\eta L \le 2 / (1 + \tau)$, at most twice the value $\eta L = 1 / (1 + \tau)$, which satisfies
   the condition $\eta L + (\eta L \tau)^2 \le 1$ of the bounds for gradients at most $\tau$ steps
   old.

For $\tau = 0$ this is the step $\eta L = 2$ with $x_k = (-1)^k$.

Source: derived here. -/
theorem quadratic_oscillation {L : ℝ} (hL : 0 < L) (τ : ℕ) :
    let η := 2 * Real.sin (Real.pi / (4 * τ + 2)) / L
    let x : ℕ → ℝ := fun k => Real.cos (k * (Real.pi / (2 * τ + 1)))
    (∀ k, τ ≤ k → x (k + 1) = x k - η • gradient (fun y : ℝ => L * y ^ 2 / 2) (x (k - τ))) ∧
    (∀ m : ℕ, ‖gradient (fun y : ℝ => L * y ^ 2 / 2) (x (m * (2 * τ + 1)))‖ = L) ∧
    η * L ≤ 2 / (1 + τ) := by
  intro η x
  set θ := Real.pi / (2 * τ + 1) with hθ
  have hpos : (0 : ℝ) < 2 * τ + 1 := by positivity
  have hθhalf : Real.pi / (4 * τ + 2) = θ / 2 := by
    rw [hθ, div_div]
    ring_nf
  have hgrad : ∀ y : ℝ, gradient (fun y : ℝ => L * y ^ 2 / 2) y = L * y := fun y => by
    rw [gradient_eq_deriv']
    have : HasDerivAt (fun y : ℝ => L * y ^ 2 / 2) (L * y) y := by
      have := ((hasDerivAt_pow 2 y).const_mul L).div_const 2
      convert this using 1
      push_cast
      ring
    exact this.deriv
  have hηL : η * L = 2 * Real.sin (θ / 2) := by
    rw [← hθhalf]
    change 2 * Real.sin (Real.pi / (4 * τ + 2)) / L * L = _
    field_simp
  refine ⟨fun k hk => ?_, fun m => ?_, ?_⟩
  · rw [hgrad, smul_eq_mul]
    change Real.cos (((k + 1 : ℕ) : ℝ) * θ) =
      Real.cos ((k : ℝ) * θ) - η * (L * Real.cos (((k - τ : ℕ) : ℝ) * θ))
    have hcos := Real.cos_sub_cos (((k + 1 : ℕ) : ℝ) * θ) ((k : ℝ) * θ)
    have hshift : ((k - τ : ℕ) : ℝ) * θ + Real.pi / 2 =
        ((((k + 1 : ℕ) : ℝ) * θ + (k : ℝ) * θ) / 2) := by
      rw [Nat.cast_sub hk]
      push_cast
      have hπ : Real.pi = θ * (2 * τ + 1) := by rw [hθ]; field_simp
      rw [hπ]
      ring
    have hsin := Real.sin_add_pi_div_two (((k - τ : ℕ) : ℝ) * θ)
    rw [hshift] at hsin
    have hhalf : ((((k + 1 : ℕ) : ℝ) * θ - (k : ℝ) * θ) / 2) = θ / 2 := by push_cast; ring
    rw [hhalf, hsin] at hcos
    have : η * (L * Real.cos (((k - τ : ℕ) : ℝ) * θ)) =
        (η * L) * Real.cos (((k - τ : ℕ) : ℝ) * θ) := by ring
    rw [this, hηL]
    linarith
  · rw [hgrad]
    change ‖L * Real.cos (((m * (2 * τ + 1) : ℕ) : ℝ) * θ)‖ = L
    have : ((m * (2 * τ + 1) : ℕ) : ℝ) * θ = m * Real.pi := by
      rw [hθ]
      push_cast
      field_simp
    rw [this, Real.cos_nat_mul_pi, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      mul_one, abs_of_pos hL]
  · rw [hηL, ← hθhalf]
    rcases Nat.lt_or_ge τ 2 with hτ | hτ
    · interval_cases τ
      · norm_num
      · have : Real.pi / (4 * ((1 : ℕ) : ℝ) + 2) = Real.pi / 6 := by norm_num
        rw [this, Real.sin_pi_div_six]
        norm_num
    · have hx0 : 0 ≤ Real.pi / (4 * τ + 2) := by positivity
      have hle := Real.sin_le hx0
      have hτ2 : (2 : ℝ) ≤ τ := by exact_mod_cast hτ
      have hpi := Real.pi_lt_d2
      have hbound : Real.pi / (4 * τ + 2) ≤ 1 / (1 + τ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc 2 * Real.sin (Real.pi / (4 * τ + 2)) ≤ 2 * (1 / (1 + τ)) := by linarith
        _ = 2 / (1 + τ) := by ring

end MathlibExt.Analysis.Convex.GradientDescentWithOldGradients
