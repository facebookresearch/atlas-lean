/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.OnlineGradientDescent
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The Widrow–Hoff rule for online linear regression

In each round $t$ a learner holding a weight vector $w_t$ in a real inner product space receives an
input $x_t$, predicts $\hat y_t = \langle w_t, x_t\rangle$, then observes the outcome $y_t$ and
suffers the square loss $(\hat y_t - y_t)^2$. The Widrow–Hoff rule, also called least mean
squares, updates

  `w_{t+1} = w_t - η (⟪w_t, x_t⟫ - y_t) x_t`,

which is online gradient descent with step size `η` on the losses `w ↦ (⟪w, x_t⟫ - y_t)² / 2`, as
main's `ogdIter` with the identity projection.

If the inputs satisfy `‖x_t‖ ≤ X`, then for every `c > 0` with `η X² + c < 2` and every comparator
`u`, the cumulative loss of the rule is at most `1 / (c (2 - η X² - c))` times the cumulative loss
of `u` plus `‖w_0 - u‖² / (η (2 - η X² - c))`. With `η = 1 / X²` and `c = 1 / 2` this reads
`4 L(u) + 2 X² ‖w_0 - u‖²`. No bound on the outcomes, the predictions or the comparator is needed,
and the bound depends on the number of rounds only through the cumulative loss of the comparator: it
has no `√T` or `log T` term.

## Main statements

* `widrowHoff_loss_le`: the bound for every admissible `η` and `c`.
* `widrowHoff_loss_le_normalized`: the bound for the step size `1 / X²`.

## Relation to the regret of online gradient descent

Zinkevich's bound `ogd_regret` uses only the subgradient inequality of each loss. For the square
loss it gives the case `c = 1` of the bound here, and only for `η X² < 1`. The proof here keeps the
exact one-round identity
`‖w_t - u‖² - ‖w_{t+1} - u‖² = 2 η e_t (e_t - d_t) - η² e_t² ‖x_t‖²`, where `e_t` and `d_t` are
the errors of `w_t` and `u`, and bounds `2 e_t d_t ≤ c e_t² + d_t² / c`. This allows every step size
below `2 / X²`, including the normalized step `1 / X²`.

## References

* N. Cesa-Bianchi, P. M. Long and M. K. Warmuth, *Worst-Case Quadratic Loss Bounds for Prediction
  Using Linear Functions and Gradient Descent*, IEEE Transactions on Neural Networks, 1996 (not
  read; unverified).
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.WidrowHoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- One round of the rule: `w_{t+1} - u = (w_t - u) - (η e_t) x_t`. -/
private theorem ogdIter_succ_sub (x : ℕ → E) (y : ℕ → ℝ) (η : ℝ) (w₀ u : E) (t : ℕ) :
    ogdIter id (fun t w => (inner ℝ w (x t) - y t) • x t) η w₀ (t + 1) - u =
      (ogdIter id (fun t w => (inner ℝ w (x t) - y t) • x t) η w₀ t - u) -
        (η * (inner ℝ (ogdIter id (fun t w => (inner ℝ w (x t) - y t) • x t) η w₀ t) (x t) -
          y t)) • x t := by
  rw [ogdIter, id, smul_smul]
  abel

/- The one-round inequality: with `e` and `d` the errors of `w_t` and `u`,
`η (2 - η X² - c) e² - (η / c) d² ≤ ‖w_t - u‖² - ‖w_{t+1} - u‖²`. -/
private theorem step_le (x : ℕ → E) (y : ℕ → ℝ) {η X c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (w₀ u : E) (t : ℕ) (hx : ‖x t‖ ≤ X) :
    η * (2 - η * X ^ 2 - c) *
          (inner ℝ (ogdIter id (fun t w => (inner ℝ w (x t) - y t) • x t) η w₀ t) (x t) - y t) ^ 2 -
        η / c * (inner ℝ u (x t) - y t) ^ 2 ≤
      ‖ogdIter id (fun t w => (inner ℝ w (x t) - y t) • x t) η w₀ t - u‖ ^ 2 -
        ‖ogdIter id (fun t w => (inner ℝ w (x t) - y t) • x t) η w₀ (t + 1) - u‖ ^ 2 := by
  set w := ogdIter id (fun t w => (inner ℝ w (x t) - y t) • x t) η w₀ with hw
  set e := inner ℝ (w t) (x t) - y t with he
  set d := inner ℝ u (x t) - y t with hd
  have hin : inner ℝ (w t - u) (x t) = e - d := by
    rw [inner_sub_left, he, hd]
    ring
  have hx2 : ‖x t‖ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hstep : ‖w (t + 1) - u‖ ^ 2 =
      ‖w t - u‖ ^ 2 - 2 * (η * e * (e - d)) + (η * e) ^ 2 * ‖x t‖ ^ 2 := by
    rw [hw, ogdIter_succ_sub, ← hw, norm_sub_sq_real, real_inner_smul_right, hin, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hstep]
  have hb : (η * e) ^ 2 * ‖x t‖ ^ 2 ≤ (η * e) ^ 2 * X ^ 2 :=
    mul_le_mul_of_nonneg_left hx2 (sq_nonneg _)
  have hsq : 0 ≤ η / c * (c * e - d) ^ 2 := by positivity
  have hid : η / c * (c * e - d) ^ 2 = η * c * e ^ 2 - 2 * η * e * d + η / c * d ^ 2 := by
    field_simp
    ring
  nlinarith [hsq, hid, hb]

/-- **Loss bound for the Widrow–Hoff rule.** Let $E$ be a real inner product space, $T$ a number
of rounds, $x_0, \dots, x_{T-1} \in E$ inputs with $\|x_t\| \le X$, and $y_0, \dots, y_{T-1}$
real outcomes. Starting from $w_0 \in E$, the Widrow–Hoff rule with step size $\eta > 0$ predicts
$\hat y_t = \langle w_t, x_t \rangle$ and updates
$w_{t+1} = w_t - \eta\,(\hat y_t - y_t)\,x_t$. Let $c > 0$ with $\eta X^2 + c < 2$, and write
$\kappa = 2 - \eta X^2 - c > 0$. Then for every $u \in E$,

$$\sum_{t < T} (\hat y_t - y_t)^2 \le
  \frac{1}{c\,\kappa} \sum_{t < T} \bigl(\langle u, x_t \rangle - y_t\bigr)^2
  + \frac{\|w_0 - u\|^2}{\eta\,\kappa}.$$

Source: derived here. Background: N. Cesa-Bianchi, P. M. Long and M. K. Warmuth, *Worst-Case
Quadratic Loss Bounds for Prediction Using Linear Functions and Gradient Descent*, IEEE
Transactions on Neural Networks, 1996 (not read; unverified). -/
theorem widrowHoff_loss_le (x : ℕ → E) (y : ℕ → ℝ) {η X c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hηc : η * X ^ 2 + c < 2) (T : ℕ) (hx : ∀ t < T, ‖x t‖ ≤ X) (w₀ u : E) :
    ∑ t ∈ range T,
        (inner ℝ (ogdIter id (fun t w => (inner ℝ w (x t) - y t) • x t) η w₀ t) (x t) - y t) ^ 2 ≤
      (∑ t ∈ range T, (inner ℝ u (x t) - y t) ^ 2) / (c * (2 - η * X ^ 2 - c)) +
        ‖w₀ - u‖ ^ 2 / (η * (2 - η * X ^ 2 - c)) := by
  set w := ogdIter id (fun t w => (inner ℝ w (x t) - y t) • x t) η w₀ with hw
  set κ := 2 - η * X ^ 2 - c with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  set S := ∑ t ∈ range T, (inner ℝ (w t) (x t) - y t) ^ 2 with hS
  set L := ∑ t ∈ range T, (inner ℝ u (x t) - y t) ^ 2 with hL
  -- Sum the one-round inequalities and telescope.
  have hsum : η * κ * S - η / c * L ≤ ‖w 0 - u‖ ^ 2 - ‖w T - u‖ ^ 2 := by
    rw [hS, hL, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_range_sub' (fun t => ‖w t - u‖ ^ 2)]
    exact Finset.sum_le_sum fun t ht => by
      simpa [hw, hκ] using step_le x y hη hc w₀ u t (hx t (mem_range.1 ht))
  have hw0 : w 0 = w₀ := rfl
  rw [hw0] at hsum
  have hmain : η * κ * S ≤ η / c * L + ‖w₀ - u‖ ^ 2 := by
    nlinarith [sq_nonneg ‖w T - u‖]
  have hηκ : 0 < η * κ := mul_pos hη hκ0
  calc S ≤ (η / c * L + ‖w₀ - u‖ ^ 2) / (η * κ) := by
        rw [le_div_iff₀ hηκ]
        linarith
    _ = L / (c * κ) + ‖w₀ - u‖ ^ 2 / (η * κ) := by
        field_simp

/-- **Loss bound for the normalized Widrow–Hoff rule.** Let $E$ be a real inner product space, $T$
a number of rounds, $X > 0$, $x_0, \dots, x_{T-1} \in E$ inputs with $\|x_t\| \le X$, and
$y_0, \dots, y_{T-1}$ real outcomes. Starting from $w_0 \in E$, the Widrow–Hoff rule with step size
$1/X^2$ predicts $\hat y_t = \langle w_t, x_t \rangle$ and updates
$w_{t+1} = w_t - (\hat y_t - y_t)\,x_t / X^2$. Then for every $u \in E$,

$$\sum_{t < T} (\hat y_t - y_t)^2 \le
  4 \sum_{t < T} \bigl(\langle u, x_t \rangle - y_t\bigr)^2 + 2 X^2 \|w_0 - u\|^2.$$

Source: derived here. Background: N. Cesa-Bianchi, P. M. Long and M. K. Warmuth, *Worst-Case
Quadratic Loss Bounds for Prediction Using Linear Functions and Gradient Descent*, IEEE
Transactions on Neural Networks, 1996 (not read; unverified). -/
theorem widrowHoff_loss_le_normalized (x : ℕ → E) (y : ℕ → ℝ) {X : ℝ} (hX : 0 < X) (T : ℕ)
    (hx : ∀ t < T, ‖x t‖ ≤ X) (w₀ u : E) :
    ∑ t ∈ range T,
        (inner ℝ (ogdIter id (fun t w => (inner ℝ w (x t) - y t) • x t) (X ^ 2)⁻¹ w₀ t) (x t) -
          y t) ^ 2 ≤
      4 * ∑ t ∈ range T, (inner ℝ u (x t) - y t) ^ 2 + 2 * X ^ 2 * ‖w₀ - u‖ ^ 2 := by
  have hX2 : 0 < X ^ 2 := by positivity
  have h := widrowHoff_loss_le x y (η := (X ^ 2)⁻¹) (c := 1 / 2) (inv_pos.2 hX2) (by norm_num)
    (by rw [inv_mul_cancel₀ hX2.ne']; norm_num) T hx w₀ u
  have hκ : 2 - (X ^ 2)⁻¹ * X ^ 2 - 1 / 2 = 1 / 2 := by
    rw [inv_mul_cancel₀ hX2.ne']
    norm_num
  rw [hκ] at h
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

end Cslib.MachineLearning.WidrowHoff
