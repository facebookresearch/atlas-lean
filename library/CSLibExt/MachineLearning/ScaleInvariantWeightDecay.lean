/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weight decay on losses invariant under scaling

We study losses that do not change when the weights are multiplied by a positive number, as can
occur with idealized normalization. What does weight decay do to gradient descent on such a loss? It
is exactly a schedule of the step: with decoupled weight decay $\lambda$ and step $\eta$,
$\eta\lambda < 1$, the run from $w_0 \ne 0$ is $(1 - \eta\lambda)^t$ times plain gradient descent
with the steps $\eta(1 - \eta\lambda)^{-2t-1}$. Without weight decay the norm of the weights never
decreases from $w_0 \ne 0$, and for $c > 0$ and $w_0 \ne 0$, starting from $c w_0$ with the steps
$c^2\eta_t$ gives $c$ times the run from $w_0$ with the steps $\eta_t$. With weight decay, for
$\eta > 0$, $0 < \eta\lambda < 1$ and $w_0 \ne 0$, when the gradient at $w_t/\|w_t\|$ has the same
norm $G > 0$ at every step, the squared norm follows a scalar recursion, which converges at a
geometric rate.

Throughout, $E$ is a real Hilbert space and $f : E \to \mathbb{R}$ satisfies $f(cw) = f(w)$ for
every $c > 0$ and every $w$, with a gradient $G(w)$ at every $w \ne 0$. Gradient descent with the
steps $\eta_t$ is $w_{t+1} = w_t - \eta_t G(w_t)$, and with decoupled weight decay $\lambda$ and
step $\eta$ it is $w_{t+1} = (1 - \eta\lambda) w_t - \eta G(w_t)$.

* `scale_invariant_gradient`: $\langle G(w), w\rangle = 0$ and $G(cw) = c^{-1} G(w)$ for every
  $w \ne 0$ and $c > 0$.
* `norm_recursion`: for $a \ne 0$, real steps $\eta_t$ and $w_{t+1} = a w_t - \eta_t G(w_t)$ from
  $w_0 \ne 0$: $w_t \ne 0$ and
  $\|w_{t+1}\|^2 = a^2 \|w_t\|^2 + \eta_t^2 \|G(w_t/\|w_t\|)\|^2 / \|w_t\|^2$ for every $t$; and for
  $a = 1$, $\|w_t\|$ does not decrease.
* `step_absorbed_by_scale`: for $c > 0$, real steps $\eta_t$ and $w_0 \ne 0$, gradient descent from
  $c w_0$ with the steps $c^2 \eta_t$ is $c$ times gradient descent from $w_0$ with the steps
  $\eta_t$.
* `weight_decay_is_exponential_schedule`: for $\eta\lambda < 1$ and $w_0 \ne 0$, gradient descent
  with weight decay is $w_t = (1 - \eta\lambda)^t v_t$, where $v$ is gradient descent from $w_0$
  with the steps $\eta / (1 - \eta\lambda)^{2t+1}$.
* `norm_equilibrium`: for $0 < b < 1$, $c > 0$ and $r_{t+1} = b r_t + c / r_t$ from $r_0 > 0$, with
  $s = \sqrt{c/(1 - b)}$: $r_t > 0$,
  $\max(r_t/s, s/r_t) - 1 \le \max(b, 1 - b)^t (\max(r_0/s, s/r_0) - 1)$, $r_t \to s$ and
  $1/r_t \to 1/s$.

**Reading.** By the second theorem, for $0 < \eta\lambda < 1$, $\eta > 0$ and $w_0 \ne 0$, when the
gradient at $w_t/\|w_t\|$ has norm $G > 0$ at every step, the squared norm $r_t = \|w_t\|^2$ with
weight decay follows the last recursion with $b = (1 - \eta\lambda)^2$ and $c = \eta^2 G^2$. Its
limit is then $s = \eta G / \sqrt{\eta\lambda(2 - \eta\lambda)}$, and the effective step $\eta/r_t$
tends to $\sqrt{\eta\lambda(2 - \eta\lambda)}/G$. With $\eta = \lambda = 1/2$ and $G = 1$ the
recursion from $r_0 = 1$ has $r_t \to 2/\sqrt 7$ and $\eta/r_t \to \sqrt 7/4$.

## References

* T. van Laarhoven, *L2 regularization versus batch and weight normalization*, arXiv:1706.05350
  (2017).
* S. Arora, Z. Li and K. Lyu, *Theoretical analysis of auto rate-tuning by batch normalization*,
  International Conference on Learning Representations (2019).
* Z. Li and S. Arora, *An exponential learning rate schedule for deep learning*, International
  Conference on Learning Representations (2020).
* R. Wan, Z. Zhu, X. Zhang and J. Sun, *Spherical motion dynamics: learning dynamics of normalized
  neural network using SGD and weight decay*, Advances in Neural Information Processing Systems 34
  (2021).
-/

@[expose] public section

namespace Cslib.MachineLearning.ScaleInvariantWeightDecay

open Filter Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **At nonzero weights, the gradient of a loss invariant under positive scaling is orthogonal to
the weights and scales inversely under positive rescaling.** Let $E$ be a real Hilbert space and
$f : E \to \mathbb{R}$ with $f(cw) = f(w)$ for every $c > 0$ and every $w$, with a gradient $G(w)$
at every $w \ne 0$. Then for every $w \ne 0$:

1. $\langle G(w), w\rangle = 0$;
2. $G(cw) = c^{-1} G(w)$ for every $c > 0$.

Source: item 1 is Euler's identity for a function homogeneous of degree $0$. In substance, both
items are in S. Arora, Z. Li and K. Lyu, *Theoretical analysis of auto rate-tuning by batch
normalization*, International Conference on Learning Representations (2019), for the weights before
a normalization layer; written here for any loss on a real Hilbert space invariant under positive
scaling, and the proof is derived here. -/
theorem scale_invariant_gradient {f : E → ℝ} {G : E → E}
    (hf : ∀ c : ℝ, 0 < c → ∀ w, f (c • w) = f w) (hG : ∀ w, w ≠ 0 → HasGradientAt f (G w) w)
    {w : E} (hw : w ≠ 0) :
    inner ℝ (G w) w = 0 ∧ ∀ c : ℝ, 0 < c → G (c • w) = c⁻¹ • G w := by
  constructor
  · -- `t ↦ f (t • w)` is constant near `1`, and its derivative at `1` is `⟪G w, w⟫`
    have h1 : HasDerivAt (fun t : ℝ => t • w) w 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
    have h2 : HasFDerivAt f (toDual ℝ E (G w)) ((fun t : ℝ => t • w) 1) := by
      simpa using (hG w hw).hasFDerivAt
    have h3 := h2.comp_hasDerivAt (1 : ℝ) h1
    have h4 : HasDerivAt (f ∘ fun t : ℝ => t • w) 0 1 := by
      refine (hasDerivAt_const (1 : ℝ) (f w)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds one_pos] with t ht
      exact hf t ht w
    have := h3.unique h4
    simpa [toDual_apply_apply] using this
  · intro c hc
    have hcw : c • w ≠ 0 := smul_ne_zero hc.ne' hw
    have e : c⁻¹ • c • w = w := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    have h1 : HasFDerivAt (fun x : E => c⁻¹ • x) (c⁻¹ • ContinuousLinearMap.id ℝ E) (c • w) :=
      (ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul c⁻¹
    have h2 : HasFDerivAt f (toDual ℝ E (G w)) ((fun x : E => c⁻¹ • x) (c • w)) := by
      simpa only [e] using (hG w hw).hasFDerivAt
    have h3 := h2.comp (c • w) h1
    have hfun : (f ∘ fun x : E => c⁻¹ • x) = f := by
      funext x
      exact hf c⁻¹ (inv_pos.2 hc) x
    rw [hfun] at h3
    have h4 : HasGradientAt f (c⁻¹ • G w) (c • w) := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert h3 using 1
      ext v
      simp [toDual_apply_apply]
    exact (hG (c • w) hcw).unique h4

-- The squared norm of one step.
private lemma norm_step_sq {f : E → ℝ} {G : E → E} (hf : ∀ c : ℝ, 0 < c → ∀ w, f (c • w) = f w)
    (hG : ∀ w, w ≠ 0 → HasGradientAt f (G w) w) {w : E} (hw : w ≠ 0) (a s : ℝ) :
    ‖a • w - s • G w‖ ^ 2 = a ^ 2 * ‖w‖ ^ 2 + s ^ 2 * ‖G w‖ ^ 2 := by
  have h0 := (scale_invariant_gradient hf hG hw).1
  rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm, h0, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

-- The gradient at the point of norm one.
private lemma norm_gradient_unit {f : E → ℝ} {G : E → E}
    (hf : ∀ c : ℝ, 0 < c → ∀ w, f (c • w) = f w) (hG : ∀ w, w ≠ 0 → HasGradientAt f (G w) w)
    {w : E} (hw : w ≠ 0) : ‖G (‖w‖⁻¹ • w)‖ ^ 2 / ‖w‖ ^ 2 = ‖G w‖ ^ 2 := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [(scale_invariant_gradient hf hG hw).2 _ (inv_pos.2 hn), inv_inv, norm_smul, Real.norm_eq_abs,
    abs_of_pos hn]
  field_simp

/-- **Without weight decay, each step of gradient descent on a loss invariant under scaling adds
the squared length of the step to the squared norm of the weights, so that the norm never decreases;
with a factor $a \ne 0$ on the weights, the gradient part is added to $a^2 \|w_t\|^2$.** Let $E$ be
a real Hilbert space and $f : E \to \mathbb{R}$ with $f(cw) = f(w)$ for every $c > 0$ and every $w$,
with a gradient $G(w)$ at every $w \ne 0$. Let $a \ne 0$, let $\eta_t$ be real numbers and
$w_{t+1} = a w_t - \eta_t G(w_t)$ for every $t$, with $w_0 \ne 0$. Then:

1. $w_t \ne 0$ for every $t$;
2. $\|w_{t+1}\|^2 = a^2 \|w_t\|^2 + \eta_t^2 \|G(w_t/\|w_t\|)\|^2 / \|w_t\|^2$ for every $t$;
3. if $a = 1$, then $\|w_t\|$ does not decrease in $t$.

Source: in substance, item 2 for $a = 1$ and item 3 are in S. Arora, Z. Li and K. Lyu, *Theoretical
analysis of auto rate-tuning by batch normalization*, International Conference on Learning
Representations (2019), and the effective step $\eta_t / \|w_t\|^2$ that item 2 shows is in
T. van Laarhoven, *L2 regularization versus batch and weight normalization*, arXiv:1706.05350
(2017); written here with the factor $a$ of weight decay, and the proof is derived here. -/
theorem norm_recursion {f : E → ℝ} {G : E → E} (hf : ∀ c : ℝ, 0 < c → ∀ w, f (c • w) = f w)
    (hG : ∀ w, w ≠ 0 → HasGradientAt f (G w) w) {a : ℝ} (ha : a ≠ 0) (η : ℕ → ℝ) (w : ℕ → E)
    (hw0 : w 0 ≠ 0) (hw : ∀ t, w (t + 1) = a • w t - η t • G (w t)) :
    (∀ t, w t ≠ 0) ∧
      (∀ t, ‖w (t + 1)‖ ^ 2 =
        a ^ 2 * ‖w t‖ ^ 2 + η t ^ 2 * ‖G (‖w t‖⁻¹ • w t)‖ ^ 2 / ‖w t‖ ^ 2) ∧
      (a = 1 → Monotone fun t => ‖w t‖) := by
  have hne : ∀ t, w t ≠ 0 := by
    intro t
    induction t with
    | zero => exact hw0
    | succ t ih =>
      intro h0
      have h := norm_step_sq hf hG ih a (η t)
      rw [← hw, h0, norm_zero] at h
      have h1 : 0 < ‖w t‖ := norm_pos_iff.2 ih
      have h2 : 0 < a ^ 2 := by positivity
      nlinarith [sq_nonneg (η t), sq_nonneg ‖G (w t)‖, mul_pos h2 (pow_pos h1 2)]
  have hrec : ∀ t, ‖w (t + 1)‖ ^ 2 =
      a ^ 2 * ‖w t‖ ^ 2 + η t ^ 2 * ‖G (‖w t‖⁻¹ • w t)‖ ^ 2 / ‖w t‖ ^ 2 := by
    intro t
    rw [hw, norm_step_sq hf hG (hne t), mul_div_assoc, norm_gradient_unit hf hG (hne t)]
  refine ⟨hne, hrec, fun ha1 => monotone_nat_of_le_succ fun t => ?_⟩
  have h := hrec t
  rw [ha1, one_pow, one_mul] at h
  have h3 : 0 ≤ η t ^ 2 * ‖G (‖w t‖⁻¹ • w t)‖ ^ 2 / ‖w t‖ ^ 2 := by positivity
  nlinarith [norm_nonneg (w t), norm_nonneg (w (t + 1))]

/-- **On a loss invariant under positive scaling, for $c > 0$ and $w_0 \ne 0$, starting from $c w_0$
with the steps $c^2\eta_t$ gives $c$ times the run from $w_0$ with the steps $\eta_t$.** Let $E$ be
a real Hilbert space and $f : E \to \mathbb{R}$ with $f(cw) = f(w)$ for every $c > 0$ and every $w$,
with a gradient $G(w)$ at every $w \ne 0$. Let $c > 0$, let $\eta_t$ be real numbers,
$w_{t+1} = w_t - \eta_t G(w_t)$ for every $t$ with $w_0 \ne 0$, and
$v_{t+1} = v_t - c^2 \eta_t G(v_t)$ for every $t$ with $v_0 = c w_0$. Then $v_t = c w_t$ for every
$t$.

Source: in substance, T. van Laarhoven, *L2 regularization versus batch and weight normalization*,
arXiv:1706.05350 (2017), where the step and the squared norm of the weights enter through their
ratio; the statement for runs and its proof are derived here. -/
theorem step_absorbed_by_scale {f : E → ℝ} {G : E → E}
    (hf : ∀ c : ℝ, 0 < c → ∀ w, f (c • w) = f w) (hG : ∀ w, w ≠ 0 → HasGradientAt f (G w) w)
    {c : ℝ} (hc : 0 < c) (η : ℕ → ℝ) (w v : ℕ → E) (hw0 : w 0 ≠ 0)
    (hw : ∀ t, w (t + 1) = w t - η t • G (w t)) (hv0 : v 0 = c • w 0)
    (hv : ∀ t, v (t + 1) = v t - (c ^ 2 * η t) • G (v t)) :
    ∀ t, v t = c • w t := by
  have hne := (norm_recursion hf hG one_ne_zero η w hw0 (fun t => by rw [hw, one_smul])).1
  intro t
  induction t with
  | zero => exact hv0
  | succ t ih =>
    rw [hv, ih, (scale_invariant_gradient hf hG (hne t)).2 c hc, smul_smul, hw, smul_sub,
      smul_smul]
    congr 2
    field_simp

/-- **On a loss invariant under positive scaling, for $\eta\lambda < 1$ and $w_0 \ne 0$, gradient
descent with decoupled weight decay is $(1 - \eta\lambda)^t$ times plain gradient descent with the
steps $\eta(1 - \eta\lambda)^{-2t-1}$.** Let $E$ be a real Hilbert space and $f : E \to \mathbb{R}$
with $f(cw) = f(w)$ for every $c > 0$ and every $w$, with a gradient $G(w)$ at every $w \ne 0$. Let
$\eta$ and $\lambda$ be real numbers with $\eta\lambda < 1$, let
$w_{t+1} = (1 - \eta\lambda) w_t - \eta G(w_t)$ for every $t$ with $w_0 \ne 0$, and
$v_{t+1} = v_t - \eta (1 - \eta\lambda)^{-(2t+1)} G(v_t)$ for every $t$ with $v_0 = w_0$. Then
$w_t = (1 - \eta\lambda)^t v_t$ for every $t$.

Source: in substance, Z. Li and S. Arora, *An exponential learning rate schedule for deep learning*,
International Conference on Learning Representations (2020), for gradient descent with momentum,
where the steps are $\eta(1 - \eta\lambda)^{-2t-1}$ when the momentum is $0$; the form written here,
for runs on a real Hilbert space, and its proof are derived here. -/
theorem weight_decay_is_exponential_schedule {f : E → ℝ} {G : E → E}
    (hf : ∀ c : ℝ, 0 < c → ∀ w, f (c • w) = f w) (hG : ∀ w, w ≠ 0 → HasGradientAt f (G w) w)
    {η lam : ℝ} (hηlam : η * lam < 1) (w v : ℕ → E) (hw0 : w 0 ≠ 0)
    (hw : ∀ t, w (t + 1) = (1 - η * lam) • w t - η • G (w t)) (hv0 : v 0 = w 0)
    (hv : ∀ t, v (t + 1) = v t - (η / (1 - η * lam) ^ (2 * t + 1)) • G (v t)) :
    ∀ t, w t = (1 - η * lam) ^ t • v t := by
  have ha : 0 < 1 - η * lam := by linarith
  have hne := (norm_recursion hf hG one_ne_zero _ v (hv0 ▸ hw0) (fun t => by rw [hv, one_smul])).1
  intro t
  induction t with
  | zero => simp [hv0]
  | succ t ih =>
    have hat : 0 < (1 - η * lam) ^ t := pow_pos ha t
    rw [hw, ih, (scale_invariant_gradient hf hG (hne t)).2 _ hat, smul_smul, smul_smul, hv,
      smul_sub, smul_smul]
    congr 2
    · ring
    · field_simp
      ring

/-! ### The scalar recursion of the squared norm -/

-- The contraction, with `z = 1/x`, `y = b x + (1 - b) z` and `v = 1/y`.
private lemma contract_aux {b x z y v : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hx : 0 < x) (hz : 0 < z)
    (hxz : x * z = 1) (hy' : y = b * x + (1 - b) * z) (hy : 0 < y) (hv : 0 < v) (hyv : y * v = 1) :
    max y v - 1 ≤ max b (1 - b) * (max x z - 1) := by
  have hρb : b ≤ max b (1 - b) := le_max_left _ _
  have hρc : 1 - b ≤ max b (1 - b) := le_max_right _ _
  rcases le_or_gt 1 x with hx1 | hx1
  · have hz1 : z ≤ 1 := by nlinarith
    rw [max_eq_left (by linarith : z ≤ x)]
    have hρ : b * (x - 1) ≤ max b (1 - b) * (x - 1) := by nlinarith
    have hρ' : (1 - b) * (x - 1) ≤ max b (1 - b) * (x - 1) := by nlinarith
    rcases le_or_gt 1 y with hy1 | hy1
    · rw [max_eq_left (by nlinarith : v ≤ y)]
      -- `y - 1 ≤ b (x - 1)`
      nlinarith
    · rw [max_eq_right (by nlinarith : y ≤ v)]
      -- `1/y - 1 ≤ x (1 - y) ≤ (1 - b)(x - 1)`
      have hxy' : x * y = b * x ^ 2 + (1 - b) := by
        rw [hy']
        linear_combination (1 - b) * hxz
      have hxy : 1 ≤ x * y := by
        have : 0 ≤ b * (x ^ 2 - 1) := mul_nonneg hb0.le (by nlinarith)
        linarith
      have hvx : v ≤ x := by
        have e : v * (x * y) = x := by linear_combination x * hyv
        nlinarith
      have h1 : v - 1 ≤ x * (1 - y) := by
        have e : v - 1 = v * (1 - y) := by linear_combination hyv
        rw [e]
        exact mul_le_mul_of_nonneg_right hvx (by linarith)
      have hbx : 0 ≤ b * x * (x - 1) := mul_nonneg (mul_nonneg hb0.le hx.le) (by linarith)
      nlinarith
  · have hz1 : 1 < z := by nlinarith
    rw [max_eq_right (by linarith : x ≤ z)]
    have hρ : b * (z - 1) ≤ max b (1 - b) * (z - 1) := by nlinarith
    have hρ' : (1 - b) * (z - 1) ≤ max b (1 - b) * (z - 1) := by nlinarith
    rcases le_or_gt 1 y with hy1 | hy1
    · rw [max_eq_left (by nlinarith : v ≤ y)]
      -- `y - 1 ≤ (1 - b)(1/x - 1)`
      nlinarith
    · rw [max_eq_right (by nlinarith : y ≤ v)]
      -- `1/y - 1 ≤ z (1 - y) ≤ b (z - 1)`
      have hxy : x ≤ y := by
        have : 0 ≤ (1 - b) * (z - x) := mul_nonneg (by linarith) (by linarith)
        rw [hy']
        nlinarith
      have hvz : v ≤ z := by
        have e : z - v = z * v * (y - x) := by linear_combination (-z) * hyv + v * hxz
        have : 0 ≤ z * v * (y - x) := mul_nonneg (mul_nonneg hz.le hv.le) (by linarith)
        linarith
      have h1 : v - 1 ≤ z * (1 - y) := by
        have e : v - 1 = v * (1 - y) := by linear_combination hyv
        rw [e]
        exact mul_le_mul_of_nonneg_right hvz (by linarith)
      have hzy : z * y = b + (1 - b) * z ^ 2 := by linear_combination z * hy' + b * hxz
      have hbz : 0 ≤ (1 - b) * z * (z - 1) := mul_nonneg (mul_nonneg (by linarith) hz.le)
        (by linarith)
      nlinarith

-- One step of `x ↦ b x + (1 - b)/x` contracts `max(x, 1/x) - 1` by `max(b, 1 - b)`.
private lemma contract {b x : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hx : 0 < x) :
    max (b * x + (1 - b) / x) (b * x + (1 - b) / x)⁻¹ - 1 ≤
      max b (1 - b) * (max x x⁻¹ - 1) := by
  have hy : 0 < b * x + (1 - b) / x := by
    have : 0 < (1 - b) / x := div_pos (by linarith) hx
    positivity
  exact contract_aux hb0 hb1 hx (inv_pos.2 hx) (mul_inv_cancel₀ hx.ne') (by rw [div_eq_mul_inv]) hy
    (inv_pos.2 hy) (mul_inv_cancel₀ hy.ne')

-- The distance to `1` is at most `max(x, 1/x) - 1`.
private lemma abs_sub_one_le {x : ℝ} (hx : 0 < x) : |x - 1| ≤ max x x⁻¹ - 1 := by
  have hz : 0 < x⁻¹ := inv_pos.2 hx
  have hxz : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  rw [abs_le]
  constructor
  · have : x⁻¹ ≤ max x x⁻¹ := le_max_right _ _
    nlinarith [sq_nonneg (x - 1)]
  · have : x ≤ max x x⁻¹ := le_max_left _ _
    linarith

/-- **For $0 < b < 1$, $c > 0$ and $r_0 > 0$, the recursion $r_{t+1} = b r_t + c/r_t$ converges at a
geometric rate to $\sqrt{c/(1 - b)}$.** Let $0 < b < 1$, $c > 0$ and $r_{t+1} = b r_t + c / r_t$ for
every $t$, with $r_0 > 0$, and let $s = \sqrt{c/(1 - b)}$. Then:

1. $r_t > 0$ for every $t$;
2. $\max(r_t/s, s/r_t) - 1 \le \max(b, 1 - b)^t (\max(r_0/s, s/r_0) - 1)$ for every $t$;
3. $r_t \to s$ and $1/r_t \to 1/s$ as $t \to \infty$.

By the theorem on the norm, this is the recursion of $\|w_t\|^2$ for gradient descent with weight
decay, with $b = (1 - \eta\lambda)^2$ and $c = \eta^2 G^2$, when the gradient at $w_t/\|w_t\|$ has
norm $G$ at every step.

Source: in substance, the equilibrium of the norm of the weights under weight decay is discussed in
T. van Laarhoven, *L2 regularization versus batch and weight normalization*, arXiv:1706.05350
(2017), and its value and the approach to it at a linear rate, for gradients of constant norm on the
unit sphere, are in R. Wan, Z. Zhu, X. Zhang and J. Sun, *Spherical motion dynamics: learning
dynamics of normalized neural network using SGD and weight decay*, Advances in Neural Information
Processing Systems 34 (2021); the form of the scalar recursion and the rate $\max(b, 1 - b)^t$ are
derived here, with their proofs. -/
theorem norm_equilibrium {b c : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hc : 0 < c) (r : ℕ → ℝ)
    (hr0 : 0 < r 0) (hr : ∀ t, r (t + 1) = b * r t + c / r t) :
    let s := √(c / (1 - b))
    (∀ t, 0 < r t) ∧
      (∀ t, max (r t / s) (s / r t) - 1 ≤ max b (1 - b) ^ t * (max (r 0 / s) (s / r 0) - 1)) ∧
      Tendsto r atTop (𝓝 s) ∧ Tendsto (fun t => (r t)⁻¹) atTop (𝓝 s⁻¹) := by
  intro s
  have hs2 : s ^ 2 = c / (1 - b) := Real.sq_sqrt (div_pos hc (by linarith)).le
  have hs : 0 < s := Real.sqrt_pos.2 (div_pos hc (by linarith))
  have hpos : ∀ t, 0 < r t := by
    intro t
    induction t with
    | zero => exact hr0
    | succ t ih => rw [hr]; positivity
  -- the normalized run `x_t = r_t / s` follows `x ↦ b x + (1 - b)/x`
  have hx : ∀ t, r (t + 1) / s = b * (r t / s) + (1 - b) / (r t / s) := by
    intro t
    have hc' : c = (1 - b) * s ^ 2 := by rw [hs2]; field_simp
    rw [hr, hc']
    have := hpos t
    field_simp
  have hinv : ∀ t, s / r t = (r t / s)⁻¹ := fun t => by rw [inv_div]
  have hρ0 : 0 ≤ max b (1 - b) := le_max_of_le_left hb0.le
  have hgeo : ∀ t, max (r t / s) (s / r t) - 1 ≤
      max b (1 - b) ^ t * (max (r 0 / s) (s / r 0) - 1) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h := contract hb0 hb1 (div_pos (hpos t) hs)
      rw [← hx t] at h
      rw [hinv, hinv] at ih ⊢
      calc max (r (t + 1) / s) (r (t + 1) / s)⁻¹ - 1
          ≤ max b (1 - b) * (max (r t / s) (r t / s)⁻¹ - 1) := h
        _ ≤ max b (1 - b) * (max b (1 - b) ^ t * (max (r 0 / s) (r 0 / s)⁻¹ - 1)) := by gcongr
        _ = max b (1 - b) ^ (t + 1) * (max (r 0 / s) (r 0 / s)⁻¹ - 1) := by ring
  have hρ1 : max b (1 - b) < 1 := max_lt hb1 (by linarith)
  have hlim0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const
    (max (r 0 / s) (s / r 0) - 1)
  rw [zero_mul] at hlim0
  have hx1 : Tendsto (fun t => r t / s - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) hlim0
    rw [Real.norm_eq_abs]
    have := abs_sub_one_le (div_pos (hpos t) hs)
    rw [← hinv] at this
    linarith [hgeo t]
  have hr' : Tendsto r atTop (𝓝 s) := by
    have := (hx1.const_add 1).const_mul s
    simp only [add_sub_cancel, add_zero, mul_one] at this
    refine this.congr fun t => ?_
    field_simp
  exact ⟨hpos, hgeo, hr', hr'.inv₀ hs.ne'⟩

end Cslib.MachineLearning.ScaleInvariantWeightDecay
