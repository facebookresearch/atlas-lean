/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.SoftmaxBanditGradients
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MathlibExt.Analysis.SpecialFunctions.SigmoidRatio

/-!
# How many steps undo the collapse of a policy on two answers

A policy trained with rewards often puts almost all its probability on one answer. A bonus is then
added to bring the other answers back. How long does this take, and does the choice of the bonus
matter?

With two answers and logits $H(0), H(1)$, the softmax policy gives the first answer the
probability $\sigma(\theta)$, where $\theta = H(0) - H(1)$ and $\sigma(x) = 1/(1 + e^{-x})$.
Exact gradient ascent with step $\eta > 0$ on the logits is applied to one of two bonuses of
weight $\alpha > 0$: the entropy of the policy, or minus the relative entropy from the uniform law
$u$ to the policy, $-\mathrm{KL}(u \,\|\, \pi)$.

* `hasFDerivAt_uniformKL`: for $n \ge 1$ answers, the gradient of $-\alpha\, \mathrm{KL}(u \,\|\,
  \pi_H)$ in the logits is $\alpha (1/n - \pi_H(a))$.
* `two_answers`: with two answers, both bonuses and the updated logit difference depend on the
  logits only through $\theta$. The new difference is $\theta -
  2\eta\alpha\,\theta\,\sigma(\theta)(1 - \sigma(\theta))$ for the entropy and $\theta -
  2\eta\alpha(\sigma(\theta) - 1/2)$ for minus the relative entropy.
* `entropy_slow`: for the entropy and $\theta_0 \ge 1$, lowering $\theta$ by $1$ takes at least
  $e^{\theta_0 - 1} / (2\eta\alpha\theta_0)$ steps, that is $(1 - \varepsilon) /
  (2e\,\eta\alpha\,\varepsilon \log((1 - \varepsilon)/\varepsilon))$ steps with $\varepsilon = 1 -
  \sigma(\theta_0)$ the probability of the second answer; and $\theta$ stays nonnegative when
  $\eta\alpha \le 2$.
* `kl_fast`: for the relative entropy, $\theta \le 1$ is reached from any $\theta_0$ within $\lceil
  (\theta_0 - 1) / (2\eta\alpha(\sigma(1) - 1/2)) \rceil$ steps, where $\lceil x \rceil$ is the
  least natural number at least $x$; if $\eta\alpha \le 2$ and $\theta_0 \ge 0$, then $\theta$ stays
  nonnegative and is in $[0, 1]$ after at most this number of steps.

## Implementation notes

The gradient of the entropy bonus is the gradient of the entropy-regularized softmax objective
with zero rewards. Each gradient step on the logits changes their difference by a function of
the difference alone, so the iterates of the logits and the iterates of the difference are
related by induction.

## References

* J. Mei, C. Xiao, C. Szepesvári and D. Schuurmans, *On the Global Convergence Rates of Softmax
  Policy Gradient Methods*, ICML 2020 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.ReturnFromCollapse

open Real Finset

variable {ι : Type*} [Fintype ι]

/-- **Relative entropy from the uniform law to a softmax policy.** Let $A$ be a finite set of $n$
answers and, for logits $H : A \to \mathbb{R}$, let $\pi_H(a) = e^{H(a)} / \sum_b e^{H(b)}$ be the
softmax policy. The number is $\mathrm{KL}(u \,\|\, \pi_H) = \sum_a \frac{1}{n} \log
\frac{1/n}{\pi_H(a)}$, where $u$ is the uniform law on $A$; it is $0$ when $A$ is empty.

Source: introduced here as notation. -/
noncomputable def uniformKL (H : ι → ℝ) : ℝ :=
  ∑ a, (Fintype.card ι : ℝ)⁻¹ * log ((Fintype.card ι : ℝ)⁻¹ / softmax H a)

/-- **Gradient of minus a multiple of the relative entropy from the uniform law.** Let $A$ be a
finite set of $n$ answers and, for logits $H : A \to \mathbb{R}$, let $\pi_H(a) = e^{H(a)} / \sum_b
e^{H(b)}$ be the softmax policy. For a real number $\alpha$ and an answer $a$, the number is $\alpha
(1/n - \pi_H(a))$, with $1/0 = 0$.

Source: introduced here as notation. -/
noncomputable def klGradient (α : ℝ) (H : ι → ℝ) (a : ι) : ℝ :=
  α * ((Fintype.card ι : ℝ)⁻¹ - softmax H a)

/-- **A gradient-ascent step on the logits for an entropy bonus.** Let $A$ be a finite set of $n$
answers and, for logits $H : A \to \mathbb{R}$, let $\pi_H(a) = e^{H(a)} / \sum_b e^{H(b)}$ be the
softmax policy. For real numbers $\eta$ and $\alpha$, the new logits are $H(a) + \eta\, \pi_H(a)
\bigl(-\alpha \log \pi_H(a) - \alpha\, h(\pi_H)\bigr)$, where $h(\pi_H) = -\sum_b \pi_H(b) \log
\pi_H(b)$ is the entropy: the step of size $\eta$ along the gradient of $\alpha\, h(\pi_H)$ in the
logits.

Source: introduced here as notation. -/
noncomputable def entropyAscent (η α : ℝ) (H : ι → ℝ) : ι → ℝ :=
  fun a => H a + η * SoftmaxBandit.gradient α 0 H a

/-- **A gradient-ascent step on the logits for minus a multiple of the relative entropy from the
uniform law.** Let $A$ be a finite set of $n$ answers and, for logits $H : A \to \mathbb{R}$, let
$\pi_H(a) = e^{H(a)} / \sum_b e^{H(b)}$ be the softmax policy. For real numbers $\eta$ and $\alpha$,
the new logits are $H(a) + \eta \alpha (1/n - \pi_H(a))$, with $1/0 = 0$.

Source: introduced here as notation. -/
noncomputable def klAscent (η α : ℝ) (H : ι → ℝ) : ι → ℝ :=
  fun a => H a + η * klGradient α H a

/-- **Step of the entropy bonus on the difference of two logits.** Let $\sigma(x) = 1/(1 + e^{-x})$.
For real numbers $\eta$, $\alpha$ and $\theta$, $s_E(\theta) = \theta -
2\eta\alpha\,\theta\,\sigma(\theta)(1 - \sigma(\theta))$.

Source: introduced here as notation. -/
noncomputable def entropyStep (η α θ : ℝ) : ℝ :=
  θ - 2 * η * α * θ * sigmoid θ * (1 - sigmoid θ)

/-- **Step of the relative entropy from the uniform law on the difference of two logits.** Let
$\sigma(x) = 1/(1 + e^{-x})$. For real numbers $\eta$, $\alpha$ and $\theta$, $s_K(\theta) =
\theta - 2\eta\alpha(\sigma(\theta) - 1/2)$.

Source: introduced here as notation. -/
noncomputable def klStep (η α θ : ℝ) : ℝ :=
  θ - 2 * η * α * (sigmoid θ - 1 / 2)

/-! ### The gradient of the relative entropy from the uniform law -/

/-- **The gradient in the logits of $-\alpha$ times the relative entropy from the uniform law to a
softmax policy on $n \ge 1$ answers is $\alpha(1/n - \pi_H(a))$.** Let $A$ be a finite nonempty set
of $n$ answers and $\alpha$ a real number. For logits $H : A \to \mathbb{R}$ let $\pi_H(a) =
e^{H(a)} / \sum_b e^{H(b)}$ be the softmax policy and $\mathrm{KL}(u \,\|\, \pi_H) = \sum_a
\frac{1}{n} \log \frac{1/n}{\pi_H(a)}$ the relative entropy from the uniform law $u$. Then $H
\mapsto -\alpha\, \mathrm{KL}(u \,\|\, \pi_H)$ is differentiable at every $H$, with partial
derivatives

$$\frac{\partial}{\partial H(a)} \bigl(-\alpha\, \mathrm{KL}(u \,\|\, \pi_H)\bigr) =
  \alpha \Bigl(\frac{1}{n} - \pi_H(a)\Bigr).$$

Source: derived here. -/
theorem hasFDerivAt_uniformKL [Nonempty ι] (α : ℝ) (H : ι → ℝ) :
    HasFDerivAt (fun H => -α * uniformKL H) (dotL (klGradient α H)) H := by
  set c : ℝ := (Fintype.card ι : ℝ)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hcsum : ∑ _a : ι, c = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, hc, mul_inv_cancel₀]
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hfun : (fun H : ι → ℝ => -α * uniformKL H) = fun H =>
      -α * ∑ _a : ι, c * log c + α * c * ∑ a, H a - α * logSumExp H := by
    funext H
    simp only [uniformKL, ← hc]
    have h : ∀ a, c * log (c / softmax H a) = c * log c - c * H a + c * logSumExp H := fun a => by
      rw [log_div hc0 (softmax_pos H a).ne', log_softmax]
      ring
    simp only [h, sum_add_distrib, sum_sub_distrib, ← sum_mul, hcsum, ← mul_sum]
    ring
  rw [hfun]
  have hlin : HasFDerivAt (fun H : ι → ℝ => ∑ a, H a)
      (∑ a, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a) H :=
    HasFDerivAt.fun_sum fun a _ => hasFDerivAt_apply a H
  have h := ((hasFDerivAt_const (-α * ∑ _a : ι, c * log c) H).add
    (hlin.const_mul (α * c))).sub ((hasFDerivAt_logSumExp H).const_mul α)
  refine h.congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, dotL_apply, dotProduct, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, klGradient, zero_add]
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  ring

/-! ### Two answers -/

-- The probability of the second of two answers is one minus the logistic function of the difference
-- of the two logits.
private lemma softmax_one (H : Fin 2 → ℝ) : softmax H 1 = 1 - sigmoid (H 0 - H 1) := by
  have hH : ![H 0, H 1] = H := by
    ext i
    fin_cases i <;> rfl
  have h := softmax_pair (H 0) (H 1)
  rwa [hH, ← neg_sub, sigmoid_neg] at h

-- The probability of the first of two answers.
private lemma softmax_zero (H : Fin 2 → ℝ) : softmax H 0 = sigmoid (H 0 - H 1) := by
  have h := sum_softmax H
  rw [Fin.sum_univ_two, softmax_one] at h
  linarith

-- The log odds of the logistic function.
private lemma log_sigmoid_sub_log (x : ℝ) : log (sigmoid x) - log (1 - sigmoid x) = x := by
  rw [← log_div (sigmoid_pos x).ne' (sub_ne_zero.2 (sigmoid_lt_one x).ne'), ← sigmoid_neg,
    sigmoid_div_sigmoid_neg, log_exp]

/-- **With two answers and real step size $\eta$ and weight $\alpha$, both bonuses and the updated
logit difference depend on the logits only through their difference $\theta$.** Let $\eta$ and
$\alpha$ be real numbers, $H$ logits on two answers $0$ and $1$, $\theta = H(0) - H(1)$, $\pi_H(a) =
e^{H(a)} / (e^{H(0)} + e^{H(1)})$ the softmax policy, $\sigma(x) = 1/(1 + e^{-x})$ the logistic
function and $h(p) = -p \log p - (1 - p) \log(1 - p)$ the binary entropy. The entropy bonus is
$E(H) = -\alpha \sum_a \pi_H(a) \log \pi_H(a)$, with gradient $g_E(H)(a) = \pi_H(a)(-\alpha \log
\pi_H(a) - E(H))$, and the second bonus is $-\alpha\, \mathrm{KL}(u \,\|\, \pi_H) = -\alpha \sum_a
\frac12 \log \frac{1/2}{\pi_H(a)}$, with gradient $g_K(H)(a) = \alpha(1/2 - \pi_H(a))$. Gradient
ascent with step $\eta$ maps $H$ to $H + \eta g_E(H)$, respectively $H + \eta g_K(H)$, and the steps
on the difference are

$$s_E(\theta) = \theta - 2\eta\alpha\,\theta\,\sigma(\theta)(1 - \sigma(\theta)), \qquad
  s_K(\theta) = \theta - 2\eta\alpha\Bigl(\sigma(\theta) - \frac12\Bigr).$$

Then:

1. $\pi_H(0) = \sigma(\theta)$;
2. $E(H) = \alpha\, h(\sigma(\theta))$;
3. $-\alpha\, \mathrm{KL}(u \,\|\, \pi_H) = \alpha\bigl((\log \sigma(\theta) + \log(1 -
   \sigma(\theta)))/2 + \log 2\bigr)$;
4. $x \mapsto h(\sigma(x))$ has derivative $-x \sigma(x)(1 - \sigma(x))$ at every real $x$;
5. $x \mapsto (\log \sigma(x) + \log(1 - \sigma(x)))/2$ has derivative $1/2 - \sigma(x)$ at every
   real $x$;
6. for every $t$, the difference of the two logits after $t$ steps of gradient ascent on $E$ is
   $s_E^t(\theta)$, and after $t$ steps on the second bonus it is $s_K^t(\theta)$.

Source: Item 1 is the standard two-answer softmax identity. Derived here: the reductions in items
2–6. -/
theorem two_answers (η α : ℝ) (H : Fin 2 → ℝ) :
    softmax H 0 = sigmoid (H 0 - H 1) ∧
    SoftmaxBandit.objective α 0 H = α * binEntropy (sigmoid (H 0 - H 1)) ∧
    -α * uniformKL H = α * ((log (sigmoid (H 0 - H 1)) +
      log (1 - sigmoid (H 0 - H 1))) / 2 + log 2) ∧
    (∀ x : ℝ, HasDerivAt (fun x => binEntropy (sigmoid x))
      (-(x * sigmoid x * (1 - sigmoid x))) x) ∧
    (∀ x : ℝ, HasDerivAt (fun x => (log (sigmoid x) + log (1 - sigmoid x)) / 2)
      (1 / 2 - sigmoid x) x) ∧
    ∀ t : ℕ, (entropyAscent η α)^[t] H 0 - (entropyAscent η α)^[t] H 1 =
        (entropyStep η α)^[t] (H 0 - H 1) ∧
      (klAscent η α)^[t] H 0 - (klAscent η α)^[t] H 1 = (klStep η α)^[t] (H 0 - H 1) := by
  have hobj : ∀ H : Fin 2 → ℝ,
      SoftmaxBandit.objective α 0 H = α * binEntropy (sigmoid (H 0 - H 1)) := fun H => by
    simp only [SoftmaxBandit.objective, SoftmaxBandit.regularizedValue, Fin.sum_univ_two,
      softmax_zero, softmax_one, Pi.zero_apply, mul_zero, add_zero, zero_sub,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
    ring
  have hσ0 : ∀ x, sigmoid x ≠ 0 := fun x => (sigmoid_pos x).ne'
  have hσ1 : ∀ x, 1 - sigmoid x ≠ 0 := fun x => sub_ne_zero.2 (sigmoid_lt_one x).ne'
  refine ⟨softmax_zero H, hobj H, ?_, fun x => ?_, fun x => ?_, fun t => ⟨?_, ?_⟩⟩
  · simp only [uniformKL, Fin.sum_univ_two, softmax_zero, softmax_one, Fintype.card_fin]
    rw [log_div (by norm_num) (hσ0 _), log_div (by norm_num) (hσ1 _), log_inv]
    push_cast
    ring
  · have h := (hasDerivAt_binEntropy (hσ0 x) (fun h => hσ1 x (by rw [h]; ring))).comp x
      (hasDerivAt_sigmoid x)
    refine h.congr_deriv ?_
    have := log_sigmoid_sub_log x
    linear_combination (-(sigmoid x * (1 - sigmoid x))) * this
  · have h1 := (hasDerivAt_sigmoid x).log (hσ0 x)
    have h2 := ((hasDerivAt_sigmoid x).const_sub 1).log (hσ1 x)
    refine ((h1.add h2).div_const 2).congr_deriv ?_
    rw [mul_div_cancel_left₀ _ (hσ0 x), neg_div, mul_div_cancel_right₀ _ (hσ1 x)]
    ring
  · have hstep : Function.Semiconj (fun H : Fin 2 → ℝ => H 0 - H 1) (entropyAscent η α)
        (entropyStep η α) := fun H => by
      have hθ := log_sigmoid_sub_log (H 0 - H 1)
      simp only [entropyAscent, entropyStep, SoftmaxBandit.gradient, softmax_zero, softmax_one,
        hobj, Pi.zero_apply, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
      linear_combination (-(2 * η * α * sigmoid (H 0 - H 1) * (1 - sigmoid (H 0 - H 1)))) * hθ
    exact hstep.iterate_right t H
  · have hstep : Function.Semiconj (fun H : Fin 2 → ℝ => H 0 - H 1) (klAscent η α)
        (klStep η α) := fun H => by
      simp only [klAscent, klStep, klGradient, softmax_zero, softmax_one]
      ring
    exact hstep.iterate_right t H

/-! ### The entropy bonus is slow -/

-- The bounds of the entropy step from a fixed start `θ₀ ≥ 1`.
private lemma entropy_slow_of_one_le {η α θ₀ : ℝ} (hη : 0 < η) (hα : 0 < α) (hθ : 1 ≤ θ₀) :
    (∀ θ, θ₀ - 1 ≤ θ → θ ≤ θ₀ →
      0 ≤ θ - entropyStep η α θ ∧
      θ - entropyStep η α θ ≤ 2 * η * α * θ₀ * exp (-(θ₀ - 1))) ∧
    ∀ t : ℕ, (entropyStep η α)^[t] θ₀ ≤ θ₀ - 1 →
      exp (θ₀ - 1) / (2 * η * α * θ₀) ≤ t ∧
      sigmoid θ₀ / (2 * exp 1 * η * α * (1 - sigmoid θ₀) *
        log (sigmoid θ₀ / (1 - sigmoid θ₀))) ≤ t := by
  set δ := 2 * η * α * θ₀ * exp (-(θ₀ - 1)) with hδ
  have hθ0 : 0 < θ₀ := by linarith
  have hδpos : 0 < δ := by positivity
  -- one step lowers `θ` by at least `0` and at most `δ` while `θ ∈ [θ₀ - 1, θ₀]`
  have hone : ∀ θ, θ₀ - 1 ≤ θ → θ ≤ θ₀ →
      0 ≤ θ - entropyStep η α θ ∧ θ - entropyStep η α θ ≤ δ := by
    intro θ h1 h2
    have hθnn : 0 ≤ θ := by linarith
    have hs := sigmoid_pos θ
    have hs1 := sigmoid_lt_one θ
    have heq : θ - entropyStep η α θ = 2 * η * α * (θ * (sigmoid θ * (1 - sigmoid θ))) := by
      simp only [entropyStep]
      ring
    rw [heq]
    -- `σ(θ)(1 - σ(θ)) ≤ e^{-θ} ≤ e^{-(θ₀ - 1)}`
    have hprod : sigmoid θ * (1 - sigmoid θ) ≤ exp (-(θ₀ - 1)) := by
      have hneg : 1 - sigmoid θ = sigmoid θ * exp (-θ) := by
        rw [sigmoid_mul_rexp_neg, sigmoid_neg]
      have he : exp (-θ) ≤ exp (-(θ₀ - 1)) := exp_le_exp.2 (by linarith)
      rw [hneg]
      have h3 : sigmoid θ * (sigmoid θ * exp (-θ)) ≤ 1 * (1 * exp (-θ)) := by
        gcongr
      linarith
    have hpos : 0 ≤ sigmoid θ * (1 - sigmoid θ) := mul_nonneg hs.le (by linarith)
    refine ⟨by positivity, ?_⟩
    rw [hδ, mul_assoc (2 * η * α)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h2 hprod hpos hθ0.le) (by positivity)
  refine ⟨hone, fun t ht => ?_⟩
  -- after `t` steps with `t δ ≤ 1`, `θ₀ - t δ ≤ θ_t ≤ θ₀`
  have hind : ∀ n : ℕ, (n : ℝ) * δ ≤ 1 →
      θ₀ - n * δ ≤ (entropyStep η α)^[n] θ₀ ∧ (entropyStep η α)^[n] θ₀ ≤ θ₀ := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      push_cast at hn
      obtain ⟨h1, h2⟩ := ih (by linarith)
      have hstep := hone _ (by nlinarith) h2
      rw [Function.iterate_succ_apply']
      push_cast
      constructor <;> linarith [hstep.1, hstep.2]
  have h1 : 1 ≤ (t : ℝ) * δ := by
    by_contra hlt
    push Not at hlt
    have := (hind t hlt.le).1
    linarith
  have hbound : exp (θ₀ - 1) / (2 * η * α * θ₀) ≤ t := by
    have hinv : exp (θ₀ - 1) / (2 * η * α * θ₀) = 1 / δ := by
      rw [hδ, exp_neg]
      field_simp
    rw [hinv, div_le_iff₀ hδpos]
    linarith
  refine ⟨hbound, ?_⟩
  have hodds : sigmoid θ₀ / (1 - sigmoid θ₀) = exp θ₀ := by
    rw [← sigmoid_neg, sigmoid_div_sigmoid_neg]
  have heq : sigmoid θ₀ / (2 * exp 1 * η * α * (1 - sigmoid θ₀) *
      log (sigmoid θ₀ / (1 - sigmoid θ₀))) = exp (θ₀ - 1) / (2 * η * α * θ₀) := by
    rw [hodds, log_exp]
    have hs1 : 1 - sigmoid θ₀ ≠ 0 := sub_ne_zero.2 (sigmoid_lt_one θ₀).ne'
    have he1 : exp 1 ≠ 0 := (exp_pos 1).ne'
    rw [show sigmoid θ₀ / (2 * exp 1 * η * α * (1 - sigmoid θ₀) * θ₀) =
        sigmoid θ₀ / (1 - sigmoid θ₀) / exp 1 / (2 * η * α * θ₀) by
      field_simp, hodds, ← exp_sub]
  rw [heq]
  exact hbound

-- For `θ ≥ 0`, `0 ≤ σ(θ) - 1/2 ≤ θ/4`.
private lemma sigmoid_sub_half_le {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ sigmoid θ - 1 / 2 ∧ sigmoid θ - 1 / 2 ≤ θ / 4 := by
  have hd : ∀ x, HasDerivAt (fun x => x / 4 - sigmoid x)
      (1 / 4 - sigmoid x * (1 - sigmoid x)) x := fun x =>
    ((hasDerivAt_id' x).div_const 4).sub (hasDerivAt_sigmoid x)
  have hmono : Monotone (fun x => x / 4 - sigmoid x) :=
    monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => by
      rw [(hd x).deriv]
      nlinarith [sq_nonneg (sigmoid x - 1 / 2)]
  have h := hmono hθ
  have h0 := sigmoid_le hθ
  simp only [zero_div, sigmoid_zero] at h h0
  constructor <;> linarith

/-- **With an entropy bonus of weight $\alpha > 0$ and steps of size $\eta > 0$, at least
$e^{\theta_0 - 1}/(2\eta\alpha\theta_0)$ steps are needed to lower the difference of the logits by
$1$ from $\theta_0 \ge 1$, and the difference stays nonnegative when $\eta\alpha \le 2$.** Let
$\sigma(x) = 1/(1 + e^{-x})$ be the logistic function, $\eta > 0$ and $\alpha > 0$, and let

$$s_E(\theta) = \theta - 2\eta\alpha\,\theta\,\sigma(\theta)(1 - \sigma(\theta))$$

be the step of the entropy bonus on the difference of two logits. Then:

1. for all $\theta_0 \ge 1$ and $\theta$ with $\theta_0 - 1 \le \theta \le \theta_0$,
   $0 \le \theta - s_E(\theta) \le 2\eta\alpha\theta_0 e^{-(\theta_0 - 1)}$;
2. for every $\theta_0 \ge 1$ and every $t$ with $s_E^t(\theta_0) \le \theta_0 - 1$,
   $t \ge e^{\theta_0 - 1}/(2\eta\alpha\theta_0)$ and
   $t \ge (1 - \varepsilon)/(2e\,\eta\alpha\,\varepsilon \log((1 - \varepsilon)/\varepsilon))$,
   where $\varepsilon = 1 - \sigma(\theta_0)$;
3. if $\eta\alpha \le 2$, then $s_E^t(\theta_0) \ge 0$ for every $\theta_0 \ge 0$ and every $t$.

Source: derived here. The convergence rates of softmax policy gradient methods, with and without
entropy regularization, are the subject of J. Mei, C. Xiao, C. Szepesvári and D. Schuurmans, *On the
Global Convergence Rates of Softmax Policy Gradient Methods*, ICML 2020 (not read; unverified). -/
theorem entropy_slow {η α : ℝ} (hη : 0 < η) (hα : 0 < α) :
    (∀ θ₀, 1 ≤ θ₀ → ∀ θ, θ₀ - 1 ≤ θ → θ ≤ θ₀ →
      0 ≤ θ - entropyStep η α θ ∧
      θ - entropyStep η α θ ≤ 2 * η * α * θ₀ * exp (-(θ₀ - 1))) ∧
    (∀ θ₀, 1 ≤ θ₀ → ∀ t : ℕ, (entropyStep η α)^[t] θ₀ ≤ θ₀ - 1 →
      exp (θ₀ - 1) / (2 * η * α * θ₀) ≤ t ∧
      sigmoid θ₀ / (2 * exp 1 * η * α * (1 - sigmoid θ₀) *
        log (sigmoid θ₀ / (1 - sigmoid θ₀))) ≤ t) ∧
    (η * α ≤ 2 → ∀ θ₀, 0 ≤ θ₀ → ∀ t : ℕ, 0 ≤ (entropyStep η α)^[t] θ₀) := by
  refine ⟨fun θ₀ hθ => (entropy_slow_of_one_le hη hα hθ).1,
    fun θ₀ hθ => (entropy_slow_of_one_le hη hα hθ).2, fun hηα θ₀ hθ₀ t => ?_⟩
  have hstep : ∀ θ, 0 ≤ θ → 0 ≤ entropyStep η α θ := by
    intro θ hθ
    have hq : sigmoid θ * (1 - sigmoid θ) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (sigmoid θ - 1 / 2)]
    have hq0 : 0 ≤ sigmoid θ * (1 - sigmoid θ) :=
      mul_nonneg (sigmoid_pos θ).le (by linarith [sigmoid_lt_one θ])
    have hηα0 : 0 ≤ η * α := by positivity
    have : 2 * η * α * θ * sigmoid θ * (1 - sigmoid θ) ≤ θ := by
      have h1 : 2 * η * α * θ * sigmoid θ * (1 - sigmoid θ) =
          2 * (η * α) * θ * (sigmoid θ * (1 - sigmoid θ)) := by ring
      rw [h1]
      have h2 : (η * α) * (sigmoid θ * (1 - sigmoid θ)) ≤ 2 * (1 / 4) :=
        mul_le_mul hηα hq hq0 (by norm_num)
      nlinarith
    simp only [entropyStep]
    linarith
  induction t with
  | zero => simpa using hθ₀
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact hstep _ ih

/-! ### The relative entropy from the uniform law is fast -/

/-- **With minus the relative entropy from the uniform law as bonus of weight $\alpha > 0$ and steps
of size $\eta > 0$, the difference of the logits is at most $1$ after at most $\lceil(\theta_0 -
1)/(2\eta\alpha(\sigma(1) - 1/2))\rceil$ steps. If $\eta\alpha \le 2$ and $\theta_0 \ge 0$, the
difference stays nonnegative.** Let $\sigma(x) = 1/(1 + e^{-x})$ be the logistic function, $\eta >
0$ and $\alpha > 0$, and let

$$s_K(\theta) = \theta - 2\eta\alpha\Bigl(\sigma(\theta) - \frac12\Bigr)$$

be the step of the relative entropy from the uniform law on the difference of two logits. Write $c =
2\eta\alpha(\sigma(1) - 1/2)$, which is positive, and $\lceil x \rceil$ for the least natural number
at least $x$. Then:

1. $s_K(\theta) \le \theta - c$ for every $\theta \ge 1$;
2. for every real $\theta_0$ there is a natural number $t \le \lceil (\theta_0 - 1)/c \rceil$ with
   $s_K^t(\theta_0) \le 1$;
3. if $\eta\alpha \le 2$ and $\theta_0 \ge 0$, then $s_K^t(\theta_0) \ge 0$ for every $t$, and there
   is a natural number $t \le \lceil (\theta_0 - 1)/c \rceil$ with $0 \le s_K^t(\theta_0) \le 1$.

Source: derived here. -/
theorem kl_fast {η α : ℝ} (hη : 0 < η) (hα : 0 < α) :
    (∀ θ, 1 ≤ θ → klStep η α θ ≤ θ - 2 * η * α * (sigmoid 1 - 1 / 2)) ∧
    (∀ θ₀ : ℝ, ∃ t : ℕ, t ≤ ⌈(θ₀ - 1) / (2 * η * α * (sigmoid 1 - 1 / 2))⌉₊ ∧
      (klStep η α)^[t] θ₀ ≤ 1) ∧
    (η * α ≤ 2 → ∀ θ₀, 0 ≤ θ₀ → (∀ t : ℕ, 0 ≤ (klStep η α)^[t] θ₀) ∧
      ∃ t : ℕ, t ≤ ⌈(θ₀ - 1) / (2 * η * α * (sigmoid 1 - 1 / 2))⌉₊ ∧
        0 ≤ (klStep η α)^[t] θ₀ ∧ (klStep η α)^[t] θ₀ ≤ 1) := by
  set c := 2 * η * α * (sigmoid 1 - 1 / 2) with hc
  have hσ1 : 1 / 2 < sigmoid 1 := by
    have := sigmoid_lt (show (0 : ℝ) < 1 from one_pos)
    rwa [sigmoid_zero, ← one_div] at this
  have hcpos : 0 < c := by
    have : 0 < sigmoid 1 - 1 / 2 := by linarith
    positivity
  have hdec : ∀ θ, 1 ≤ θ → klStep η α θ ≤ θ - c := by
    intro θ hθ
    have := sigmoid_le hθ
    simp only [klStep, hc]
    have hηα : 0 < 2 * η * α := by positivity
    nlinarith
  have hreach : ∀ θ₀ : ℝ, ∃ t : ℕ, t ≤ ⌈(θ₀ - 1) / c⌉₊ ∧ (klStep η α)^[t] θ₀ ≤ 1 := by
    intro θ₀
    set N := ⌈(θ₀ - 1) / c⌉₊ with hN
    by_contra hall
    push Not at hall
    -- while `θ > 1`, every step lowers it by at least `c`
    have hind : ∀ n : ℕ, n ≤ N → (klStep η α)^[n] θ₀ ≤ θ₀ - n * c := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        have h2 := hall n (by omega)
        rw [Function.iterate_succ_apply']
        have := hdec _ h2.le
        push_cast
        linarith
    have hNc : θ₀ - 1 ≤ N * c := by
      have := Nat.le_ceil ((θ₀ - 1) / c)
      rw [← hN] at this
      rwa [div_le_iff₀ hcpos] at this
    have h1 := hind N le_rfl
    have h2 := hall N le_rfl
    linarith
  -- with `ηα ≤ 2`, a step from `θ ≥ 0` stays nonnegative
  have hstep : η * α ≤ 2 → ∀ θ, 0 ≤ θ → 0 ≤ klStep η α θ := by
    intro hηα θ hθ
    obtain ⟨-, h2⟩ := sigmoid_sub_half_le hθ
    have hηα0 : 0 ≤ η * α := by positivity
    have : 2 * η * α * (sigmoid θ - 1 / 2) ≤ θ := by
      have h3 : (η * α) * (sigmoid θ - 1 / 2) ≤ 2 * (θ / 4) :=
        mul_le_mul hηα h2 (by linarith [(sigmoid_sub_half_le hθ).1]) (by norm_num)
      nlinarith
    simp only [klStep]
    linarith
  refine ⟨hdec, hreach, fun hηα θ₀ hθ₀ => ?_⟩
  have hnn : ∀ t : ℕ, 0 ≤ (klStep η α)^[t] θ₀ := by
    intro t
    induction t with
    | zero => simpa using hθ₀
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact hstep hηα _ ih
  obtain ⟨t, ht, h1⟩ := hreach θ₀
  exact ⟨hnn, t, ht, hnn t, h1⟩

end Cslib.MachineLearning.ReturnFromCollapse
