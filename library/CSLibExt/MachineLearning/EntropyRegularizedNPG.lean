/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import MathlibExt.Algebra.AffineRecurrence
public import CSLibExt.MachineLearning.LanguageModels.RoundedLogits
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
public import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Entropy-regularized natural policy gradient on one state: convergence and cycles

On one state with finitely many answers $y$, rewards $r(y)$ and a temperature $\tau > 0$, a policy
$\pi = \mathrm{softmax}(\theta)$ is scored by the regularized objective
$\sum_y \pi(y) r(y) - \tau \sum_y \pi(y) \log \pi(y)$, whose maximizer is
$\pi^* = \mathrm{softmax}(r/\tau)$. The entropy-regularized natural policy gradient with step
$\eta > 0$ updates the logits by $\theta_{t+1} = (1 - \eta\tau)\theta_t + \eta r$; this is its case
of one state. The update is a first-order affine recurrence in each answer (`IsAffineRecurrence`).
The method converges for $0 < \eta\tau < 2$ and can cycle for $\eta\tau \ge 2$.

The logits are $\theta_t = r/\tau + (1 - \eta\tau)^t (\theta_0 - r/\tau)$. For every bound $D$ on
the spread of $\theta_0 - r/\tau$, the relative entropy from $\pi_t$ to $\pi^*$ is at most
$(1 - \eta\tau)^{2t} D^2/8$, by the bound for perturbed logits of
`LanguageModels.RoundedLogits.logit_errors_one_token`; by `Real.entropyRegularizedCost_sub_softmax`,
with costs $-r$, $\tau$ times this relative entropy is the gap of the regularized objective. For
$0 < \eta\tau < 2$ the bound tends to $0$ and the policies converge to $\pi^*$ from every start.
From $\theta_0 = 0$, at $\eta\tau = 2$ the policy alternates between the uniform law and
$\mathrm{softmax}(2r/\tau)$, and for $\eta\tau > 2$ it puts, after odd numbers of steps, almost all
its mass on the best answer and, after even numbers, on the worst. The proximal step
$\theta_{t+1} = (\theta_t + \eta r)/(1 + \eta\tau)$ converges for every $\eta > 0$.

* `logits_eq`: the closed form of the logits.
* `kl_le`, `tendsto_softmax`: the bound on the relative entropy and the convergence for
  $0 < \eta\tau < 2$.
* `softmax_of_two`, `tendsto_best_worst`: the cycles from $\theta_0 = 0$ at $\eta\tau = 2$ and for
  $\eta\tau > 2$.
* `tendsto_softmax_proximal`: the proximal step converges for every $\eta > 0$.

**Reading.** For the rewards $(1, 1/2, 0)$ and $\tau = 1/2$ from $\theta_0 = 0$, the step $\eta = 2$
reaches $\pi^*$ in one step, the step $\eta = 4$ alternates between the uniform law and
$\mathrm{softmax}(4r)$, and for the step $\eta = 5$ the odd steps put almost all the mass on the
first answer and the even steps on the last.
-/

@[expose] public section

namespace Cslib.MachineLearning.EntropyRegularizedNPG

open Finset Filter Topology Real

variable {Y : Type*} [Fintype Y] [Nonempty Y] {r : Y → ℝ} {η τ : ℝ} {θ : ℕ → Y → ℝ}

-- A softmax coordinate is continuous in the logits.
private theorem tendsto_softmax_of_tendsto {z : ℕ → Y → ℝ} {w : Y → ℝ}
    (hz : ∀ y, Tendsto (fun t => z t y) atTop (𝓝 (w y))) (y : Y) :
    Tendsto (fun t => softmax (z t) y) atTop (𝓝 (softmax w y)) := by
  unfold softmax
  exact ((continuous_exp.tendsto _).comp (hz y)).div
    (tendsto_finsetSum _ fun j _ => (continuous_exp.tendsto _).comp (hz j)) (sum_exp_pos w).ne'

omit [Nonempty Y] in
-- The softmax of `λ s` at the unique largest coordinate of `s` tends to `1` as `λ → ∞`.
private theorem tendsto_softmax_mul_of_max (s : Y → ℝ) {yb : Y} (hb : ∀ y ≠ yb, s y < s yb)
    {l : ℕ → ℝ} (hl : Tendsto l atTop atTop) :
    Tendsto (fun k => softmax (fun y => l k * s y) yb) atTop (𝓝 1) := by
  have h := (tendsto_softmax_neg_div_nhdsGT_zero (fun y => -s y) yb).comp
    (tendsto_inv_atTop_nhdsGT_zero.comp hl)
  have hmin : ∀ j, -s yb ≤ -s j := fun j => by
    by_cases hj : j = yb
    · rw [hj]
    · exact neg_le_neg (hb j hj).le
  have hcard : (univ.filter (fun j => ∀ l, -s j ≤ -s l)) = {yb} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hj
      by_contra hne
      exact absurd (hj yb) (not_le.2 (neg_lt_neg (hb j hne)))
    · rintro rfl
      exact hmin
  rw [ite_eq_left_of_eq_true _ _ (eq_true hmin), hcard, card_singleton, Nat.cast_one, inv_one] at h
  refine h.congr fun k => ?_
  simp only [Function.comp_apply, neg_neg, div_inv_eq_mul]
  congr 1
  funext y
  ring

omit [Fintype Y] [Nonempty Y] in
/-- **For $\tau > 0$ and $\eta > 0$, the logits of the entropy-regularized natural policy gradient
on one state are $\theta_t = r/\tau + (1 - \eta\tau)^t (\theta_0 - r/\tau)$, for every start and all
rewards.** Here the logits follow $\theta_{t+1}(y) = (1 - \eta\tau)\theta_t(y) + \eta r(y)$ for
every answer $y$, the case of one state of the entropy-regularized natural policy gradient, with
rewards $r$, temperature $\tau$ and step $\eta$, and the policy after $t$ steps is
$\pi_t = \mathrm{softmax}(\theta_t)$. The fixed point $r/\tau$ gives the optimal policy
$\mathrm{softmax}(r/\tau)$.

Source: derived here, for the update of S. Cen, C. Cheng, Y. Chen, Y. Wei and Y. Chi, Operations
Research (2022), in substance. -/
theorem logits_eq (hτ : 0 < τ) (hη : 0 < η)
    (h : ∀ y, MathlibExt.AffineRecurrence.IsAffineRecurrence (1 - η * τ) (η * r y) fun t => θ t y)
    (t : ℕ) (y : Y) :
    θ t y = r y / τ + (1 - η * τ) ^ t * (θ 0 y - r y / τ) := by
  have hne : (1 : ℝ) - η * τ ≠ 1 := by nlinarith [mul_pos hη hτ]
  have h1 := (h y).eq_fixedPoint_add hne t
  have h2 : η * r y / (1 - (1 - η * τ)) = r y / τ := by
    field_simp
    ring
  rw [h1, h2]

/-- **For $\tau > 0$, $\eta > 0$ and every bound $D$ on the spread of $\theta_0 - r/\tau$, the
relative entropy from the policy after $t$ steps of the entropy-regularized natural policy gradient
on one state to the optimal policy $\mathrm{softmax}(r/\tau)$ is at most
$(1 - \eta\tau)^{2t} D^2/8$.** Here the logits follow
$\theta_{t+1}(y) = (1 - \eta\tau)\theta_t(y) + \eta r(y)$ for every answer $y$, the case of one
state of the entropy-regularized natural policy gradient, with rewards $r$, temperature $\tau$ and
step $\eta$, and the policy after $t$ steps is $\pi_t = \mathrm{softmax}(\theta_t)$. The spread
condition is $(\theta_0(y) - r(y)/\tau) - (\theta_0(y') - r(y')/\tau) \le D$ for all answers $y$ and
$y'$, and the relative entropy is $\sum_y \pi_t(y) \log(\pi_t(y)/\pi^*(y))$ with
$\pi^* = \mathrm{softmax}(r/\tau)$. Times $\tau$ it is the gap between the regularized objective
$\sum_y \pi(y) r(y) - \tau \sum_y \pi(y) \log \pi(y)$ at $\pi^*$ and at $\pi_t$. The bound tends to
$0$ when $0 < \eta\tau < 2$.

Source: in substance, S. Cen, C. Cheng, Y. Chen, Y. Wei and Y. Chi, Operations Research (2022). -/
theorem kl_le (hτ : 0 < τ) (hη : 0 < η)
    (h : ∀ y, MathlibExt.AffineRecurrence.IsAffineRecurrence (1 - η * τ) (η * r y) fun t => θ t y)
    {D : ℝ} (hD : ∀ y y', (θ 0 y - r y / τ) - (θ 0 y' - r y' / τ) ≤ D) (t : ℕ) :
    ∑ y, softmax (θ t) y * log (softmax (θ t) y / softmax (fun y => r y / τ) y) ≤
      (1 - η * τ) ^ (2 * t) * D ^ 2 / 8 := by
  let : MeasurableSpace Y := ⊤
  have : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  set z : Y → ℝ := fun y => r y / τ with hz
  set e : Y → ℝ := fun y => (1 - η * τ) ^ t * (θ 0 y - r y / τ) with he
  have hθ : θ t = z + e := funext fun y => logits_eq hτ hη h t y
  have hspread : ∀ a b, e a - e b ≤ |1 - η * τ| ^ t * D := by
    intro a b
    have h1 : e a - e b = (1 - η * τ) ^ t * ((θ 0 a - r a / τ) - (θ 0 b - r b / τ)) := by
      simp only [he]
      ring
    rw [h1]
    calc _ ≤ |(1 - η * τ) ^ t * ((θ 0 a - r a / τ) - (θ 0 b - r b / τ))| := le_abs_self _
      _ = |1 - η * τ| ^ t * |(θ 0 a - r a / τ) - (θ 0 b - r b / τ)| := by
          rw [abs_mul, abs_pow]
      _ ≤ |1 - η * τ| ^ t * D := mul_le_mul_of_nonneg_left
          (abs_le.2 ⟨by linarith [hD b a], hD a b⟩) (by positivity)
  have hmass : ∀ (w : Y → ℝ) (a : Y),
      ((LanguageModels.RoundedLogits.softmaxPMF w) a).toReal = softmax w a := fun w a => by
    rw [LanguageModels.RoundedLogits.softmaxPMF, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (softmax_pos w a).le]
  have hne : ∀ (w : Y → ℝ) (a : Y), LanguageModels.RoundedLogits.softmaxPMF w a ≠ 0 :=
    fun w a => by
      rw [LanguageModels.RoundedLogits.softmaxPMF, PMF.ofFintype_apply, ne_eq,
        ENNReal.ofReal_eq_zero, not_le]
      exact softmax_pos w a
  obtain ⟨-, -, hkl, -⟩ := LanguageModels.RoundedLogits.logit_errors_one_token z e hspread
  have hreal := InformationTheory.toReal_klDiv_toMeasure
    (p := LanguageModels.RoundedLogits.softmaxPMF (z + e))
    (q := LanguageModels.RoundedLogits.softmaxPMF z) fun a ha => absurd ha (hne z a)
  simp only [hmass] at hreal
  rw [hθ, ← hreal]
  have hsq : (|1 - η * τ| ^ t * D) ^ 2 = (1 - η * τ) ^ (2 * t) * D ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm t 2, pow_mul, pow_mul, sq_abs]
  rw [← hsq]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hkl

/-- **For $\tau > 0$ and $0 < \eta\tau < 2$, the policy of the entropy-regularized natural policy
gradient on one state converges to the optimal policy $\mathrm{softmax}(r/\tau)$, from every start
and for all rewards.** Here the logits follow
$\theta_{t+1}(y) = (1 - \eta\tau)\theta_t(y) + \eta r(y)$ for every answer $y$, the case of one
state of the entropy-regularized natural policy gradient, with rewards $r$, temperature $\tau$ and
step $\eta$, and the policy after $t$ steps is $\pi_t = \mathrm{softmax}(\theta_t)$. For every
answer $y$, $\pi_t(y)$ tends to $\mathrm{softmax}(r/\tau)(y)$ as $t \to \infty$.

Source: in substance, S. Cen, C. Cheng, Y. Chen, Y. Wei and Y. Chi, Operations Research (2022). -/
theorem tendsto_softmax (hτ : 0 < τ) (hη : 0 < η) (h2 : η * τ < 2)
    (h : ∀ y, MathlibExt.AffineRecurrence.IsAffineRecurrence (1 - η * τ) (η * r y) fun t => θ t y)
    (y : Y) :
    Tendsto (fun t => softmax (θ t) y) atTop (𝓝 (softmax (fun y => r y / τ) y)) := by
  have hc : |1 - η * τ| < 1 := abs_lt.2 ⟨by linarith, by nlinarith [mul_pos hη hτ]⟩
  refine tendsto_softmax_of_tendsto (fun y => ?_) y
  have h0 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hc).mul_const (θ 0 y - r y / τ)
  rw [zero_mul] at h0
  have h1 := h0.const_add (r y / τ)
  rw [add_zero] at h1
  exact h1.congr fun t => (logits_eq hτ hη h t y).symm

omit [Nonempty Y] in
/-- **For $\tau > 0$ and $\eta\tau = 2$, from the start $\theta_0 = 0$, the policy of the
entropy-regularized natural policy gradient on one state cycles with period $2$ between the uniform
law and $\mathrm{softmax}(2r/\tau)$.** Here the logits follow
$\theta_{t+1}(y) = (1 - \eta\tau)\theta_t(y) + \eta r(y)$ for every answer $y$, the case of one
state of the entropy-regularized natural policy gradient, with rewards $r$, temperature $\tau$ and
step $\eta$, and the policy after $t$ steps is $\pi_t = \mathrm{softmax}(\theta_t)$. After $2k$
steps the policy gives each answer the probability $1/n$, where $n$ is the number of answers, and
after $2k + 1$ steps it is $\mathrm{softmax}(2r/\tau)$; the logits alternate between $0$ and
$2r/\tau$.

Source: derived here. -/
theorem softmax_of_two (hτ : 0 < τ) (h2 : η * τ = 2)
    (h : ∀ y, MathlibExt.AffineRecurrence.IsAffineRecurrence (1 - η * τ) (η * r y) fun t => θ t y)
    (h0 : θ 0 = 0) (k : ℕ) :
    softmax (θ (2 * k)) = (fun _ => 1 / (Fintype.card Y : ℝ)) ∧
      softmax (θ (2 * k + 1)) = softmax (fun y => 2 * r y / τ) := by
  have hη : 0 < η := by
    by_contra hη
    nlinarith
  have hc : 1 - η * τ = -1 := by linarith
  have hθ : ∀ t y, θ t y = r y / τ + (-1) ^ t * (0 - r y / τ) := fun t y => by
    rw [logits_eq hτ hη h t y, hc, congrFun h0 y, Pi.zero_apply]
  constructor
  · have : θ (2 * k) = fun _ => 0 := funext fun y => by
      rw [hθ, pow_mul]
      ring
    rw [this]
    funext y
    simp [softmax]
  · congr 1
    funext y
    rw [hθ, pow_succ, pow_mul]
    ring

omit [Nonempty Y] in
/-- **For $\tau > 0$ and $\eta\tau > 2$, from the start $\theta_0 = 0$ and with one best and one
worst answer, each unique, the entropy-regularized natural policy gradient on one state gives, after
odd numbers of steps, the best answer a probability tending to $1$ and, after even numbers, the
worst answer.** Here the logits follow $\theta_{t+1}(y) = (1 - \eta\tau)\theta_t(y) + \eta r(y)$ for
every answer $y$, the case of one state of the entropy-regularized natural policy gradient, with
rewards $r$, temperature $\tau$ and step $\eta$, and the policy after $t$ steps is
$\pi_t = \mathrm{softmax}(\theta_t)$. The best answer $y_b$ has $r(y) < r(y_b)$ for every
$y \ne y_b$ and the worst answer $y_w$ has $r(y_w) < r(y)$ for every $y \ne y_w$; the limits are
along the steps $2k + 1$ and $2k$ as $k \to \infty$. With a single answer both are that answer and
both probabilities are $1$.

Source: derived here. -/
theorem tendsto_best_worst (hτ : 0 < τ) (h2 : 2 < η * τ)
    (h : ∀ y, MathlibExt.AffineRecurrence.IsAffineRecurrence (1 - η * τ) (η * r y) fun t => θ t y)
    (h0 : θ 0 = 0) {yb yw : Y} (hb : ∀ y ≠ yb, r y < r yb) (hw : ∀ y ≠ yw, r yw < r y) :
    Tendsto (fun k => softmax (θ (2 * k + 1)) yb) atTop (𝓝 1) ∧
      Tendsto (fun k => softmax (θ (2 * k)) yw) atTop (𝓝 1) := by
  have hη : 0 < η := by
    by_contra hη
    nlinarith
  have hθ : ∀ t y, θ t y = r y / τ + (1 - η * τ) ^ t * (0 - r y / τ) := fun t y => by
    rw [logits_eq hτ hη h t y, congrFun h0 y, Pi.zero_apply]
  have hc1 : 1 - η * τ < -1 := by linarith
  generalize 1 - η * τ = c at hθ hc1
  have hc2 : 1 < c ^ 2 := by nlinarith
  have hpow : Tendsto (fun k : ℕ => (c ^ 2) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hc2
  constructor
  · have hl : Tendsto (fun k : ℕ => 1 - c ^ (2 * k + 1)) atTop atTop := by
      have h1 := hpow.const_mul_atTop_of_neg (show c < 0 by linarith)
      refine tendsto_atTop_add_const_left _ 1 (tendsto_neg_atBot_atTop.comp h1) |>.congr ?_
      intro k
      simp only [Function.comp_apply, pow_succ, pow_mul]
      ring
    refine (tendsto_softmax_mul_of_max (fun y => r y / τ)
      (fun y hy => div_lt_div_of_pos_right (hb y hy) hτ) hl).congr fun k => ?_
    congr 1
    funext y
    rw [hθ]
    ring
  · have hl : Tendsto (fun k : ℕ => -(1 - c ^ (2 * k))) atTop atTop := by
      refine tendsto_atTop_add_const_right _ (-1) hpow |>.congr ?_
      intro k
      rw [pow_mul]
      ring
    refine (tendsto_softmax_mul_of_max (fun y => -(r y / τ))
      (fun y hy => neg_lt_neg (div_lt_div_of_pos_right (hw y hy) hτ)) hl).congr fun k => ?_
    congr 1
    funext y
    rw [hθ]
    ring

/-- **For $\tau > 0$ and every $\eta > 0$, the proximal step
$\theta_{t+1} = (\theta_t + \eta r)/(1 + \eta\tau)$ of the entropy-regularized policy update on one
state converges to the optimal policy $\mathrm{softmax}(r/\tau)$, from every start and for all
rewards.** The step is applied to the logits of every answer $y$, with rewards $r$, temperature
$\tau$ and step $\eta$; for every answer $y$, $\mathrm{softmax}(\theta_t)(y)$ tends to
$\mathrm{softmax}(r/\tau)(y)$ as $t \to \infty$.

Source: derived here. -/
theorem tendsto_softmax_proximal (hτ : 0 < τ) (hη : 0 < η)
    (h : ∀ y, MathlibExt.AffineRecurrence.IsAffineRecurrence (1 / (1 + η * τ))
      (η * r y / (1 + η * τ)) fun t => θ t y) (y : Y) :
    Tendsto (fun t => softmax (θ t) y) atTop (𝓝 (softmax (fun y => r y / τ) y)) := by
  have hpos : 0 < 1 + η * τ := by nlinarith [mul_pos hη hτ]
  have hlt : 1 / (1 + η * τ) < 1 := by
    rw [div_lt_one hpos]
    nlinarith [mul_pos hη hτ]
  have hne : 1 / (1 + η * τ) ≠ 1 := hlt.ne
  have hc : |1 / (1 + η * τ)| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact hlt
  refine tendsto_softmax_of_tendsto (fun y => ?_) y
  have hfix : η * r y / (1 + η * τ) / (1 - 1 / (1 + η * τ)) = r y / τ := by
    field_simp
    ring
  have h0 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hc).mul_const (θ 0 y - r y / τ)
  rw [zero_mul] at h0
  have h1 := h0.const_add (r y / τ)
  rw [add_zero] at h1
  refine h1.congr fun t => ?_
  rw [(h y).eq_fixedPoint_add hne t, hfix]

end Cslib.MachineLearning.EntropyRegularizedNPG
