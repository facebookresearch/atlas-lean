/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.SoftmaxEntropy
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Minimizing the entropy of a softmax policy

Training a policy to be more confident, by lowering the entropy of its own answers, uses no reward
at all. What does it do to the answers? For a softmax policy on a nonempty finite set of answers,
exact gradient descent on the entropy in the logits, with a fixed step $\eta \ge 0$, keeps an
answer that is most likely at the start most likely: the gap of its logit to every other logit
never decreases, and neither does its probability. For a fixed step $\eta > 0$, an answer that is
the unique most likely one at the start gets probability tending to $1$, whether it is right or
wrong.

Throughout, $Y$ is a nonempty finite set of answers, $\theta \in \mathbb{R}^Y$ are logits,
$\pi = \mathrm{softmax}(\theta)$ with $\pi(y) = e^{\theta(y)} / \sum_{y'} e^{\theta(y')}$, and
$H(\pi) = -\sum_y \pi(y) \log \pi(y)$ is the entropy in nats. Its partial derivatives in the logits
are $-\pi(a)(\log \pi(a) + H(\pi))$, by `SoftmaxBandit.hasFDerivAt_objective` with zero rewards and
temperature $1$ (tests). So gradient descent on the entropy with the step $\eta$ is
$\theta_{t+1}(a) = \theta_t(a) + \eta\, \pi_t(a)(\log \pi_t(a) + H(\pi_t))$ for every answer $a$,
where $\pi_t = \mathrm{softmax}(\theta_t)$.

* `most_likely_answer_locks_in`: for $\eta \ge 0$ and an answer $a$ with
  $\theta_0(b) \le \theta_0(a)$ for every $b$: $\theta_t(a) - \theta_t(b)$ does not decrease in $t$
  for every $b$, $\pi_t(b) \le \pi_t(a)$ for every $t$ and $b$, and $\pi_t(a)$ does not decrease.
* `tendsto_most_likely_answer`: for $\eta > 0$ and an answer $a$ with $\theta_0(b) < \theta_0(a)$
  for every $b \ne a$, $\pi_t(a) \to 1$.
* `right_answer_written_two_ways`: with the answers "7" and "seven", both right, and "8", wrong, of
  probabilities $3/10$, $3/10$ and $4/10$ at the start, and any $\eta > 0$, the probability of a
  right answer is $3/5$ at the start, never increases, and tends to $0$.

**Reading.** The last theorem is the case where confidence hurts: the right answer is spread over
two ways of writing it, each less likely than the wrong answer, so the wrong answer wins. With the
right answer written in one way and the unique most likely at the start, the same run with any
$\eta > 0$ takes the accuracy to $1$. Exact policy gradient with the reward $1$ for right answers
and $0$ for wrong ones behaves differently: `tendsto_stochValue_softmaxPGLogits` gives the
convergence of its accuracy to $1$ from the uniform start, when some answer is right, with a fixed
step $0 < \eta \le 1/8$, for a decision process with one state and discount $0$. Not modelled here:
a policy given by one network shared over many prompts, where a gain in confidence on one prompt can
move the answers on others.

## References

* Y. Grandvalet and Y. Bengio, *Semi-supervised learning by entropy minimization*, Advances in
  Neural Information Processing Systems 17 (2004).
* S. Agarwal et al., *The unreasonable effectiveness of entropy minimization in LLM reasoning*,
  arXiv preprint (2025).
* M. Prabhudesai et al., *Maximizing confidence alone improves reasoning*, arXiv preprint (2025).
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.EntropyMinimization

open Finset Real Filter Topology

variable {Y : Type*} [Fintype Y] [Nonempty Y]

-- A larger logit has a larger probability.
private lemma softmax_le_softmax {θ : Y → ℝ} {a b : Y} (h : θ b ≤ θ a) :
    softmax θ b ≤ softmax θ a :=
  div_le_div_of_nonneg_right (exp_le_exp.2 h) (sum_exp_pos θ).le

-- Every probability is at most `1`.
private lemma softmax_le_one (θ : Y → ℝ) (b : Y) : softmax θ b ≤ 1 := by
  rw [← sum_softmax θ]
  exact single_le_sum (fun y _ => (softmax_pos θ y).le) (mem_univ b)

omit [Nonempty Y] in
-- The probability of `a` through the differences of logits.
private lemma softmax_eq_inv (θ : Y → ℝ) (a : Y) :
    softmax θ a = (∑ y, exp (θ y - θ a))⁻¹ := by
  have e : ∑ y, exp (θ y - θ a) = (∑ y, exp (θ y)) / exp (θ a) := by
    simp only [exp_sub, sum_div]
  rw [e, inv_div, softmax]

-- A lower bound on the gain of the most likely answer `a` over `b` in one step.
private lemma gain_ge (θ : Y → ℝ) {a : Y} (ha : ∀ y, θ y ≤ θ a) (b : Y) :
    softmax θ a * softmax θ b * (θ a - θ b) ≤
      softmax θ a * (log (softmax θ a) + ∑ y, negMulLog (softmax θ y)) -
        softmax θ b * (log (softmax θ b) + ∑ y, negMulLog (softmax θ y)) := by
  have hlog : ∀ y, log (softmax θ a) - log (softmax θ y) = θ a - θ y := by
    intro y
    rw [log_softmax, log_softmax]
    ring
  set H := ∑ y, negMulLog (softmax θ y) with hHdef
  set p := softmax θ a
  set x := softmax θ b
  have hp : 0 < p := softmax_pos θ a
  have hx : 0 < x := softmax_pos θ b
  have hx1 : x ≤ 1 := softmax_le_one θ b
  have hxp : x ≤ p := softmax_le_softmax (ha b)
  have hg : 0 ≤ θ a - θ b := sub_nonneg.2 (ha b)
  -- `H + log p` is the mean of `log p - log π(y)`, whose terms are nonnegative
  have hH : x * (θ a - θ b) ≤ H + log p := by
    have e : H + log p = ∑ y, softmax θ y * (θ a - θ y) := by
      have h1 : ∑ y, softmax θ y * (log p - log (softmax θ y)) =
          log p * ∑ y, softmax θ y + H := by
        rw [hHdef, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        rw [negMulLog]
        ring
      rw [sum_softmax, mul_one] at h1
      have h2 : ∑ y, softmax θ y * (θ a - θ y) =
          ∑ y, softmax θ y * (log p - log (softmax θ y)) :=
        sum_congr rfl fun y _ => by rw [hlog y]
      rw [h2, h1]
      ring
    rw [e]
    exact single_le_sum (f := fun y => softmax θ y * (θ a - θ y))
      (fun y _ => mul_nonneg (softmax_pos θ y).le (sub_nonneg.2 (ha y))) (mem_univ b)
  rw [← hlog b] at hg hH ⊢
  rcases lt_or_ge 0 (log x + H) with hpos | hneg
  · have h1 : 0 ≤ (p - x) * (log x + H) := mul_nonneg (by linarith) hpos.le
    have h2 : p * x * (log p - log x) ≤ p * (log p - log x) := by
      have := mul_nonneg hp.le hg
      nlinarith
    nlinarith
  · have h1 : x * (log x + H) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx.le hneg
    have h2 : p * (x * (log p - log x)) ≤ p * (H + log p) := mul_le_mul_of_nonneg_left hH hp.le
    nlinarith

/-- **On a nonempty finite set of answers, exact gradient descent on the entropy in the softmax
logits with a fixed step $\eta \ge 0$ keeps a most likely answer most likely and never decreases its
logit gaps or its probability.** Let $Y$ be a nonempty finite set, $\eta \ge 0$, and let
$\theta_t \in \mathbb{R}^Y$ with
$\theta_{t+1}(b) = \theta_t(b) + \eta\, \pi_t(b)(\log \pi_t(b) + H(\pi_t))$ for every $t$ and $b$,
where $\pi_t = \mathrm{softmax}(\theta_t)$ and $H(\pi) = -\sum_y \pi(y) \log \pi(y)$. Let $a$ be an
answer with $\theta_0(b) \le \theta_0(a)$ for every $b$. Then:

1. $\theta_t(a) - \theta_t(b) \le \theta_{t+1}(a) - \theta_{t+1}(b)$ for every $t$ and $b$;
2. $\pi_t(b) \le \pi_t(a)$ for every $t$ and $b$;
3. $\pi_t(a)$ does not decrease in $t$.

Source: derived here, with its proof. -/
theorem most_likely_answer_locks_in {η : ℝ} (hη : 0 ≤ η) (θ : ℕ → Y → ℝ)
    (hθ : ∀ t a, θ (t + 1) a = θ t a +
      η * (softmax (θ t) a * (log (softmax (θ t) a) + ∑ y, negMulLog (softmax (θ t) y))))
    {a : Y} (ha : ∀ b, θ 0 b ≤ θ 0 a) :
    (∀ t b, θ t a - θ t b ≤ θ (t + 1) a - θ (t + 1) b) ∧
      (∀ t b, softmax (θ t) b ≤ softmax (θ t) a) ∧
      Monotone fun t => softmax (θ t) a := by
  have key : ∀ t, (∀ b, θ t b ≤ θ t a) → ∀ b, θ t a - θ t b ≤ θ (t + 1) a - θ (t + 1) b := by
    intro t ht b
    have h := gain_ge (θ t) ht b
    have h0 : 0 ≤ softmax (θ t) a * softmax (θ t) b * (θ t a - θ t b) :=
      mul_nonneg (mul_nonneg (softmax_pos _ a).le (softmax_pos _ b).le) (sub_nonneg.2 (ht b))
    rw [hθ, hθ]
    nlinarith [mul_nonneg hη (h0.trans h)]
  have hmax : ∀ t b, θ t b ≤ θ t a := by
    intro t
    induction t with
    | zero => exact ha
    | succ t ih =>
      intro b
      have := key t ih b
      have := ih b
      linarith
  refine ⟨fun t => key t (hmax t), fun t b => softmax_le_softmax (hmax t b),
    monotone_nat_of_le_succ fun t => ?_⟩
  rw [softmax_eq_inv, softmax_eq_inv]
  refine inv_anti₀ (sum_pos (fun y _ => exp_pos _) univ_nonempty)
    (sum_le_sum fun y _ => exp_le_exp.2 ?_)
  have := key t (hmax t) y
  linarith

/-- **On a nonempty finite set of answers, exact gradient descent on the entropy in the softmax
logits with a fixed step $\eta > 0$ takes the probability of the unique most likely answer at the
start to $1$.** Let $Y$ be a nonempty finite set, $\eta > 0$, and let $\theta_t \in \mathbb{R}^Y$
with $\theta_{t+1}(b) = \theta_t(b) + \eta\, \pi_t(b)(\log \pi_t(b) + H(\pi_t))$ for every $t$ and
$b$, where $\pi_t = \mathrm{softmax}(\theta_t)$ and $H(\pi) = -\sum_y \pi(y) \log \pi(y)$. Let $a$
be an answer with $\theta_0(b) < \theta_0(a)$ for every $b \ne a$. Then $\pi_t(a) \to 1$ as
$t \to \infty$.

Source: in substance, the principle of lowering the entropy of a model's own predictions is in Y.
Grandvalet and Y. Bengio, *Semi-supervised learning by entropy minimization*, Advances in Neural
Information Processing Systems 17 (2004); its use for language models that reason, with related
measures of confidence, is in S. Agarwal et al., *The unreasonable effectiveness of entropy
minimization in LLM reasoning*, arXiv preprint (2025), and M. Prabhudesai et al., *Maximizing
confidence alone improves reasoning*, arXiv preprint (2025). The statement and its proof are derived
here. -/
theorem tendsto_most_likely_answer {η : ℝ} (hη : 0 < η) (θ : ℕ → Y → ℝ)
    (hθ : ∀ t a, θ (t + 1) a = θ t a +
      η * (softmax (θ t) a * (log (softmax (θ t) a) + ∑ y, negMulLog (softmax (θ t) y))))
    {a : Y} (ha : ∀ b, b ≠ a → θ 0 b < θ 0 a) :
    Tendsto (fun t => softmax (θ t) a) atTop (𝓝 1) := by
  classical
  have hηle := hη.le
  obtain ⟨hgap, hmax, hmono⟩ := most_likely_answer_locks_in hηle θ hθ (a := a) fun b => by
    rcases eq_or_ne b a with rfl | hb
    · exact le_rfl
    · exact (ha b hb).le
  -- the gaps never shrink
  have hgap0 : ∀ t b, θ 0 a - θ 0 b ≤ θ t a - θ t b := by
    intro t b
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact ih.trans (hgap t b)
  have hmaxθ : ∀ t b, θ t b ≤ θ t a := by
    intro t b
    have h1 := hgap0 t b
    have h0 : θ 0 b ≤ θ 0 a := by
      rcases eq_or_ne b a with rfl | hb
      · exact le_rfl
      · exact (ha b hb).le
    linarith
  -- a positive lower bound on the gaps at the start
  obtain ⟨γ, hγ, hγle⟩ : ∃ γ > 0, ∀ b, b ≠ a → γ ≤ θ 0 a - θ 0 b := by
    by_cases hs : (univ.erase a).Nonempty
    · obtain ⟨b₀, hb₀, hmin⟩ := exists_min_image (univ.erase a) (fun b => θ 0 a - θ 0 b) hs
      exact ⟨θ 0 a - θ 0 b₀, sub_pos.2 (ha b₀ (ne_of_mem_erase hb₀)),
        fun b hb => hmin b (mem_erase.2 ⟨hb, mem_univ b⟩)⟩
    · exact ⟨1, one_pos, fun b hb => absurd ⟨b, mem_erase.2 ⟨hb, mem_univ b⟩⟩ hs⟩
  set n : ℝ := (Fintype.card Y : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast Fintype.card_pos
  have hpn : ∀ t, 1 / n ≤ softmax (θ t) a := by
    intro t
    have h1 : ∑ y, softmax (θ t) y ≤ ∑ _y : Y, softmax (θ t) a :=
      sum_le_sum fun y _ => hmax t y
    rw [sum_softmax, sum_const, card_univ, nsmul_eq_mul] at h1
    rw [div_le_iff₀ (by linarith)]
    linarith
  -- for every `ε`, the probability of `a` eventually exceeds `1 - ε`
  have hreach : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ t, 1 - ε ≤ softmax (θ t) a := by
    intro ε hε hε1
    by_contra hne
    push Not at hne
    obtain ⟨C, hC, hCdef⟩ : ∃ C, 0 ≤ C ∧ C = log (n / ε) :=
      ⟨_, log_nonneg (by rw [le_div_iff₀ hε]; linarith), rfl⟩
    obtain ⟨δ, hδ, hδdef⟩ : ∃ δ, 0 < δ ∧ δ = η * (1 / n * (ε / n) * γ) :=
      ⟨_, by positivity, rfl⟩
    -- at every step some other answer has probability at least `ε / n`
    have hpig : ∀ t, ∃ b, b ≠ a ∧ ε / n ≤ softmax (θ t) b := by
      intro t
      by_contra hno
      push Not at hno
      have h1 : ∑ y ∈ univ.erase a, softmax (θ t) y ≤ ∑ _y ∈ univ.erase a, ε / n :=
        sum_le_sum fun y hy => (hno y (ne_of_mem_erase hy)).le
      rw [sum_const, card_erase_of_mem (mem_univ a), card_univ, nsmul_eq_mul] at h1
      have h2 := add_sum_erase univ (softmax (θ t)) (mem_univ a)
      rw [sum_softmax] at h2
      have h3 : ((Fintype.card Y - 1 : ℕ) : ℝ) * (ε / n) ≤ ε := by
        have : ((Fintype.card Y - 1 : ℕ) : ℝ) ≤ n := by
          rw [hn]
          exact_mod_cast Nat.sub_le _ _
        calc ((Fintype.card Y - 1 : ℕ) : ℝ) * (ε / n) ≤ n * (ε / n) := by gcongr
          _ = ε := by field_simp
      have := hne t
      linarith
    -- the potential: the sum of the gaps, each capped at `C + δ`
    have hstep : ∀ t, ∑ y, min (θ t a - θ t y) (C + δ) + δ ≤
        ∑ y, min (θ (t + 1) a - θ (t + 1) y) (C + δ) := by
      intro t
      obtain ⟨b, hba, hb⟩ := hpig t
      have hgb : θ t a - θ t b ≤ C := by
        have e : θ t a - θ t b = log (softmax (θ t) a) - log (softmax (θ t) b) := by
          rw [log_softmax, log_softmax]
          ring
        have h1 : log (softmax (θ t) a) ≤ 0 :=
          log_nonpos (softmax_pos _ _).le (softmax_le_one _ _)
        have h2 : log (ε / n) ≤ log (softmax (θ t) b) := log_le_log (by positivity) hb
        have h3 : log (n / ε) = -log (ε / n) := by rw [← log_inv, inv_div]
        rw [e, hCdef, h3]
        linarith
      have hinc : θ t a - θ t b + δ ≤ θ (t + 1) a - θ (t + 1) b := by
        have h := gain_ge (θ t) (hmaxθ t) b
        have hlow : 1 / n * (ε / n) * γ ≤
            softmax (θ t) a * softmax (θ t) b * (θ t a - θ t b) := by
          have h1 := hγle b hba
          have h2 := hgap0 t b
          exact mul_le_mul (mul_le_mul (hpn t) hb (by positivity) (softmax_pos _ _).le)
            (by linarith) hγ.le
            (mul_nonneg (softmax_pos _ _).le (softmax_pos _ _).le)
        have h4 := mul_le_mul_of_nonneg_left (hlow.trans h) hηle
        rw [hθ, hθ, hδdef]
        linarith
      have hle : ∀ y, min (θ t a - θ t y) (C + δ) ≤ min (θ (t + 1) a - θ (t + 1) y) (C + δ) :=
        fun y => min_le_min_right _ (hgap t y)
      have hb' : min (θ t a - θ t b) (C + δ) + δ ≤ min (θ (t + 1) a - θ (t + 1) b) (C + δ) := by
        rw [min_eq_left (by linarith : θ t a - θ t b ≤ C + δ)]
        exact le_min hinc (by linarith)
      rw [← add_sum_erase _ _ (mem_univ b),
        ← add_sum_erase _ (fun y => min (θ (t + 1) a - θ (t + 1) y) (C + δ)) (mem_univ b)]
      have := sum_le_sum fun y (_ : y ∈ univ.erase b) => hle y
      linarith
    have hlow : ∀ t : ℕ, ∑ y, min (θ 0 a - θ 0 y) (C + δ) + t * δ ≤
        ∑ y, min (θ t a - θ t y) (C + δ) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have := hstep t
        push_cast
        linarith
    have hΨ0 : 0 ≤ ∑ y, min (θ 0 a - θ 0 y) (C + δ) :=
      sum_nonneg fun y _ => le_min (sub_nonneg.2 (hmaxθ 0 y)) (by linarith)
    have hup : ∀ t, ∑ y, min (θ t a - θ t y) (C + δ) ≤ n * (C + δ) := by
      intro t
      calc ∑ y, min (θ t a - θ t y) (C + δ) ≤ ∑ _y : Y, (C + δ) :=
            sum_le_sum fun y _ => min_le_right _ _
        _ = n * (C + δ) := by rw [sum_const, card_univ, nsmul_eq_mul]
    obtain ⟨t, ht⟩ := exists_nat_gt (n * (C + δ) / δ)
    rw [div_lt_iff₀ hδ] at ht
    have := hlow t
    have := hup t
    linarith
  rw [tendsto_order]
  refine ⟨fun c hc => ?_, fun c hc => Eventually.of_forall fun t =>
    (softmax_le_one _ _).trans_lt hc⟩
  obtain ⟨t₀, ht₀⟩ := hreach (min ((1 - c) / 2) (1 / 2)) (lt_min (by linarith) (by norm_num))
    ((min_le_right _ _).trans_lt (by norm_num))
  have hc' : c < 1 - min ((1 - c) / 2) (1 / 2) := by
    have := min_le_left ((1 - c) / 2) (1 / 2)
    linarith
  exact eventually_atTop.2 ⟨t₀, fun t ht => hc'.trans_le (ht₀.trans (hmono ht))⟩

/-- **A right answer written in two ways with probability $3/10$ each loses to a wrong answer of
probability $4/10$.** Take three answers: $0$ and $1$, the right answer written in two ways ("7"
and "seven"), and $2$, a wrong answer ("8"), with the logits $\theta_0 = (\log 3, \log 3, \log 4)$,
so that $\pi_0 = (3/10, 3/10, 4/10)$. Let $\eta > 0$ and
$\theta_{t+1}(b) = \theta_t(b) + \eta\, \pi_t(b)(\log \pi_t(b) + H(\pi_t))$ for every $t$ and $b$,
where $\pi_t = \mathrm{softmax}(\theta_t)$ and $H(\pi) = -\sum_y \pi(y) \log \pi(y)$. Then the
probability $\pi_t(0) + \pi_t(1)$ of a right answer:

1. is $3/5$ at $t = 0$;
2. does not increase in $t$;
3. tends to $0$ as $t \to \infty$.

Source: derived here, with its proof. -/
theorem right_answer_written_two_ways {η : ℝ} (hη : 0 < η) (θ : ℕ → Fin 3 → ℝ)
    (h0 : θ 0 = ![log 3, log 3, log 4])
    (hθ : ∀ t a, θ (t + 1) a = θ t a +
      η * (softmax (θ t) a * (log (softmax (θ t) a) + ∑ y, negMulLog (softmax (θ t) y)))) :
    softmax (θ 0) 0 + softmax (θ 0) 1 = 3 / 5 ∧
      Antitone (fun t => softmax (θ t) 0 + softmax (θ t) 1) ∧
      Tendsto (fun t => softmax (θ t) 0 + softmax (θ t) 1) atTop (𝓝 0) := by
  have hacc : ∀ t, softmax (θ t) 0 + softmax (θ t) 1 = 1 - softmax (θ t) 2 := by
    intro t
    have := sum_softmax (θ t)
    rw [Fin.sum_univ_three] at this
    linarith
  have hl : log 3 < log 4 := log_lt_log (by norm_num) (by norm_num)
  have hle : ∀ b, θ 0 b ≤ θ 0 2 := by
    intro b
    fin_cases b <;> simp [h0, hl.le]
  have hlt : ∀ b, b ≠ 2 → θ 0 b < θ 0 2 := by
    intro b hb
    fin_cases b <;> simp_all
  refine ⟨?_, fun s t hst => ?_, ?_⟩
  · have e4 : exp (log 4) = 4 := exp_log (by norm_num)
    simp only [softmax, h0, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, exp_log (by norm_num : (0 : ℝ) < 3)]
    simp only [Matrix.cons_val_zero, Function.comp, Fin.succ_zero_eq_one, Matrix.cons_val_one, e4]
    norm_num
  · simp only [hacc]
    have := (most_likely_answer_locks_in hη.le θ hθ hle).2.2 hst
    linarith
  · have h := (tendsto_most_likely_answer hη θ hθ hlt).const_sub 1
    rw [sub_self] at h
    exact h.congr fun t => (hacc t).symm

end Cslib.MachineLearning.VerifiableRewards.EntropyMinimization
