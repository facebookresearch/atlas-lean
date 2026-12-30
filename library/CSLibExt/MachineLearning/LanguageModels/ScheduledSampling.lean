/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scheduled sampling on sequences of two tokens

Scheduled sampling trains a sequence model partly on its own predictions. On two tokens, with a
first-token law $q_1$ of the model and a rate $0 \le \varepsilon \le 1$, the second token of the
data is predicted after the first token of the data with probability $1 - \varepsilon$, and after an
independent draw from $q_1$ with probability $\varepsilon$, so that training looks more like
generation. Below, $q_1$ may be any fixed nonnegative weights. Which second-token law does this loss
favour? Take two-token sequences over finite alphabets, hold the model's first-token weights $q_1$
fixed while the second token is trained (no gradient passes through the sampling), and fix the rate
$0 \le \varepsilon \le 1$. Then the loss is a cross-entropy against the weights
$(1 - \varepsilon)\,p(a, b) + \varepsilon\, q_1(a)\, p_2(b)$, no second-token law with positive
entries has a smaller loss than the normalized weights, and only a law equal to them at every
context of positive weight has no larger loss. When $q_1$ is the first-token law of the data, the
normalized weights give the joint law $(1 - \varepsilon)\,p + \varepsilon\, p_1 \otimes p_2$; at
$\varepsilon = 1$ it is the product of the marginals.

Throughout, $\alpha$ and $\beta$ are finite sets of first and second tokens; $p(a, b) \ge 0$ is the
data law, of total mass $1$, with marginals $p_1(a) = \sum_b p(a, b)$ and $p_2(b) = \sum_a p(a, b)$;
$q_1 \ge 0$ are the weights of the model's first token; and a second-token model $q_2(b \mid a)$ is
a law on $\beta$ with positive weights for every context $a$. The loss of $q_2$ is
$$
L(q_2) = \sum_{a, b} p(a, b) \Bigl[(1 - \varepsilon)\bigl(-\log q_2(b \mid a)\bigr) +
\varepsilon \sum_x q_1(x) \bigl(-\log q_2(b \mid x)\bigr)\Bigr],
$$
and the weight of a context $a$ is $W(a) = (1 - \varepsilon)\, p_1(a) + \varepsilon\, q_1(a)$.

* `loss` and `target`: the loss $L$ and the target ratio
  $q^*(b \mid a) = \bigl((1 - \varepsilon)\, p(a, b) + \varepsilon\, q_1(a)\, p_2(b)\bigr) / W(a)$,
  for weights $p$ and $q_1$ and a real $\varepsilon$; $q^*(b \mid a) = 0$ where $W(a) = 0$.
* `loss_target_le`: for a data law $p$, weights $q_1 \ge 0$ and $0 \le \varepsilon \le 1$, the loss
  is the cross-entropy against these weights; $q^*(\cdot \mid a)$ is a law at every context with
  $W(a) > 0$; no second-token law with positive entries has a smaller loss than $q^*$; and every
  such law with no larger loss equals $q^*$ at every context with $W(a) > 0$.
* `target_joint_law`: for $p \ge 0$, $q_1 = p_1$ and every real $\varepsilon$,
  $p_1(a)\, q^*(b \mid a) = (1 - \varepsilon)\, p(a, b) + \varepsilon\, p_1(a)\, p_2(b)$, which is
  $p_1(a)\, p_2(b)$ at $\varepsilon = 1$.
* `copy_task`: on the copy task over $K \ge 1$ symbols, where the second token repeats a first token
  drawn uniformly, with $q_1$ uniform and every real $\varepsilon$,
  $q^*(a \mid a) = 1 - \varepsilon + \varepsilon / K$ and $q^*(b \mid a) = \varepsilon / K$ for
  $b \ne a$.

**Reading.** For a data law on two-token sequences, first-token weights held fixed and a rate
$0 \le \varepsilon \le 1$, the loss is smallest, at the contexts of positive weight, for the
normalized weights, which in general are not the conditional law of the data; where one of them is
$0$, no second-token law with positive entries reaches the bound. On the copy task over $K \ge 1$
symbols with $q_1(a) = 1/K$, the normalized weights copy with probability $1$ for $\varepsilon = 0$
(teacher forcing); with $K = 10$ and $\varepsilon = 1/4$ they copy with probability $31/40$ and give
$1/40$ to each other symbol (test); for $\varepsilon = 1$ they copy with probability $1/K$.

## References

* S. Bengio, O. Vinyals, N. Jaitly and N. Shazeer, *Scheduled sampling for sequence prediction with
  recurrent neural networks*, Advances in Neural Information Processing Systems 28 (2015).
* F. Huszár, *How (not) to train your generative model: scheduled sampling, likelihood,
  adversary?*, arXiv (2015).
-/

@[expose] public section

namespace Cslib.MachineLearning.ScheduledSampling

open Finset Real

variable {α β : Type*} [Fintype α] [Fintype β]

/-- **The scheduled-sampling loss of a second-token model, with rate $\varepsilon$ and the model's
first-token weights $q_1$ held fixed.** For weights $p(a, b)$ on pairs of tokens, weights $q_1$ on
first tokens, a real $\varepsilon$ and a second-token model $q_2$,
$$
L(q_2) = \sum_{a, b} p(a, b) \Bigl[(1 - \varepsilon)\bigl(-\log q_2(b \mid a)\bigr) +
\varepsilon \sum_x q_1(x) \bigl(-\log q_2(b \mid x)\bigr)\Bigr].
$$
For a data law $p$, a first-token law $q_1$ and $0 \le \varepsilon \le 1$, the second token is
predicted with probability $1 - \varepsilon$ after the first token of the data and with probability
$\varepsilon$ after a first token drawn from $q_1$, independently of the data. Lean's $\log 0 = 0$
gives $-\log 0 = 0$.

Source: the training objective of S. Bengio, O. Vinyals, N. Jaitly and N. Shazeer, *Scheduled
sampling for sequence prediction with recurrent neural networks*, Advances in Neural Information
Processing Systems 28 (2015), written here for two-token sequences with a fixed rate and the
first-token weights held fixed. -/
noncomputable def loss (p : α → β → ℝ) (q₁ : α → ℝ) (ε : ℝ) (q₂ : α → β → ℝ) : ℝ :=
  ∑ a, ∑ b, p a b * ((1 - ε) * -log (q₂ a b) + ε * ∑ x, q₁ x * -log (q₂ x b))

/-- **The target ratio of the scheduled-sampling loss, for a real rate $\varepsilon$ and first-token
weights $q_1$.** For weights $p(a, b)$ on pairs of tokens, with marginals $p_1$ and $p_2$, weights
$q_1$ on first tokens and a real $\varepsilon$,
$$
q^*(b \mid a) = \frac{(1 - \varepsilon)\, p(a, b) + \varepsilon\, q_1(a)\, p_2(b)}
{(1 - \varepsilon)\, p_1(a) + \varepsilon\, q_1(a)},
$$
and $q^*(b \mid a) = 0$ at a context whose denominator is $0$, by Lean's $x / 0 = 0$.

Source: introduced here, as notation. -/
noncomputable def target (p : α → β → ℝ) (q₁ : α → ℝ) (ε : ℝ) (a : α) (b : β) : ℝ :=
  ((1 - ε) * p a b + ε * q₁ a * ∑ x, p x b) / ((1 - ε) * ∑ c, p a c + ε * q₁ a)

-- The inequality of Gibbs, for weights `c` of total `C > 0` and a law `w` with positive entries.
private lemma gibbs {c w : β → ℝ} (hc : ∀ b, 0 ≤ c b) (hC : 0 < ∑ b, c b) (hw : ∀ b, 0 < w b)
    (hw1 : ∑ b, w b = 1) :
    ∑ b, c b * -log (c b / ∑ b', c b') ≤ ∑ b, c b * -log (w b) ∧
      (∑ b, c b * -log (w b) ≤ ∑ b, c b * -log (c b / ∑ b', c b') →
        w = fun b => c b / ∑ b', c b') := by
  set C := ∑ b', c b' with hCdef
  obtain ⟨h1, h2⟩ := Real.sum_mul_log_div_nonneg_eq_zero_iff (fun b => c b / C) w
    (fun b => div_nonneg (hc b) hC.le) (fun b => (hw b).le) (fun b h => absurd h (hw b).ne')
    (by rw [← sum_div, ← hCdef, div_self hC.ne', hw1])
  have key : ∑ b, c b * -log (w b) - ∑ b, c b * -log (c b / C) =
      C * ∑ b, c b / C * log (c b / C / w b) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    rcases (hc b).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [log_div (div_pos hpos hC).ne' (hw b).ne']
      field_simp
      ring
  refine ⟨by linarith [mul_nonneg hC.le h1], fun hle => ?_⟩
  have h0 : ∑ b, c b / C * log (c b / C / w b) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hC) h1
  exact funext fun b => (h2.1 h0 b).symm

/-- **For a data law on pairs of tokens of finite alphabets, first-token weights $q_1 \ge 0$ held
fixed and a rate $0 \le \varepsilon \le 1$, no second-token law with positive entries has a smaller
scheduled-sampling loss than
$q^*(b \mid a) = ((1 - \varepsilon) p(a, b) + \varepsilon q_1(a) p_2(b)) / W(a)$, and every such law
with no larger loss equals $q^*$ at every context of positive weight $W(a)$.** Let $\alpha$ and
$\beta$ be finite sets, $p(a, b) \ge 0$ with $\sum_{a, b} p(a, b) = 1$, with marginals $p_1$ and
$p_2$, let $q_1(a) \ge 0$ for every $a$ and $0 \le \varepsilon \le 1$, and write
$w(a, b) = (1 - \varepsilon)\, p(a, b) + \varepsilon\, q_1(a)\, p_2(b)$ and
$W(a) = (1 - \varepsilon)\, p_1(a) + \varepsilon\, q_1(a)$. Call a second-token model a family
$q_2(b \mid a) > 0$ with $\sum_b q_2(b \mid a) = 1$ for every $a$. Then:

1. for every family $q_2$, $L(q_2) = \sum_{a, b} w(a, b) \bigl(-\log q_2(b \mid a)\bigr)$;
2. for every context $a$ with $W(a) > 0$, $q^*(\cdot \mid a)$ is a law on $\beta$;
3. $L(q^*) \le L(q_2)$ for every second-token model $q_2$;
4. every second-token model $q_2$ with $L(q_2) \le L(q^*)$ satisfies
   $q_2(\cdot \mid a) = q^*(\cdot \mid a)$ at every context $a$ with $W(a) > 0$.

Lean's $-\log 0 = 0$ enters items 3 and 4 only through the zero entries of $q^*$, at the pairs with
$w(a, b) = 0$; $q^*(\cdot \mid a) = 0$ where $W(a) = 0$.

Source: in substance, that scheduled sampling need not recover the law of the data, already on two
tokens, is due to F. Huszár, *How (not) to train your generative model: scheduled sampling,
likelihood, adversary?*, arXiv (2015); at one context, item 3 is Gibbs' inequality. Derived here:
the bound for two-token sequences at every rate and its equality case at the contexts of positive
weight. -/
theorem loss_target_le (p : α → β → ℝ) (hp : ∀ a b, 0 ≤ p a b) (hp1 : ∑ a, ∑ b, p a b = 1)
    (q₁ : α → ℝ) (hq₁ : ∀ a, 0 ≤ q₁ a) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∀ q₂ : α → β → ℝ, loss p q₁ ε q₂ =
      ∑ a, ∑ b, ((1 - ε) * p a b + ε * q₁ a * ∑ x, p x b) * -log (q₂ a b)) ∧
    (∀ a, 0 < (1 - ε) * ∑ c, p a c + ε * q₁ a →
      (∀ b, 0 ≤ target p q₁ ε a b) ∧ ∑ b, target p q₁ ε a b = 1) ∧
    (∀ q₂ : α → β → ℝ, (∀ a b, 0 < q₂ a b) → (∀ a, ∑ b, q₂ a b = 1) →
      loss p q₁ ε (target p q₁ ε) ≤ loss p q₁ ε q₂) ∧
    (∀ q₂ : α → β → ℝ, (∀ a b, 0 < q₂ a b) → (∀ a, ∑ b, q₂ a b = 1) →
      loss p q₁ ε q₂ ≤ loss p q₁ ε (target p q₁ ε) →
      ∀ a, 0 < (1 - ε) * ∑ c, p a c + ε * q₁ a → q₂ a = target p q₁ ε a) := by
  -- the weight of the pair `(a, b)` in the loss, and the weight of the context `a`
  set w : α → β → ℝ := fun a b => (1 - ε) * p a b + ε * q₁ a * ∑ x, p x b with hwdef
  have hw0 : ∀ a b, 0 ≤ w a b := fun a b => by
    have : 0 ≤ ∑ x, p x b := sum_nonneg fun x _ => hp x b
    have : 0 ≤ 1 - ε := by linarith
    simp only [hwdef]
    have := hp a b
    have := hq₁ a
    positivity
  have hW : ∀ a, ∑ b, w a b = (1 - ε) * ∑ c, p a c + ε * q₁ a := fun a => by
    simp only [hwdef, sum_add_distrib, ← mul_sum]
    rw [sum_comm, hp1, mul_one]
  have htarget : ∀ a b, target p q₁ ε a b = w a b / ∑ b', w a b' := fun a b => by
    rw [hW]
    rfl
  -- the loss is the cross-entropy of `q₂` against the weights `w`
  have h1 : ∀ q₂ : α → β → ℝ, loss p q₁ ε q₂ = ∑ a, ∑ b, w a b * -log (q₂ a b) := by
    intro q₂
    have e2 : ∑ a, ∑ b, p a b * (ε * ∑ x, q₁ x * -log (q₂ x b)) =
        ∑ x, ∑ b, ε * q₁ x * (∑ a, p a b) * -log (q₂ x b) := by
      calc ∑ a, ∑ b, p a b * (ε * ∑ x, q₁ x * -log (q₂ x b))
          = ∑ a, ∑ b, ∑ x, ε * q₁ x * p a b * -log (q₂ x b) := by
            refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
            rw [mul_sum, mul_sum]
            exact sum_congr rfl fun x _ => by ring
        _ = ∑ b, ∑ a, ∑ x, ε * q₁ x * p a b * -log (q₂ x b) := sum_comm
        _ = ∑ b, ∑ x, ∑ a, ε * q₁ x * p a b * -log (q₂ x b) :=
            sum_congr rfl fun b _ => sum_comm
        _ = ∑ x, ∑ b, ∑ a, ε * q₁ x * p a b * -log (q₂ x b) := sum_comm
        _ = ∑ x, ∑ b, ε * q₁ x * (∑ a, p a b) * -log (q₂ x b) := by
            refine sum_congr rfl fun x _ => sum_congr rfl fun b _ => ?_
            rw [mul_sum, sum_mul]
    simp only [loss, mul_add]
    rw [sum_congr rfl fun a _ => sum_add_distrib, sum_add_distrib, e2, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun b _ => by simp only [hwdef]; ring
  -- context by context, the target does at least as well as any positive law
  have hctx : ∀ q₂ : α → β → ℝ, (∀ a b, 0 < q₂ a b) → (∀ a, ∑ b, q₂ a b = 1) → ∀ a,
      ∑ b, w a b * -log (target p q₁ ε a b) ≤ ∑ b, w a b * -log (q₂ a b) := by
    intro q₂ hq hq1 a
    rcases (sum_nonneg fun b (_ : b ∈ univ) => hw0 a b).eq_or_lt with h0 | hpos
    · have hz : ∀ b, w a b = 0 := fun b =>
        (sum_eq_zero_iff_of_nonneg fun b _ => hw0 a b).1 h0.symm b (mem_univ b)
      simp [hz]
    · simp only [htarget]
      exact (gibbs (hw0 a) hpos (hq a) (hq1 a)).1
  refine ⟨fun q₂ => h1 q₂, fun a ha => ⟨fun b => ?_, ?_⟩, fun q₂ hq hq1 => ?_,
    fun q₂ hq hq1 hle a ha => ?_⟩
  · rw [htarget]
    exact div_nonneg (hw0 a b) (sum_nonneg fun b _ => hw0 a b)
  · simp only [htarget]
    rw [← sum_div, div_self (by rw [hW]; exact ha.ne')]
  · rw [h1, h1]
    exact sum_le_sum fun a _ => hctx q₂ hq hq1 a
  · rw [h1, h1] at hle
    have heq := (sum_eq_sum_iff_of_le fun a (_ : a ∈ univ) => hctx q₂ hq hq1 a).1
      (le_antisymm (sum_le_sum fun a _ => hctx q₂ hq hq1 a) hle) a (mem_univ a)
    have hpos : 0 < ∑ b, w a b := by rw [hW]; exact ha
    have := (gibbs (hw0 a) hpos (hq a) (hq1 a)).2 (by simp only [htarget] at heq; linarith)
    rw [this]
    funext b
    rw [htarget]

/-- **For nonnegative weights $p$ on pairs of tokens of finite alphabets, with marginals $p_1$ and
$p_2$, and the first-token weights $q_1 = p_1$, the target ratio $q^*$ of rate $\varepsilon$
satisfies $p_1(a)\, q^*(b \mid a) = (1 - \varepsilon)\, p(a, b) + \varepsilon\, p_1(a)\, p_2(b)$ for
every real $\varepsilon$, which is $p_1(a)\, p_2(b)$ at $\varepsilon = 1$.** Let $\alpha$ and
$\beta$ be finite sets and $p(a, b) \ge 0$ for all $a, b$, with marginals $p_1$ and $p_2$, and let
$q^*$ be the target ratio for the first-token weights $q_1 = p_1$. Then:

1. for every real $\varepsilon$ and all $a, b$,
   $p_1(a)\, q^*(b \mid a) = (1 - \varepsilon)\, p(a, b) + \varepsilon\, p_1(a)\, p_2(b)$;
2. for $\varepsilon = 1$ and all $a, b$, $p_1(a)\, q^*(b \mid a) = p_1(a)\, p_2(b)$.

For a data law and $0 \le \varepsilon \le 1$, $p_1(a)\, q^*(b \mid a)$ is a law on the pairs, with
the data's law of the first token.

Source: in substance, that scheduled sampling need not recover the law of the data, and gives the
product of the marginals when every first token is drawn from the model, is due to F. Huszár, *How
(not) to train your generative model: scheduled sampling, likelihood, adversary?*, arXiv (2015).
Derived here: the identity for two-token sequences and every real rate. -/
theorem target_joint_law (p : α → β → ℝ) (hp : ∀ a b, 0 ≤ p a b) :
    (∀ (ε : ℝ) a b, (∑ c, p a c) * target p (fun x => ∑ c, p x c) ε a b =
      (1 - ε) * p a b + ε * (∑ c, p a c) * ∑ x, p x b) ∧
    ∀ a b, (∑ c, p a c) * target p (fun x => ∑ c, p x c) 1 a b = (∑ c, p a c) * ∑ x, p x b := by
  have key : ∀ (ε : ℝ) a b, (∑ c, p a c) * target p (fun x => ∑ c, p x c) ε a b =
      (1 - ε) * p a b + ε * (∑ c, p a c) * ∑ x, p x b := by
    intro ε a b
    simp only [target]
    rw [show (1 - ε) * ∑ c, p a c + ε * ∑ c, p a c = ∑ c, p a c by ring]
    rcases (sum_nonneg fun c (_ : c ∈ univ) => hp a c).eq_or_lt with h0 | hpos
    · have hz : p a b = 0 :=
        (sum_eq_zero_iff_of_nonneg fun c _ => hp a c).1 h0.symm b (mem_univ b)
      rw [← h0, hz]
      ring
    · field_simp
  exact ⟨key, fun a b => by rw [key]; ring⟩

/-- **On the copy task over $K \ge 1$ symbols, with uniform first-token weights and every real rate
$\varepsilon$, the normalized weights repeat the first token with weight
$1 - \varepsilon + \varepsilon / K$ and give $\varepsilon / K$ to each other symbol.** Let
$K \ge 1$, let $p(a, b) = 1/K$ if $a = b$ and $0$ otherwise on $\{0, \dots, K - 1\}^2$, let
$q_1(a) = 1/K$ for every $a$, and let $\varepsilon$ be real. Then the normalized weights satisfy
$q^*(b \mid a) = 1 - \varepsilon + \varepsilon / K$ if $a = b$ and $q^*(b \mid a) = \varepsilon / K$
if $a \ne b$. For $0 \le \varepsilon \le 1$ they are probabilities.

Source: derived here. -/
theorem copy_task {K : ℕ} (hK : 0 < K) (ε : ℝ) (a b : Fin K) :
    target (fun x y : Fin K => if x = y then 1 / (K : ℝ) else 0) (fun _ => 1 / (K : ℝ)) ε a b =
      if a = b then 1 - ε + ε / K else ε / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  simp only [target, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  split_ifs <;> field_simp <;> ring

end Cslib.MachineLearning.ScheduledSampling
