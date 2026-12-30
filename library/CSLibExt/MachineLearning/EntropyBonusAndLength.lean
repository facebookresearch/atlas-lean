/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.SoftmaxBanditGradients
public import CSLibExt.MachineLearning.TokenLevelKL
public import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.Probability.FiniteProbability
import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Entropy bonus and length

To keep a language model diverse one adds to its reward a bonus $\alpha$ times the entropy of its
answers. What does this do to the length of the answers?

An answer is a word of length $l \le H$ over $V$ ordinary tokens, ended by an end token when $l < H$
and cut at $H$, so that there are $V^l$ answers of length $l$. A law $q$ on the answers has the
objective $\mathbb E_q R + \alpha H(q)$, with $R$ the reward, $\alpha > 0$ and $H(q)$ the entropy in
nats.

* `Answer`, `answerLength`: the answers of length at most $H$ over $V$ tokens, and their length.
* `bonusObjective`: the mean reward plus $\alpha$ times the entropy.
* `softmax_maximizes_bonusObjective`: the law proportional to $e^{R/\alpha}$ is the only maximizer.
* `lengthLaw_softmax`: with the reward $r - cl$ of an answer of length $l$, the best law gives the
  length $l$ the probability $z^l / \sum_{j \le H} z^j$, $z = V e^{-c/\alpha}$.
* `meanLength_price`: for $V \ge 1$ tokens and a price $c > \alpha \log V$ per token the mean length
  stays below $z/(1 - z)$ for every $H$; at $c = \alpha \log V$ all lengths are equally likely and
  the mean is $H/2$; for $c < \alpha \log V$ it is at least $H - 1/(z - 1)$, so it grows with $H$
  without bound.
* `equal_rewards_long`: with equal rewards and $V \ge 2$ tokens the best law is uniform on the
  answers, the maximal length has probability more than $1 - 1/V$ and the mean length is at least
  $H - 1/(V - 1)$; for $V = 5$ and $H = 5$ these are $3125/3906 \approx 0.80005$ and
  $6185/1302 \approx 4.75$.
* `entropy_seqLaw_eq_sum`: the entropy of a sequence of tokens is the sum over the prefixes of the
  probability of the prefix times the entropy of the next token.

**Reading.** An entropy bonus on the answers pays $\alpha \log V$ for each further token, whatever
it is worth, in the sense that the length $l$ has the weight $z^l = e^{l(\alpha \log V -
c)/\alpha}$. For $V \ge 1$ tokens, as $H$ grows, the mean length stays bounded exactly when the
price per token is more than $\alpha \log V$. Not claimed: bonuses on the mean entropy per token, KL
penalties to a reference policy, learning dynamics.

## References

* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 4, equation
  (4), with its derivation in Appendix A.1 of the supplementary material (not read; unverified).
* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024,
  Appendix A.1 (not read; unverified).
* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, version of August 26, 2025, §16.3,
  equations (16.5)–(16.6), pp. 315–316 (not read; unverified).
* S. R. S. Varadhan, *Large deviations*, Annals of Probability 36 (2008), Section 2 (not read;
  unverified).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, Theorem
  2.5.1 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.EntropyBonusAndLength

open Finset Real

/-- **Answers of bounded length.** For natural numbers $V$ and $H$, an answer is a word of length
$l \le H$ over an alphabet of $V$ ordinary tokens: a length $l \in \{0, \dots, H\}$ together with a
map from $\{0, \dots, l - 1\}$ to the $V$ tokens. An answer of length $l < H$ stands for the word
followed by an end token, and an answer of length $H$ for a word cut there. There are $V^l$ answers
of length $l$.

Source: introduced here. -/
abbrev Answer (V H : ℕ) := Σ l : Fin (H + 1), Fin l → Fin V

/-- **Length of an answer.** The length of an answer of length $l$ is $l$, the number of its
ordinary tokens.

Source: introduced here. -/
def answerLength {V H : ℕ} (y : Answer V H) : ℕ := y.1

/-- **The set of answers is not empty.** For all numbers $V$ of ordinary tokens and $H$ of the
largest length, $0$ included, the answer without ordinary tokens is an answer.

Source: introduced here. -/
instance instNonemptyAnswer (V H : ℕ) : Nonempty (Answer V H) := ⟨⟨0, Fin.elim0⟩⟩

/-- **Mean reward plus an entropy bonus.** For a finite set $Y$, a reward $R : Y \to \mathbb R$, a
real number $\alpha$ and real weights $q$ on $Y$, the objective is $\sum_y q(y) R(y) + \alpha \sum_y
(-q(y) \log q(y))$, with $0 \log 0 = 0$ and $\log x = \log |x|$ for $x < 0$: for a probability law
$q$, the mean reward plus $\alpha$ times the entropy of $q$ in nats.

Source: introduced here. -/
noncomputable abbrev bonusObjective {Y : Type*} [Fintype Y] (α : ℝ) (R q : Y → ℝ) : ℝ :=
  SoftmaxBandit.regularizedValue α R q

/-- **For $\alpha > 0$ the law proportional to $e^{R/\alpha}$ is the only law that maximizes the
mean reward plus $\alpha$ times the entropy.** Let $Y$ be a nonempty finite set, $R$ a real reward
on $Y$ and $\alpha > 0$, and let the softmax law give $y$ the probability
$e^{R(y)/\alpha} / \sum_{y'} e^{R(y')/\alpha}$. For every probability law $q$ on $Y$:

1. the mean reward plus $\alpha$ times the entropy of $q$ is at most that of the softmax law;
2. it is equal to it exactly when $q$ is the softmax law.

Source: item 1 is the Gibbs variational principle for the uniform law and $R/\alpha$: S. R. S.
Varadhan, *Large deviations*, Annals of Probability 36 (2008), Section 2 (not read; unverified). The
maximizer is known: up to a constant it is the optimal policy of KL-regularized reward maximization
for the uniform reference, R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn,
*Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023,
Section 4, equation (4), with its derivation in Appendix A.1 of the supplementary material (not
read; unverified); M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R.
Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024,
Appendix A.1 (not read; unverified). -/
theorem softmax_maximizes_bonusObjective {Y : Type*} [Fintype Y] [Nonempty Y] {α : ℝ}
    (hα : 0 < α) (R q : Y → ℝ) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1) :
    bonusObjective α R q ≤ bonusObjective α R (softmax fun y => R y / α) ∧
      (bonusObjective α R q = bonusObjective α R (softmax fun y => R y / α) ↔
        q = softmax fun y => R y / α) := by
  have h := Real.softmax_minimizes_entropyRegularizedCost hα (fun y => -R y) q hq0 hq1
  have e : ∀ p : Y → ℝ, Real.entropyRegularizedCost α (fun y => -R y) p =
      -bonusObjective α R p := by
    intro p
    simp only [Real.entropyRegularizedCost, bonusObjective, SoftmaxBandit.regularizedValue,
      sum_add_distrib, ← mul_sum, mul_neg, sum_neg_distrib]
    ring
  have hs : (softmax fun i => -(fun y => -R y) i / α) = softmax fun y => R y / α := by
    simp only [neg_neg]
  rw [e, e, hs] at h
  exact ⟨neg_le_neg_iff.1 h.1, by rw [← neg_inj]; exact h.2⟩

-- A sum over the answers of a function of their length.
private theorem sum_answer_length (V H : ℕ) (g : ℕ → ℝ) :
    ∑ y : Answer V H, g (answerLength y) = ∑ j ∈ range (H + 1), (V : ℝ) ^ j * g j := by
  rw [Fintype.sum_sigma]
  simp only [answerLength, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow]
  exact Fin.sum_univ_eq_sum_range (fun j => (V : ℝ) ^ j * g j) (H + 1)

-- The weight of the answers of length `j` under the price `c`.
private theorem pow_mul_exp (V : ℕ) (α r c : ℝ) (j : ℕ) :
    (V : ℝ) ^ j * exp ((r - c * j) / α) = exp (r / α) * (V * exp (-c / α)) ^ j := by
  rw [mul_pow, ← exp_nat_mul, mul_left_comm, ← exp_add]
  congr 2
  ring

/-- **With the reward $r - cl$ of an answer of length $l$ and an entropy bonus $\alpha > 0$, the
best law gives the length $l$ the probability $z^l / \sum_{j \le H} z^j$, with
$z = V e^{-c/\alpha}$.** Let $V$ and $H$ be natural numbers; an answer is a word of length $l \le H$
over $V$ tokens, $V^l$ of them for each length $l$. For real numbers $\alpha$, $r$ and $c$, let the
law $p$ give each answer of length $l$ the probability proportional to $e^{(r - cl)/\alpha}$ (the
uniform law for $\alpha = 0$, as $x/0 = 0$), and let $z = V e^{-c/\alpha}$. Then:

1. for $l \le H$, the answers of length $l$ have the probability $z^l / \sum_{j=0}^{H} z^j$;
2. the mean length is $\sum_{j=0}^{H} j z^j / \sum_{j=0}^{H} z^j$.

Source: derived here. -/
theorem lengthLaw_softmax (V H : ℕ) (α r c : ℝ) :
    (∀ l ≤ H, ∑ y : Answer V H with answerLength y = l,
        softmax (fun y => (r - c * answerLength y) / α) y =
      (V * exp (-c / α)) ^ l / ∑ j ∈ range (H + 1), (V * exp (-c / α)) ^ j) ∧
    ∑ y : Answer V H, softmax (fun y => (r - c * answerLength y) / α) y * answerLength y =
      (∑ j ∈ range (H + 1), j * (V * exp (-c / α)) ^ j) /
        ∑ j ∈ range (H + 1), (V * exp (-c / α)) ^ j := by
  set z := (V : ℝ) * exp (-c / α) with hz
  have hZ : ∑ y : Answer V H, exp ((r - c * answerLength y) / α) =
      exp (r / α) * ∑ j ∈ range (H + 1), z ^ j := by
    rw [sum_answer_length V H fun j => exp ((r - c * j) / α), mul_sum]
    exact sum_congr rfl fun j _ => pow_mul_exp V α r c j
  have hS : 0 < ∑ j ∈ range (H + 1), z ^ j := by
    rw [sum_range_succ']
    exact add_pos_of_nonneg_of_pos (sum_nonneg fun j _ => pow_nonneg (by positivity) _)
      (by simp)
  have he : 0 < exp (r / α) := exp_pos _
  simp only [softmax, hZ]
  constructor
  · intro l hl
    rw [sum_filter]
    have := sum_answer_length V H fun j => if j = l then
      exp ((r - c * j) / α) / (exp (r / α) * ∑ j ∈ range (H + 1), z ^ j) else 0
    rw [this]
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_range, Nat.lt_succ_of_le hl, ↓reduceIte]
    rw [← mul_div_assoc, pow_mul_exp V α r c l]
    field_simp
    rw [hz, neg_div]
  · have := sum_answer_length V H fun j =>
      exp ((r - c * j) / α) / (exp (r / α) * ∑ j ∈ range (H + 1), z ^ j) * j
    rw [this, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← mul_div_assoc, pow_mul_exp V α r c j]
    field_simp
    rw [hz, neg_div]
    ring

-- The weighted sum of the lengths times one minus the ratio.
private theorem sum_mul_pow_mul_one_sub (z : ℝ) (H : ℕ) :
    (∑ j ∈ range (H + 1), j * z ^ j) * (1 - z) =
      ∑ j ∈ range (H + 1), z ^ j - 1 - H * z ^ (H + 1) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ (fun j => (j : ℝ) * z ^ j), add_mul, ih,
      sum_range_succ (fun j => z ^ j) (H + 1)]
    push_cast
    ring

-- The geometric sum times one minus the ratio.
private theorem sum_pow_mul_one_sub (z : ℝ) (H : ℕ) :
    (∑ j ∈ range (H + 1), z ^ j) * (1 - z) = 1 - z ^ (H + 1) := by
  have := geom_sum_mul z (H + 1)
  linarith

-- The mean of the weights `z ^ j`, `j ≤ H`: below `z / (1 - z)` for `0 < z < 1`.
private theorem geomMean_lt {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (H : ℕ) :
    (∑ j ∈ range (H + 1), j * z ^ j) / ∑ j ∈ range (H + 1), z ^ j < z / (1 - z) := by
  have hS : 0 < ∑ j ∈ range (H + 1), z ^ j := sum_pos (fun j _ => pow_pos hz0 j) (by simp)
  have h1 := sum_mul_pow_mul_one_sub z H
  have h2 := sum_pow_mul_one_sub z H
  have hp : 0 < z ^ (H + 1) := pow_pos hz0 _
  rw [div_lt_div_iff₀ hS (by linarith)]
  nlinarith [mul_pos (Nat.cast_add_one_pos H) hp]

-- The mean of the weights `1`, `j ≤ H`, is `H / 2`.
private theorem geomMean_one (H : ℕ) :
    (∑ j ∈ range (H + 1), (j : ℝ) * 1 ^ j) / ∑ j ∈ range (H + 1), (1 : ℝ) ^ j = H / 2 := by
  have h0 := Finset.sum_range_id_mul_two (H + 1)
  rw [Nat.add_sub_cancel] at h0
  have h : (∑ j ∈ range (H + 1), (j : ℝ)) * 2 = (H + 1) * H := by
    have := congrArg (Nat.cast : ℕ → ℝ) h0
    push_cast at this
    linarith
  simp only [one_pow, mul_one, sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp
  linarith

-- The mean of the weights `z ^ j`, `j ≤ H`: at least `H - 1 / (z - 1)` for `z > 1`, with the
-- weight of `H` above `1 - 1 / z`.
private theorem le_geomMean {z : ℝ} (hz : 1 < z) (H : ℕ) :
    H - 1 / (z - 1) ≤ (∑ j ∈ range (H + 1), j * z ^ j) / ∑ j ∈ range (H + 1), z ^ j ∧
      1 - 1 / z < z ^ H / ∑ j ∈ range (H + 1), z ^ j := by
  have hS : 0 < ∑ j ∈ range (H + 1), z ^ j :=
    sum_pos (fun j _ => pow_pos (by linarith) j) (by simp)
  have h1 := sum_mul_pow_mul_one_sub z H
  have h2 := sum_pow_mul_one_sub z H
  have hz1 : 0 < z - 1 := by linarith
  constructor
  · rw [le_div_iff₀ hS, sub_mul, div_mul_eq_mul_div, one_mul, sub_le_iff_le_add,
      ← sub_le_iff_le_add', le_div_iff₀ hz1]
    nlinarith
  · rw [lt_div_iff₀ hS, sub_mul, div_mul_eq_mul_div, one_mul, sub_lt_iff_lt_add,
      ← sub_lt_iff_lt_add', lt_div_iff₀ (by linarith)]
    rw [pow_succ] at h2
    nlinarith

/-- **For $V \ge 1$ tokens and an entropy bonus $\alpha > 0$, a price $c$ per token keeps the mean
length of the best answers below $z/(1 - z)$ for every $H$ when $c > \alpha \log V$, makes it $H/2$
when $c = \alpha \log V$, and at least $H - 1/(z - 1)$ when $c < \alpha \log V$, with
$z = V e^{-c/\alpha}$.** Let $V$ and $H$ be natural numbers; an answer is a word of length $l \le H$
over $V$ tokens, $V^l$ of them for each length $l$. Let $V \ge 1$, $\alpha > 0$, $r$ and $c$ be real
numbers, let the law $p$ give each answer of length $l$ the probability proportional to
$e^{(r - cl)/\alpha}$, and let $z = V e^{-c/\alpha}$. Then the mean length of an answer drawn from
$p$:

1. is less than $z/(1 - z)$ if $c > \alpha \log V$, that is $z < 1$;
2. is $H/2$ if $c = \alpha \log V$, that is $z = 1$, and then all the lengths $0, \dots, H$ have the
   same probability $1/(H + 1)$;
3. is at least $H - 1/(z - 1)$ if $c < \alpha \log V$, that is $z > 1$.

Source: derived here. -/
theorem meanLength_price {V : ℕ} (hV : 1 ≤ V) (H : ℕ) {α : ℝ} (hα : 0 < α) (r c : ℝ) :
    (α * log V < c → ∑ y : Answer V H,
        softmax (fun y => (r - c * answerLength y) / α) y * answerLength y <
      V * exp (-c / α) / (1 - V * exp (-c / α))) ∧
    (c = α * log V → (∀ l ≤ H, ∑ y : Answer V H with answerLength y = l,
        softmax (fun y => (r - c * answerLength y) / α) y = 1 / (H + 1)) ∧ ∑ y : Answer V H,
        softmax (fun y => (r - c * answerLength y) / α) y * answerLength y = H / 2) ∧
    (c < α * log V → H - 1 / (V * exp (-c / α) - 1) ≤ ∑ y : Answer V H,
        softmax (fun y => (r - c * answerLength y) / α) y * answerLength y) := by
  obtain ⟨hL1, hL2⟩ := lengthLaw_softmax V H α r c
  rw [hL2]
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV
  have hz : (V : ℝ) * exp (-c / α) = exp (log V - c / α) := by
    rw [exp_sub, exp_log hV0, neg_div, exp_neg]
    rfl
  have hz0 : 0 < (V : ℝ) * exp (-c / α) := by positivity
  refine ⟨fun h => geomMean_lt hz0 ?_ H, fun h => ?_, fun h => (le_geomMean ?_ H).1⟩
  · rw [hz, exp_lt_one_iff, sub_neg, lt_div_iff₀ hα]
    linarith
  · have h1 : (V : ℝ) * exp (-c / α) = 1 := by
      rw [hz, h, mul_div_cancel_left₀ _ hα.ne', sub_self, exp_zero]
    refine ⟨fun l hl => ?_, ?_⟩
    · rw [hL1 l hl, h1]
      simp
    · rw [h1]
      exact geomMean_one H
  · rw [hz, one_lt_exp_iff, sub_pos, div_lt_iff₀ hα]
    linarith

/-- **With equal rewards, an entropy bonus $\alpha > 0$ and $V \ge 2$ tokens the best law is uniform
on the answers, the maximal length has probability more than $1 - 1/V$, and the mean length is at
least $H - 1/(V - 1)$.** Let $V$ and $H$ be natural numbers; an answer is a word of length $l \le H$
over $V$ tokens, $V^l$ of them for each length $l$. Let $V \ge 2$, let $\alpha$ and $r$ be real
numbers, and let the law $p$ give each answer the probability proportional to $e^{r/\alpha}$. Then:

1. $p$ gives each answer the probability $1/\sum_{j=0}^{H} V^j$;
2. the answers of length $H$ have the probability more than $1 - 1/V$;
3. the mean length is at least $H - 1/(V - 1)$.

Source: derived here. -/
theorem equal_rewards_long {V : ℕ} (hV : 2 ≤ V) (H : ℕ) (α r : ℝ) :
    (∀ y : Answer V H, softmax (fun _ : Answer V H => r / α) y =
      1 / ∑ j ∈ range (H + 1), (V : ℝ) ^ j) ∧
    1 - 1 / (V : ℝ) < ∑ y : Answer V H with answerLength y = H,
      softmax (fun _ : Answer V H => r / α) y ∧
    H - 1 / ((V : ℝ) - 1) ≤ ∑ y : Answer V H,
      softmax (fun _ : Answer V H => r / α) y * answerLength y := by
  have hc : (fun _ : Answer V H => r / α) = fun y => (r - 0 * answerLength y) / α := by
    funext y
    ring_nf
  have hL := lengthLaw_softmax V H α r 0
  simp only [neg_zero, zero_div, exp_zero, mul_one] at hL
  have hV1 : (1 : ℝ) < V := by exact_mod_cast hV
  refine ⟨fun y => ?_, ?_, ?_⟩
  · simp only [softmax, sum_const, card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Answer V H) : ℝ) = ∑ j ∈ range (H + 1), (V : ℝ) ^ j := by
      have := sum_answer_length V H fun _ => 1
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
      exact this
    rw [hcard]
    field_simp
  · rw [hc, hL.1 H le_rfl]
    exact (le_geomMean hV1 H).2
  · rw [hc, hL.2]
    exact (le_geomMean hV1 H).1

-- The relative entropy from the uniform law on a finite type of size `n` is `log n` minus the
-- entropy.
private theorem sum_mul_log_div_inv {α : Type*} [Fintype α] (q : PMF α) {n : ℝ} (hn : 0 < n) :
    ∑ a, (q a).toReal * log ((q a).toReal / n⁻¹) = log n - ∑ a, negMulLog (q a).toReal := by
  have h : ∀ a, (q a).toReal * log ((q a).toReal / n⁻¹) =
      (q a).toReal * log n - negMulLog (q a).toReal := by
    intro a
    by_cases ha : (q a).toReal = 0
    · simp [ha]
    · rw [log_div ha (inv_ne_zero hn.ne'), log_inv, negMulLog]
      ring
  simp only [h, sum_sub_distrib, ← sum_mul,
    MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, one_mul]

/-- **The entropy of a sequence of tokens is the sum, over the prefixes, of the probability of the
prefix times the entropy of the next token.** Let $W$ be a nonempty finite set of tokens and $p$ an
autoregressive policy: for every $t \ge 0$ and every prefix $h \in W^t$, a probability law
$p(\cdot \mid h)$ on $W$. The prefix of length $t$ of a sequence is the sequence of its first $t$
tokens, and the next-token law may depend on the prefix in any way. For $T \ge 0$ let $p_T$ be the
law of the first $T$ tokens, each drawn from the next-token law after the tokens drawn before it,
and $p_t(h)$ the probability that the prefix of length $t$ is $h$. Then, with entropies in nats and
$0 \log 0 = 0$,
$$-\sum_{o \in W^T} p_T(o) \log p_T(o) = \sum_{t=0}^{T-1} \sum_{h \in W^t} p_t(h)
\Bigl(-\sum_{w \in W} p(w \mid h) \log p(w \mid h)\Bigr).$$

An answer of length at most $H$ over $V$ tokens is a sequence of $H$ tokens over the $V$ tokens and
an end token, all its tokens after the first end token being end tokens.

Source: this is the chain rule for the entropy, $H(X_1, \dots, X_T) = \sum_{t=1}^{T} H(X_t \mid X_1,
\dots, X_{t-1})$: T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley,
2006, Theorem 2.5.1 (not read; unverified). For a vocabulary of two tokens it is also stated, for a
word of bits of the form $ZM$ with $Z$ a word of independent identically distributed bits and $M$ an
invertible matrix over $\mathbb{F}_2$, in V. Guruswami, A. Rudra and M. Sudan, *Essential Coding
Theory*, version of August 26, 2025, §16.3, equations (16.5)–(16.6), pp. 315–316 (not read;
unverified). -/
theorem entropy_seqLaw_eq_sum {W : Type*} [Fintype W] [Nonempty W]
    (p : (t : ℕ) → (Fin t → W) → PMF W) (T : ℕ) :
    ∑ o, negMulLog (TokenLevelKL.seqLaw p T o).toReal =
      ∑ t ∈ range T, ∑ h : Fin t → W,
        (TokenLevelKL.seqLaw p t h).toReal * ∑ w, negMulLog (p t h w).toReal := by
  classical
  let _ : MeasurableSpace W := ⊤
  have _ : MeasurableSingletonClass W := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  set u : (t : ℕ) → (Fin t → W) → PMF W := fun _ _ => PMF.uniformFintype W with hu
  have hn : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hu0 : ∀ t (h : Fin t → W) w, u t h w ≠ 0 := fun t h w => by
    simp [hu, PMF.uniformFintype_apply]
  -- the reference law of `T` uniform tokens
  have huT : ∀ (T : ℕ) (o : Fin T → W),
      (TokenLevelKL.seqLaw u T o).toReal = ((Fintype.card W : ℝ) ^ T)⁻¹ := by
    intro T o
    rw [TokenLevelKL.seqLaw_apply]
    simp [hu, PMF.uniformFintype_apply, ENNReal.toReal_inv]
  have hK := TokenLevelKL.klDiv_seqLaw_eq_sum
    (fun t h v hv => absurd hv (hu0 t h v) : ∀ t (h : Fin t → W) v, u t h v = 0 → p t h v = 0) T
  have hfin : ∀ t (h : Fin t → W), TokenLevelKL.seqLaw p t h *
      InformationTheory.klDiv (p t h).toMeasure (u t h).toMeasure ≠ ⊤ := fun t h =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (InformationTheory.klDiv_ne_top
      (InformationTheory.toMeasure_absolutelyContinuous fun w hw => absurd hw (hu0 t h w))
      MeasureTheory.Integrable.of_finite)
  have hL := congrArg ENNReal.toReal hK
  rw [InformationTheory.toReal_klDiv_toMeasure (fun o ho => ?_),
    ENNReal.toReal_sum fun t _ => ENNReal.sum_ne_top.2 fun h _ => hfin t h] at hL
  swap
  · have := huT T o
    rw [ho, ENNReal.toReal_zero] at this
    exact absurd this.symm (inv_ne_zero (pow_ne_zero _ hn.ne'))
  simp only [huT] at hL
  rw [sum_mul_log_div_inv _ (pow_pos hn T), log_pow] at hL
  have hw : ∀ t (h : Fin t → W) w, (u t h w).toReal = ((Fintype.card W : ℝ))⁻¹ := by
    simp [hu, PMF.uniformFintype_apply, ENNReal.toReal_inv]
  have hR : ∀ t ∈ range T, (∑ h : Fin t → W, TokenLevelKL.seqLaw p t h *
      InformationTheory.klDiv (p t h).toMeasure (u t h).toMeasure).toReal =
        log (Fintype.card W) - ∑ h : Fin t → W,
          (TokenLevelKL.seqLaw p t h).toReal * ∑ w, negMulLog (p t h w).toReal := by
    intro t _
    rw [ENNReal.toReal_sum fun h _ => hfin t h]
    have e : ∀ h : Fin t → W, (TokenLevelKL.seqLaw p t h *
        InformationTheory.klDiv (p t h).toMeasure (u t h).toMeasure).toReal =
          (TokenLevelKL.seqLaw p t h).toReal *
            (log (Fintype.card W) - ∑ w, negMulLog (p t h w).toReal) := by
      intro h
      rw [ENNReal.toReal_mul, InformationTheory.toReal_klDiv_toMeasure
        (fun w hw' => absurd hw' (hu0 t h w))]
      simp only [hw]
      rw [sum_mul_log_div_inv _ hn]
    simp only [e, mul_sub, sum_sub_distrib, ← sum_mul,
      MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, one_mul]
  rw [sum_congr rfl hR, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hL
  linarith

end Cslib.MachineLearning.EntropyBonusAndLength
