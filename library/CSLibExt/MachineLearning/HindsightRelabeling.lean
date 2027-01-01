/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteProbability

/-!
# Imitating relabeled attempts

An agent tries to reach goals. A failed attempt is relabeled: the outcome $g$ that it did reach is
written down as if it had been the goal, and the policy for $g$ imitates the actions that led to
$g$. With $m$ the law of the actions in the data and $P(g \mid a)$ the probability that the action
$a$ reaches $g$, this gives the relabeled policy $\pi^+(a \mid g) = m(a) P(g \mid a) / \sum_b m(b)
P(g \mid b)$. When the denominator is positive, this is the posterior probability of the action
given that $g$ was reached; otherwise the weight is $0$. Does it learn to reach goals? The data for
the goal $g$ keep only the attempts that ended in $g$, so luck and skill are not separated. The
setting is one decision, with exact expectations over the data law: no sampling and no function
approximation.

* **Improvement over the data.** For a nonnegative data law $m$ of sum $1$ and a goal reached with
  probability $p_m(g) > 0$, the relabeled policy succeeds at $g$ with probability $p_m(g) +
  \mathrm{Var}_m(P(g \mid \cdot)) / p_m(g) \ge p_m(g)$, with equality exactly when $P(g \mid \cdot)$
  is constant on the support of $m$.
* **At most the best action in the data.** For $m \ge 0$, $P(g \mid \cdot) \ge 0$ and $p_m(g) > 0$,
  the relabeled policy succeeds at most as often as the best action in the data, with equality
  exactly when every action that can reach the goal in the data is best.
* **Without noise.** If every action reaches the goal $g$ surely or never, the relabeled policy
  reaches $g$ with probability $1$ whenever the data reached it.
* **With noise.** With $n \ge 2$ actions and goals, the action $a_i$ reaching $g_i$ with
  probability $1 - \varepsilon$ and each other goal with probability $\varepsilon / (n - 1)$, and
  the data of each round collected with goals drawn uniformly and the relabeled policy of the
  previous round, relabeling again and again from uniform data stays at probability matching: at
  every round the policy plays each action with the probability that it leads to the goal, and
  succeeds with probability $(1 - \varepsilon)^2 + \varepsilon^2 / (n - 1)$. Always playing $a_j$
  for $g_j$ succeeds with probability $1 - \varepsilon$, which is strictly larger when
  $0 < \varepsilon < 1 - 1/n$.

## Statements

* `success_relabeledPolicy`: the improvement over the data.
* `success_relabeledPolicy_le`: at most the best action in the data.
* `success_relabeledPolicy_eq_one`: without noise.
* `relabelRounds_noisy`: with noise, probability matching at every round.

## Proof

The relabeled policy succeeds at $g$ with probability
$\mathbb{E}_m[P(g \mid \cdot)^2] / \mathbb{E}_m[P(g \mid \cdot)]$, which is the mean plus the
variance divided by the mean; without noise $P^2 = P$. Its difference with an upper bound $c$ is
$\sum_a \pi^+(a \mid g)(P(g \mid a) - c) \le 0$. In the noisy example the rows and the columns of
the outcome probabilities sum to $1$, so from uniform data the relabeled policy is the column of the
outcome probabilities and the next data law is uniform again.

## References

* M. Andrychowicz and others, *Hindsight Experience Replay*, NIPS 2017 (not read; unverified): the
  relabeling of an attempt by the outcome it reached.
* D. Ghosh and others, *Learning to Reach Goals via Iterated Supervised Learning*, ICLR 2021 (not
  read; unverified): imitating relabeled attempts again and again, with the data of each round
  collected by the policy of the previous round.
* B. Eysenbach and others, *Imitating Past Successes can be Very Suboptimal*, NeurIPS 2022 (not
  read; unverified): imitating attempts relabeled by their outcome when the outcomes are random.
-/

@[expose] public section

open Finset MathlibExt.Probability.FiniteProbability

namespace Cslib.MachineLearning.HindsightRelabeling

variable {A G : Type*} [Fintype A]

/-- **Policy that imitates attempts relabeled by their outcome.** Let $A$ be a finite set of actions
and $G$ a set of goals, $m(a)$ real weights of the actions in the data and $P(g \mid a)$ real
outcome weights. For the goal $g$, the weight of action $a$ is $m(a)\, P(g \mid a) / \sum_b m(b)\,
P(g \mid b)$, read as $0$ when the denominator is $0$. When $m$ is a probability law, $P(g \mid a)$
is the probability that action $a$ reaches $g$ and the denominator is positive, this is the
conditional probability of $a$ given that $g$ was reached.

Source: M. Andrychowicz and others, *Hindsight Experience Replay*, NIPS 2017 (not read; unverified),
for the relabeling, and D. Ghosh and others, *Learning to Reach Goals via Iterated Supervised
Learning*, ICLR 2021 (not read; unverified), for the imitation of relabeled attempts; adapted: here
for one decision, with exact expectations. -/
noncomputable def relabeledPolicy (m : A → ℝ) (P : A → G → ℝ) (g : G) (a : A) : ℝ :=
  m a * P a g / ∑ b, m b * P b g

/-- **Action weights in rounds of relabeling.** Let $A$ be a finite set of actions, $G$ a finite set
of goals, $P(g \mid a)$ real numbers and $m_0$ real weights of the actions. Let $m_{t+1}(a) =
\frac{1}{|G|} \sum_g \pi^+_t(a \mid g)$, where $\pi^+_t(a \mid g) = m_t(a) P(g \mid a) / \sum_b
m_t(b) P(g \mid b)$, read as $0$ when the denominator is $0$, and $1/|G|$ is read as $0$ when $G$ is
empty. When $G$ is nonempty and each $\pi^+_t(\cdot \mid g)$ is a probability law, this gives the
action law obtained by drawing a goal uniformly and using the relabeled policy of the previous
round.

Source: D. Ghosh and others, *Learning to Reach Goals via Iterated Supervised Learning*, ICLR 2021
(not read; unverified), for collecting the data of each round with the policy of the previous round;
adapted: here for one decision, with uniform goals and exact expectations. -/
noncomputable def relabelRounds [Fintype G] (P : A → G → ℝ) (m₀ : A → ℝ) : ℕ → A → ℝ
  | 0 => m₀
  | t + 1 => fun a ↦ (∑ g, relabeledPolicy (relabelRounds P m₀ t) P g a) / Fintype.card G

/-- **Noisy outcomes of $n$ actions on $n$ goals.** For $n \in \mathbb{N}$ and a real number
$\varepsilon$, the action $i$ reaches the goal $j$ with the weight $1 - \varepsilon$ if $i = j$ and
$\varepsilon / (n - 1)$ otherwise, where $x / 0$ is read as $0$.

Source: introduced here. -/
noncomputable def noisyOutcome (n : ℕ) (ε : ℝ) : Fin n → Fin n → ℝ :=
  fun i j ↦ if i = j then 1 - ε else ε / (n - 1)

/-! ### The success of the relabeled policy -/

-- The probability that the data reach `g` is the expectation of `P (·, g)` under `m`.
private theorem sum_mul_eq_expectation (m : A → ℝ) (P : A → G → ℝ) (g : G) :
    ∑ b, m b * P b g = expectation m (fun a ↦ P a g) := rfl

-- The success of the relabeled policy is `E_m[P²] / E_m[P]`.
private theorem success_eq_div (m : A → ℝ) (P : A → G → ℝ) (g : G) :
    expectation (relabeledPolicy m P g) (fun a ↦ P a g) =
      expectation m (fun a ↦ P a g ^ 2) / expectation m (fun a ↦ P a g) := by
  simp only [expectation, relabeledPolicy, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

-- The variance vanishes exactly when the variable is constant on the support of the weights.
private theorem variance_eq_zero_iff {m X : A → ℝ} (hm0 : ∀ a, 0 ≤ m a) (hm1 : ∑ a, m a = 1) :
    variance m X = 0 ↔ ∃ c, ∀ a, m a ≠ 0 → X a = c := by
  constructor
  · intro h
    refine ⟨expectation m X, fun a ha ↦ ?_⟩
    have hterm : m a * (X a - expectation m X) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (hm0 b) (sq_nonneg (X b - expectation m X))).1 h a (mem_univ a)
    rcases mul_eq_zero.1 hterm with h1 | h1
    · exact absurd h1 ha
    · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  · rintro ⟨c, hc⟩
    have hE : expectation m X = c := by
      have : expectation m X = expectation m (fun _ ↦ c) :=
        Finset.sum_congr rfl fun a _ ↦ by
          by_cases ha : m a = 0
          · rw [ha, zero_mul, zero_mul]
          · rw [hc a ha]
      rw [this, expectation_const hm1]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    change m a * (X a - expectation m X) ^ 2 = 0
    by_cases ha : m a = 0
    · rw [ha, zero_mul]
    · rw [hc a ha, hE, sub_self]
      ring

/-! ### The theorems -/

/-- **For a nonnegative data law of sum $1$ and a goal reached by the data with positive
probability, imitating the attempts that reached the goal succeeds at least as often as the data, by
the variance of the success probability over the data law divided by its mean.** Let $A$ be a finite
set of actions and $G$ a set of goals, $P(g \mid a)$ the probability that the action $a$ reaches the
goal $g$, and $m$ a law of the actions in the data, with $m(a) \ge 0$. Imitating the attempts that
reached the goal $g$ gives the relabeled policy $\pi^+(a \mid g) = m(a) P(g \mid a) / p_m(g)$, where
$p_m(g) = \sum_b m(b) P(g \mid b)$ is the probability that the data reach $g$; a law $q$ of the
actions succeeds at $g$ with probability $\sum_a q(a) P(g \mid a)$. Assume that $m$ sums to $1$ and
that $p_m(g) > 0$. Then:

1. the relabeled policy succeeds at $g$ with probability $p_m(g) + \mathrm{Var}_m / p_m(g)$, where
   $\mathrm{Var}_m = \sum_a m(a) (P(g \mid a) - p_m(g))^2$ is the variance of $P(g \mid \cdot)$
   under $m$;
2. this is at least $p_m(g)$, the success probability of the data;
3. equality holds exactly when $P(g \mid \cdot)$ is constant on the support of $m$.

Source: derived here. The relabeling of an attempt by the outcome it reached is from M. Andrychowicz
and others, *Hindsight Experience Replay*, NIPS 2017 (not read; unverified); imitating relabeled
attempts again and again, with the data of each round collected by the policy of the previous round,
is the method of D. Ghosh and others, *Learning to Reach Goals via Iterated Supervised Learning*,
ICLR 2021 (not read; unverified). -/
theorem success_relabeledPolicy (m : A → ℝ) (P : A → G → ℝ) (hm0 : ∀ a, 0 ≤ m a)
    (hm1 : ∑ a, m a = 1) (g : G) (hg : 0 < expectation m (fun a ↦ P a g)) :
    expectation (relabeledPolicy m P g) (fun a ↦ P a g) =
      expectation m (fun a ↦ P a g) +
        variance m (fun a ↦ P a g) / expectation m (fun a ↦ P a g) ∧
    expectation m (fun a ↦ P a g) ≤ expectation (relabeledPolicy m P g) (fun a ↦ P a g) ∧
    (expectation (relabeledPolicy m P g) (fun a ↦ P a g) = expectation m (fun a ↦ P a g) ↔
      ∃ c, ∀ a, m a ≠ 0 → P a g = c) := by
  set E := expectation m (fun a ↦ P a g) with hE
  have hvar := variance_eq_sub hm1 (fun a ↦ P a g)
  have hform : expectation (relabeledPolicy m P g) (fun a ↦ P a g) =
      E + variance m (fun a ↦ P a g) / E := by
    rw [success_eq_div, hvar, ← hE]
    field_simp
    ring
  have hv0 := variance_nonneg hm0 (fun a ↦ P a g)
  refine ⟨hform, ?_, ?_⟩
  · rw [hform]
    have := div_nonneg hv0 hg.le
    linarith
  · rw [hform, ← variance_eq_zero_iff hm0 hm1]
    constructor
    · intro h
      have h' : variance m (fun a ↦ P a g) / E = 0 := by linarith
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' hg.ne'
    · intro h
      rw [h, zero_div, add_zero]

/-- **For nonnegative data weights, nonnegative success probabilities and a goal reached by the data
with positive probability, the relabeled policy succeeds at most as often as the best action in the
data, with equality exactly when every action that can reach the goal in the data is best.** Let $A$
be a finite set of actions and $G$ a set of goals, $P(g \mid a)$ the probability that the action $a$
reaches the goal $g$, and $m$ a law of the actions in the data, with $m(a) \ge 0$. Imitating the
attempts that reached the goal $g$ gives the relabeled policy $\pi^+(a \mid g) = m(a) P(g \mid a) /
p_m(g)$, where $p_m(g) = \sum_b m(b) P(g \mid b)$ is the probability that the data reach $g$; a law
$q$ of the actions succeeds at $g$ with probability $\sum_a q(a) P(g \mid a)$. Assume that $P(g \mid
a) \ge 0$ for every action $a$ and that $p_m(g) > 0$, and let $c$ be a number with $P(g \mid a) \le
c$ for every action $a$ with $m(a) \ne 0$, for instance the largest $P(g \mid a)$ over the support
of $m$. Then:

1. the relabeled policy succeeds at $g$ with probability at most $c$;
2. equality holds exactly when $P(g \mid a) = c$ for every action $a$ with $m(a) P(g \mid a) > 0$.

Source: derived here. The relabeling of an attempt by the outcome it reached is from M. Andrychowicz
and others, *Hindsight Experience Replay*, NIPS 2017 (not read; unverified); imitating relabeled
attempts again and again, with the data of each round collected by the policy of the previous round,
is the method of D. Ghosh and others, *Learning to Reach Goals via Iterated Supervised Learning*,
ICLR 2021 (not read; unverified). -/
theorem success_relabeledPolicy_le (m : A → ℝ) (P : A → G → ℝ) (hm0 : ∀ a, 0 ≤ m a) (g : G)
    (hP : ∀ a, 0 ≤ P a g) (hg : 0 < expectation m (fun a ↦ P a g)) (c : ℝ)
    (hc : ∀ a, m a ≠ 0 → P a g ≤ c) :
    expectation (relabeledPolicy m P g) (fun a ↦ P a g) ≤ c ∧
    (expectation (relabeledPolicy m P g) (fun a ↦ P a g) = c ↔
      ∀ a, m a * P a g ≠ 0 → P a g = c) := by
  set E := expectation m (fun a ↦ P a g) with hE
  -- the relabeled policy is a probability vector
  have hsum : ∑ a, relabeledPolicy m P g a = 1 := by
    simp only [relabeledPolicy, ← Finset.sum_div, sum_mul_eq_expectation, ← hE]
    exact div_self hg.ne'
  have hnn : ∀ a, 0 ≤ relabeledPolicy m P g a := fun a ↦
    div_nonneg (mul_nonneg (hm0 a) (hP a)) (by rw [sum_mul_eq_expectation]; exact hg.le)
  have hdiff : expectation (relabeledPolicy m P g) (fun a ↦ P a g) - c =
      ∑ a, relabeledPolicy m P g a * (P a g - c) := by
    simp only [expectation, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  have hterm : ∀ a, relabeledPolicy m P g a * (P a g - c) ≤ 0 := fun a ↦ by
    by_cases ha : m a = 0
    · simp [relabeledPolicy, ha]
    · exact mul_nonpos_of_nonneg_of_nonpos (hnn a) (by linarith [hc a ha])
  have hle : ∑ a, relabeledPolicy m P g a * (P a g - c) ≤ 0 :=
    Finset.sum_nonpos fun a _ ↦ hterm a
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h a ha
    have hz : ∑ a, relabeledPolicy m P g a * (P a g - c) = 0 := by linarith
    have hneg : ∑ a, -(relabeledPolicy m P g a * (P a g - c)) = 0 := by
      rw [Finset.sum_neg_distrib, hz, neg_zero]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ neg_nonneg.2 (hterm b)).1 hneg a
      (mem_univ a)
    have hpos : relabeledPolicy m P g a ≠ 0 := by
      simp only [relabeledPolicy, sum_mul_eq_expectation, ← hE]
      exact div_ne_zero ha hg.ne'
    rcases mul_eq_zero.1 (neg_eq_zero.1 this) with h1 | h1
    · exact absurd h1 hpos
    · linarith
  · intro h
    have hz : ∑ a, relabeledPolicy m P g a * (P a g - c) = 0 := Finset.sum_eq_zero fun a _ ↦ by
      by_cases ha : m a * P a g = 0
      · simp [relabeledPolicy, ha]
      · rw [h a ha, sub_self, mul_zero]
    linarith

/-- **When every action reaches the goal surely or never, the relabeled policy reaches with
probability $1$ every goal that the data reached with positive probability.** Let $A$ be a finite
set of actions and $G$ a set of goals, $P(g \mid a)$ the probability that the action $a$ reaches the
goal $g$, and $m$ a law of the actions in the data, with $m(a) \ge 0$. Imitating the attempts that
reached the goal $g$ gives the relabeled policy $\pi^+(a \mid g) = m(a) P(g \mid a) / p_m(g)$, where
$p_m(g) = \sum_b m(b) P(g \mid b)$ is the probability that the data reach $g$; a law $q$ of the
actions succeeds at $g$ with probability $\sum_a q(a) P(g \mid a)$. Assume that every action reaches
$g$ surely or never, $P(g \mid a) \in \{0, 1\}$ for every action $a$, and that $p_m(g) > 0$. Then
the relabeled policy succeeds at $g$ with probability $1$.

Source: derived here. The relabeling of an attempt by the outcome it reached is from M. Andrychowicz
and others, *Hindsight Experience Replay*, NIPS 2017 (not read; unverified); imitating relabeled
attempts again and again, with the data of each round collected by the policy of the previous round,
is the method of D. Ghosh and others, *Learning to Reach Goals via Iterated Supervised Learning*,
ICLR 2021 (not read; unverified). -/
theorem success_relabeledPolicy_eq_one (m : A → ℝ) (P : A → G → ℝ) (g : G)
    (hP : ∀ a, P a g = 0 ∨ P a g = 1)
    (hg : 0 < expectation m (fun a ↦ P a g)) :
    expectation (relabeledPolicy m P g) (fun a ↦ P a g) = 1 := by
  have hsq : expectation m (fun a ↦ P a g ^ 2) = expectation m (fun a ↦ P a g) :=
    Finset.sum_congr rfl fun a _ ↦ by rcases hP a with h | h <;> simp [h]
  rw [success_eq_div, hsq, div_self hg.ne']

-- A sum over the indices of the noisy outcomes: the term at `j`, plus `n - 1` equal terms.
private theorem sum_fin_eq_add {n : ℕ} (hn : 1 ≤ n) (j : Fin n) (f : Fin n → ℝ) (c : ℝ)
    (hf : ∀ i, i ≠ j → f i = c) : ∑ i, f i = f j + (n - 1) * c := by
  classical
  rw [← Finset.add_sum_erase _ _ (mem_univ j),
    Finset.sum_congr rfl fun i hi ↦ hf i (Finset.ne_of_mem_erase hi), Finset.sum_const,
    Finset.card_erase_of_mem (mem_univ j), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub hn, Nat.cast_one]

-- The columns of the noisy outcomes sum to `1`.
private theorem sum_noisyOutcome_col {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) (j : Fin n) :
    ∑ i, noisyOutcome n ε i j = 1 := by
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [sum_fin_eq_add (by omega) j _ (ε / (n - 1)) fun i hi ↦ by simp [noisyOutcome, hi]]
  simp only [noisyOutcome, ↓reduceIte]
  field_simp
  ring

-- The rows of the noisy outcomes sum to `1`.
private theorem sum_noisyOutcome_row {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) (i : Fin n) :
    ∑ j, noisyOutcome n ε i j = 1 := by
  have h := sum_noisyOutcome_col hn ε i
  rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [noisyOutcome, eq_comm]

/-- **For $n \ge 2$ noisy actions and goals and uniform data at the start, relabeling again and
again stays at probability matching at every round.** Let $n \ge 2$ be a natural number and
$\varepsilon$ a real number. The identities below hold for every real $\varepsilon$; their
probability interpretation assumes $0 \le \varepsilon \le 1$. There are $n$ actions $a_1, \dots,
a_n$ and $n$ goals $g_1, \dots, g_n$: the action $a_i$ reaches the goal $g_i$ with probability $1 -
\varepsilon$ and each other goal with probability $\varepsilon / (n - 1)$, so that always playing
$a_j$ for $g_j$ succeeds with probability $1 - \varepsilon$. Imitating the attempts that reached the
goal $g$ under a law $m$ of the actions gives the relabeled policy $\pi^+(a \mid g) = m(a) P(g \mid
a) / \sum_b m(b) P(g \mid b)$. The data of each round are collected with goals drawn uniformly and
the relabeled policy of the previous round, so that the law of the actions of round $t + 1$ is
$m_{t+1}(a) = \frac{1}{n} \sum_g \pi^+_t(a \mid g)$, starting from the uniform law $m_0$. Then at
every round $t$:

1. the law $m_t$ of the actions in the data is uniform;
2. the relabeled policy plays $a_i$ for the goal $g_j$ with probability $P(g_j \mid a_i)$, in
   particular $a_j$ with probability $1 - \varepsilon$;
3. it succeeds at every goal with probability $(1 - \varepsilon)^2 + \varepsilon^2 / (n - 1)$;
4. the gap to always playing $a_j$ for $g_j$ is
   $(1 - \varepsilon) - ((1 - \varepsilon)^2 + \varepsilon^2 / (n - 1))$, which equals
   $\varepsilon (1 - \varepsilon n / (n - 1))$;
5. if $0 < \varepsilon < 1 - 1/n$, this success probability is strictly smaller than
   $1 - \varepsilon$, that of always playing $a_j$ for $g_j$, the best action for $g_j$.

Source: derived here. The relabeling of an attempt by the outcome it reached is from M. Andrychowicz
and others, *Hindsight Experience Replay*, NIPS 2017 (not read; unverified); imitating relabeled
attempts again and again, with the data of each round collected by the policy of the previous round,
is the method of D. Ghosh and others, *Learning to Reach Goals via Iterated Supervised Learning*,
ICLR 2021 (not read; unverified). That imitating attempts relabeled by their outcome need not reach
the best policy when the outcomes are random is the subject of B. Eysenbach and others, *Imitating
Past Successes can be Very Suboptimal*, NeurIPS 2022 (not read; unverified). -/
theorem relabelRounds_noisy {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) (t : ℕ) :
    relabelRounds (noisyOutcome n ε) (fun _ ↦ 1 / (n : ℝ)) t = (fun _ ↦ 1 / (n : ℝ)) ∧
    (∀ i j, relabeledPolicy (relabelRounds (noisyOutcome n ε) (fun _ ↦ 1 / (n : ℝ)) t)
      (noisyOutcome n ε) j i = noisyOutcome n ε i j) ∧
    (∀ j, expectation (relabeledPolicy (relabelRounds (noisyOutcome n ε) (fun _ ↦ 1 / (n : ℝ)) t)
      (noisyOutcome n ε) j) (fun i ↦ noisyOutcome n ε i j) = (1 - ε) ^ 2 + ε ^ 2 / (n - 1)) ∧
    (1 - ε) - ((1 - ε) ^ 2 + ε ^ 2 / (n - 1)) = ε * (1 - ε * n / (n - 1)) ∧
    (0 < ε → ε < 1 - 1 / n → (1 - ε) ^ 2 + ε ^ 2 / (n - 1) < 1 - ε) := by
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  -- from the uniform law, the relabeled policy is the column of the outcomes
  have hpol : ∀ i j, relabeledPolicy (fun _ ↦ 1 / (n : ℝ)) (noisyOutcome n ε) j i =
      noisyOutcome n ε i j := by
    intro i j
    have hcol : ∑ b, 1 / (n : ℝ) * noisyOutcome n ε b j = 1 / n := by
      rw [← Finset.mul_sum, sum_noisyOutcome_col hn ε j, mul_one]
    simp only [relabeledPolicy, hcol]
    field_simp
  have hunif : ∀ t, relabelRounds (noisyOutcome n ε) (fun _ ↦ 1 / (n : ℝ)) t =
      fun _ ↦ 1 / (n : ℝ) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      funext a
      simp only [relabelRounds, ih, hpol, Fintype.card_fin, sum_noisyOutcome_row hn ε a]
  refine ⟨hunif t, fun i j ↦ by rw [hunif t, hpol], fun j ↦ ?_, by field_simp; ring, ?_⟩
  · rw [hunif t]
    simp only [expectation, hpol]
    rw [sum_fin_eq_add (by omega) j _ ((ε / (n - 1)) ^ 2) fun i hi ↦ by
      simp [noisyOutcome, hi, sq]]
    simp only [noisyOutcome, ↓reduceIte]
    field_simp
  · intro hε0 hε1
    have hpos : 0 < ε * (1 - ε * n / (n - 1)) := by
      refine mul_pos hε0 ?_
      have h1 : 0 < (n : ℝ) - 1 := by linarith
      rw [sub_pos, div_lt_one h1]
      have : ε * n < n - 1 := by
        have := mul_lt_mul_of_pos_right hε1 (by linarith : (0 : ℝ) < n)
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hn0] at this
        exact this
      linarith
    have e : (1 - ε) - ((1 - ε) ^ 2 + ε ^ 2 / (n - 1)) = ε * (1 - ε * n / (n - 1)) := by
      field_simp
      ring
    linarith

end Cslib.MachineLearning.HindsightRelabeling
