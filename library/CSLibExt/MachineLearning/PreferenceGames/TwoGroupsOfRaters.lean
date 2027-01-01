/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PreferenceGames.UnregularizedGame
import MathlibExt.Probability.FiniteProbability

/-!
# Two groups of raters can prefer in a circle

The preferences of many raters are pooled, and one reward is fitted to them. Suppose that every
rater follows the Bradley–Terry model exactly, with the reward of the group of raters to which the
rater belongs: a rater of group $i$ prefers the answer $y$ to the answer $y'$ at the prompt $x$ with
the Bradley–Terry probability $\sigma(r_i(x, y) - r_i(x, y'))$, where $\sigma(z) = 1/(1 + e^{-z})$.
If a comparison is answered by a rater of group $i$ with probability $w_i$, the pooled preference of
$y$ over $y'$ is

$$P(x, y, y') = \sum_i w_i\, \sigma(r_i(x, y) - r_i(x, y')).$$

Do the pooled preferences still come from an order of the answers?

* **Two groups of weight $1/2$.** A majority prefers $y$ to $y'$ exactly when
  $r_1(x, y) + r_2(x, y) > r_1(x, y') + r_2(x, y')$. So the majorities order the answers by the mean
  reward, and no circle exists.
* **Two groups of different weights.** For every weight $1/2 < w < 1$ of the first group, there are
  rewards of the two groups on three answers $a, b, c$ with $P(a, b) > 1/2$, $P(b, c) > 1/2$ and
  $P(c, a) > 1/2$: every answer loses to another one. The margins are explicit; for $w = 2/3$,
  $P(a, b) = P(b, c) = 32/63$ and $P(c, a) = 301/555$.
* **What a circle means.** For a preference on three answers whose majorities go in a circle, no
  reward gives it by the Bradley–Terry model. If the preferences of the two orders of each pair sum
  to $1$, as they do for pooled preferences with weights of sum $1$, the preference has exactly one
  von Neumann winner: a probability on the answers that is preferred with probability at least
  $1/2$, on average, to every probability on the answers. It gives each answer a probability
  proportional to the margin of the comparison between the two other answers; for $w = 2/3$ it gives
  $a, b, c$ the probabilities $185/1357$, $987/1357$ and $185/1357$.
* **Three groups of weight $1/3$.** With the rewards $(2, 1, 0) \log 3$, $(0, 2, 1) \log 3$ and
  $(1, 0, 2) \log 3$ on $a, b, c$, the pooled preferences of $a$ over $b$, of $b$ over $c$ and of
  $c$ over $a$ are all $8/15$. This is the Condorcet paradox of three voters with the orders
  $a > b > c$, $b > c > a$ and $c > a > b$, with noise.

**Reading.** Two groups of noisy raters are enough for a circle, for any unequal shares and
suitable rewards of the two groups. Then no single reward represents the pooled preferences, and
the von Neumann winner mixes several answers. Without noise two groups cannot give a circle: if all
raters of a group always answer by the same strict order of the answers, the strict majorities are
those of the larger group when the weights differ, and only the pairs on which the two orders agree
have a strict majority when the weights are equal (not formalized). Nothing is claimed on how often
circles occur, on estimates from finitely many comparisons, or on which policy should be preferred
on other grounds.

## Statements

* `pooledPreference_add_swap`: with weights of sum $1$, the two orders of a pair sum to $1$.
* `pooledPreference_two_equal_groups`: two groups of weight $1/2$.
* `pooledPreference_two_groups_cycle`: two groups of different weights.
* `three_answer_cycle`: a circle on three answers.
* `pooledPreference_examples`: the numbers for $w = 2/3$ and for three groups.

## Proof

For two groups of weight $1/2$, $\sigma(u) + \sigma(v) > 1$ exactly when $u + v > 0$, since
$\sigma(-u) = 1 - \sigma(u)$. The circles are computed exactly. For a circle on three answers, the
conditions that a von Neumann winner is preferred with probability at least $1/2$ to each answer,
multiplied by the three margins, sum to $0$, so each holds with equality.

## References

* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023 (not read;
  unverified), and M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R.
  Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS
  2024 (not read; unverified), for the Bradley–Terry model.
* R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024 (not read; unverified), for the
  preference game.
-/

@[expose] public section

namespace Cslib.MachineLearning.PreferenceGame

open Real (log exp exp_log exp_add sigmoid sigmoid_neg sigmoid_lt_iff sigmoid_zero)
open Cslib.MachineLearning.PreferenceGame.Unregularized

variable {X : Type*}

/-- **Pooled preference of groups of raters.** Let $X$ be a set of prompts, $Y$ a set of answers and
$I$ a finite set of groups of raters. Group $i$ has the reward $r_i : X \times Y \to \mathbb{R}$,
and a rater of group $i$ prefers the answer $y$ to the answer $y'$ at the prompt $x$ with the
Bradley–Terry probability $\sigma(r_i(x, y) - r_i(x, y'))$, where $\sigma(z) = 1/(1 + e^{-z})$. If a
comparison is answered by a rater of group $i$ with probability $w_i$, the pooled preference of $y$
over $y'$ at $x$ is

$$P(x, y, y') = \sum_{i \in I} w_i\, \sigma(r_i(x, y) - r_i(x, y')).$$

The weights $w_i$ may be any real numbers; they are probabilities when they are nonnegative with sum
$1$.

Source: introduced here. Background: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon
and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*,
NeurIPS 2023 (not read; unverified), and M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D.
Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from
Human Preferences*, AISTATS 2024 (not read; unverified), for the Bradley–Terry model. -/
noncomputable def pooledPreference {ι Y : Type*} [Fintype ι] (w : ι → ℝ) (r : ι → X × Y → ℝ)
    (x : X) (y y' : Y) : ℝ :=
  ∑ k, w k * bradleyTerry (r k) x y y'

/-! ### Elementary facts -/

-- The mean of two logistic values exceeds `1/2` exactly when the sum of the arguments is positive.
private theorem half_lt_mean_sigmoid (a b : ℝ) :
    1 / 2 < 1 / 2 * sigmoid a + 1 / 2 * sigmoid b ↔ 0 < a + b := by
  constructor
  · intro h
    have h' : sigmoid (-a) < sigmoid b := by rw [sigmoid_neg]; linarith
    linarith [sigmoid_lt_iff.1 h']
  · intro h
    have h' := sigmoid_lt_iff.2 (show -a < b by linarith)
    rw [sigmoid_neg] at h'
    linarith

/-- **With weights of sum $1$, the pooled preferences of $y$ over $y'$ and of $y'$ over $y$ sum to
$1$.** Let $X$ be a set of prompts, $Y$ a set of answers and $I$ a finite set of groups of raters,
where a rater of the group $i$ with the reward $r_i : X \times Y \to \mathbb{R}$ prefers the answer
$y$ to the answer $y'$ at the prompt $x$ with the Bradley–Terry probability
$\sigma(r_i(x, y) - r_i(x, y'))$, where $\sigma(z) = 1/(1 + e^{-z})$, and let the weights $w_i$ have
sum $1$. Then the pooled preference $P(x, y, y') = \sum_i w_i\, \sigma(r_i(x, y) - r_i(x, y'))$
satisfies $P(x, y, y') + P(x, y', y) = 1$ for every prompt $x$ and answers $y, y'$.

Source: derived here. Background: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and
C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS
2023 (not read; unverified), and M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello,
M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human
Preferences*, AISTATS 2024 (not read; unverified), for the Bradley–Terry model. -/
theorem pooledPreference_add_swap {ι Y : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∑ k, w k = 1) (r : ι → X × Y → ℝ) (x : X) (y y' : Y) :
    pooledPreference w r x y y' + pooledPreference w r x y' y = 1 := by
  rw [pooledPreference, pooledPreference, ← Finset.sum_add_distrib, ← hw]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_add, bradleyTerry_add_bradleyTerry, mul_one]

-- The exponential of twice a logarithm.
private theorem exp_two_mul_log {u : ℝ} (hu : 0 < u) : exp (2 * log u) = u ^ 2 := by
  rw [show 2 * log u = log u + log u by ring, exp_add, exp_log hu]
  ring

/-! ### The theorems -/

/-- **With two groups of weight $1/2$, a majority of the raters prefers $y$ to $y'$ exactly when the
sum of the two rewards is larger at $y$ than at $y'$, so the majorities order the answers and never
go in a circle.** Let $X$ be a set of prompts and $Y$ a set of answers, and let two groups of
raters, each answering a comparison with probability $1/2$, have the rewards
$r_1, r_2 : X \times Y \to \mathbb{R}$; a rater of group $i$ prefers $y$ to $y'$ at the prompt $x$
with probability $\sigma(r_i(x, y) - r_i(x, y'))$, where $\sigma(z) = 1/(1 + e^{-z})$. The pooled
preference is

$$P(x, y, y') = \tfrac12 \sigma(r_1(x, y) - r_1(x, y')) + \tfrac12 \sigma(r_2(x, y) - r_2(x, y')).$$

Then:

1. for every prompt $x$ and answers $y, y'$, $P(x, y, y') > 1/2$ exactly when
   $r_1(x, y) + r_2(x, y) > r_1(x, y') + r_2(x, y')$;
2. there are no prompt $x$ and answers $a, b, c$ with $P(x, a, b) > 1/2$, $P(x, b, c) > 1/2$ and
   $P(x, c, a) > 1/2$.

Source: derived here. Background: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and
C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS
2023 (not read; unverified), and M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello,
M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human
Preferences*, AISTATS 2024 (not read; unverified), for the Bradley–Terry model. -/
theorem pooledPreference_two_equal_groups {Y : Type*} (r₁ r₂ : X × Y → ℝ) :
    (∀ x y y', 1 / 2 < pooledPreference ![1 / 2, 1 / 2] ![r₁, r₂] x y y' ↔
      r₁ (x, y') + r₂ (x, y') < r₁ (x, y) + r₂ (x, y)) ∧
    ∀ x a b c, ¬ (1 / 2 < pooledPreference ![1 / 2, 1 / 2] ![r₁, r₂] x a b ∧
      1 / 2 < pooledPreference ![1 / 2, 1 / 2] ![r₁, r₂] x b c ∧
      1 / 2 < pooledPreference ![1 / 2, 1 / 2] ![r₁, r₂] x c a) := by
  have key : ∀ x y y', 1 / 2 < pooledPreference ![1 / 2, 1 / 2] ![r₁, r₂] x y y' ↔
      r₁ (x, y') + r₂ (x, y') < r₁ (x, y) + r₂ (x, y) := by
    intro x y y'
    simp only [pooledPreference, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      bradleyTerry_eq_sigmoid]
    rw [half_lt_mean_sigmoid]
    constructor <;> intro h <;> linarith
  refine ⟨key, fun x a b c ⟨h1, h2, h3⟩ ↦ ?_⟩
  have := (key x a b).1 h1
  have := (key x b c).1 h2
  have := (key x c a).1 h3
  linarith

/-- **For every weight $1/2 < w < 1$ of the first of two groups of raters there are rewards of the
two groups on three answers $a, b, c$ whose pooled preferences go in a circle: $P(a, b)$, $P(b, c)$
and $P(c, a)$ all exceed $1/2$, with explicit margins.** Let $X$ be a set of prompts, $1/2 < w < 1$,
$s = w/(2w - 1)$ and $t = 2(3w - 1)/(2w - 1)$. On the answers $a, b, c$, at every prompt, let the
first group of raters, which answers a comparison with probability $w$, have the rewards $0$,
$\log s$ and $2 \log s$, and the second group, which answers with probability $1 - w$, the rewards
$2 \log t$, $\log t$ and $0$. A rater of a group with the reward $r$ prefers $y$ to $y'$ with
probability $\sigma(r(y) - r(y'))$, where $\sigma(z) = 1/(1 + e^{-z})$, and $P(y, y')$ is the pooled
preference at a prompt $x$, the sum of these probabilities weighted by $w$ and $1 - w$. Then:

1. $P(a, b) - 1/2 = \frac{(1 - w)(2w - 1)^2}{2(3w - 1)(8w - 3)}$;
2. $P(b, c) - 1/2 = \frac{(1 - w)(2w - 1)^2}{2(3w - 1)(8w - 3)}$;
3. $P(c, a) - 1/2 = A + B$, with $A = \frac{(2w - 1)(1 - w)^2}{2(5w^2 - 4w + 1)}$ and
   $B = \frac{(1 - w)(2w - 1)^2}{40w^2 - 28w + 5}$;
4. $P(a, b) > 1/2$, $P(b, c) > 1/2$ and $P(c, a) > 1/2$.

Source: derived here. Background: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and
C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS
2023 (not read; unverified), and M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello,
M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human
Preferences*, AISTATS 2024 (not read; unverified), for the Bradley–Terry model. -/
theorem pooledPreference_two_groups_cycle {w : ℝ} (hw : 1 / 2 < w) (hw1 : w < 1) (x : X) :
    let s := w / (2 * w - 1)
    let t := 2 * (3 * w - 1) / (2 * w - 1)
    let P := pooledPreference ![w, 1 - w]
      ![fun q ↦ ![0, log s, 2 * log s] q.2, fun q ↦ ![2 * log t, log t, 0] q.2] x
    P 0 1 - 1 / 2 = (1 - w) * (2 * w - 1) ^ 2 / (2 * (3 * w - 1) * (8 * w - 3)) ∧
    P 1 2 - 1 / 2 = (1 - w) * (2 * w - 1) ^ 2 / (2 * (3 * w - 1) * (8 * w - 3)) ∧
    P 2 0 - 1 / 2 = (2 * w - 1) * (1 - w) ^ 2 / (2 * (5 * w ^ 2 - 4 * w + 1)) +
      (1 - w) * (2 * w - 1) ^ 2 / (40 * w ^ 2 - 28 * w + 5) ∧
    1 / 2 < P 0 1 ∧ 1 / 2 < P 1 2 ∧ 1 / 2 < P 2 0 := by
  intro s t P
  have h2w : 0 < 2 * w - 1 := by linarith
  have hs : 0 < s := div_pos (by linarith) h2w
  have ht : 0 < t := div_pos (by linarith) h2w
  have h3w : 0 < 3 * w - 1 := by linarith
  have h8w : 0 < 8 * w - 3 := by linarith
  have h5w : 0 < 5 * w ^ 2 - 4 * w + 1 := by nlinarith [sq_nonneg (5 * w - 2)]
  have h40w : 0 < 40 * w ^ 2 - 28 * w + 5 := by nlinarith [sq_nonneg (20 * w - 7)]
  have h2w' : 2 * w - 1 ≠ 0 := h2w.ne'
  have h3w' : 3 * w - 1 ≠ 0 := h3w.ne'
  have h8w' : 8 * w - 3 ≠ 0 := h8w.ne'
  have h5w' : 5 * w ^ 2 - 4 * w + 1 ≠ 0 := h5w.ne'
  have h40w' : 40 * w ^ 2 - 28 * w + 5 ≠ 0 := h40w.ne'
  have hs' : s * (2 * w - 1) = w := div_mul_cancel₀ w h2w'
  have ht' : t * (2 * w - 1) = 2 * (3 * w - 1) := div_mul_cancel₀ _ h2w'
  -- the preferences of each group, as fractions of `w`
  have e1 : 1 / (1 + s) = (2 * w - 1) / (3 * w - 1) := by
    rw [div_eq_div_iff (by linarith) h3w']
    linear_combination (-1 : ℝ) * hs'
  have e2 : t ^ 2 / (t ^ 2 + t) = 2 * (3 * w - 1) / (8 * w - 3) := by
    rw [div_eq_div_iff (add_pos (pow_pos ht 2) ht).ne' h8w']
    linear_combination t * ht'
  have e3 : s / (s + s ^ 2) = (2 * w - 1) / (3 * w - 1) := by
    rw [div_eq_div_iff (add_pos hs (pow_pos hs 2)).ne' h3w']
    linear_combination (-s) * hs'
  have e4 : t / (t + 1) = 2 * (3 * w - 1) / (8 * w - 3) := by
    rw [div_eq_div_iff (by linarith) h8w']
    linear_combination ht'
  have e5 : s ^ 2 / (s ^ 2 + 1) = w ^ 2 / (5 * w ^ 2 - 4 * w + 1) := by
    rw [div_eq_div_iff (by positivity) h5w']
    linear_combination (s * (2 * w - 1) + w) * hs'
  have e6 : 1 / (1 + t ^ 2) = (2 * w - 1) ^ 2 / (40 * w ^ 2 - 28 * w + 5) := by
    rw [div_eq_div_iff (by positivity) h40w']
    linear_combination (-(t * (2 * w - 1) + 2 * (3 * w - 1))) * ht'
  have hP01 : P 0 1 - 1 / 2 = (1 - w) * (2 * w - 1) ^ 2 / (2 * (3 * w - 1) * (8 * w - 3)) := by
    have : P 0 1 = w * (1 / (1 + s)) + (1 - w) * (t ^ 2 / (t ^ 2 + t)) := by
      simp [P, pooledPreference, bradleyTerry, Fin.sum_univ_two, exp_log hs, exp_log ht,
        exp_two_mul_log ht]
    rw [this, e1, e2, ← mul_div_assoc, ← mul_div_assoc, div_add_div _ _ h3w' h8w',
      div_sub_div _ _ (mul_ne_zero h3w' h8w') two_ne_zero,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h3w' h8w') two_ne_zero)
        (mul_ne_zero (mul_ne_zero two_ne_zero h3w') h8w')]
    ring
  have hP12 : P 1 2 - 1 / 2 = (1 - w) * (2 * w - 1) ^ 2 / (2 * (3 * w - 1) * (8 * w - 3)) := by
    have : P 1 2 = w * (s / (s + s ^ 2)) + (1 - w) * (t / (t + 1)) := by
      simp [P, pooledPreference, bradleyTerry, Fin.sum_univ_two, exp_log hs, exp_log ht,
        exp_two_mul_log hs]
    rw [this, e3, e4, ← mul_div_assoc, ← mul_div_assoc, div_add_div _ _ h3w' h8w',
      div_sub_div _ _ (mul_ne_zero h3w' h8w') two_ne_zero,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h3w' h8w') two_ne_zero)
        (mul_ne_zero (mul_ne_zero two_ne_zero h3w') h8w')]
    ring
  have hP20 : P 2 0 - 1 / 2 = (2 * w - 1) * (1 - w) ^ 2 / (2 * (5 * w ^ 2 - 4 * w + 1)) +
      (1 - w) * (2 * w - 1) ^ 2 / (40 * w ^ 2 - 28 * w + 5) := by
    have : P 2 0 = w * (s ^ 2 / (s ^ 2 + 1)) + (1 - w) * (1 / (1 + t ^ 2)) := by
      simp [P, pooledPreference, bradleyTerry, Fin.sum_univ_two, exp_two_mul_log hs,
        exp_two_mul_log ht]
    rw [this, e5, e6, ← mul_div_assoc, ← mul_div_assoc, div_add_div _ _ h5w' h40w',
      div_sub_div _ _ (mul_ne_zero h5w' h40w') two_ne_zero,
      div_add_div _ _ (mul_ne_zero two_ne_zero h5w') h40w',
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h5w' h40w') two_ne_zero)
        (mul_ne_zero (mul_ne_zero two_ne_zero h5w') h40w')]
    ring
  have h1w : 0 < 1 - w := by linarith
  have hpos1 : 0 < (1 - w) * (2 * w - 1) ^ 2 / (2 * (3 * w - 1) * (8 * w - 3)) := by positivity
  have hpos2 : 0 < (2 * w - 1) * (1 - w) ^ 2 / (2 * (5 * w ^ 2 - 4 * w + 1)) +
      (1 - w) * (2 * w - 1) ^ 2 / (40 * w ^ 2 - 28 * w + 5) := by positivity
  refine ⟨hP01, hP12, hP20, ?_, ?_, ?_⟩ <;> linarith

/-- **For a preference on three answers whose majorities go in a circle, no reward gives it by the
Bradley–Terry model, and when the preferences of the two orders of each pair sum to $1$ it has
exactly one von Neumann winner, which gives each answer a probability proportional to the margin of
the comparison between the two other answers.** Let $X$ be a set of prompts and $p(x, y, y')$ a real
number, read as the preference of the answer $y$ over the answer $y'$ at the prompt $x$, for answers
in a set of three answers $a, b, c$. Let $x$ be a prompt with $p(x, a, b) > 1/2$, $p(x, b, c) > 1/2$
and $p(x, c, a) > 1/2$, and write $m_{ab} = p(x, a, b) - 1/2$, $m_{bc} = p(x, b, c) - 1/2$,
$m_{ca} = p(x, c, a) - 1/2$ and $m = m_{ab} + m_{bc} + m_{ca}$. A probability $\pi$ on the answers
is a von Neumann winner of $p(x, \cdot, \cdot)$ if
$\sum_{y, y'} \pi(y)\, \pi'(y')\, p(x, y, y') \ge 1/2$ for every probability $\pi'$ on the answers.
Then:

1. there is no reward $r$ on the pairs of a prompt and an answer with
   $p(x', y, y') = e^{r(x', y)}/(e^{r(x', y)} + e^{r(x', y')})$ for every prompt $x'$ and answers
   $y, y'$;
2. if $p(x, y, y') + p(x, y', y) = 1$ for all answers $y, y'$, then $\pi$ is a von Neumann winner
   exactly when $\pi(a) = m_{bc}/m$, $\pi(b) = m_{ca}/m$ and $\pi(c) = m_{ab}/m$;
3. under the same condition, there is exactly one von Neumann winner.

Source: derived here. Background: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and
C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS
2023 (not read; unverified), and M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello,
M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human
Preferences*, AISTATS 2024 (not read; unverified), for the Bradley–Terry model; R. Munos et al.,
*Nash Learning from Human Feedback*, ICML 2024 (not read; unverified), for the preference game. -/
theorem three_answer_cycle (p : X → Fin 3 → Fin 3 → ℝ) (x : X)
    (h01 : 1 / 2 < p x 0 1) (h12 : 1 / 2 < p x 1 2) (h20 : 1 / 2 < p x 2 0) :
    ¬ FollowsBradleyTerry p ∧
    ((∀ y y', p x y y' + p x y' y = 1) →
      (∀ π : PMF (Fin 3), IsVonNeumannWinner (p x) π ↔
        (π 0).toReal = (p x 1 2 - 1 / 2) / (p x 0 1 + p x 1 2 + p x 2 0 - 3 / 2) ∧
        (π 1).toReal = (p x 2 0 - 1 / 2) / (p x 0 1 + p x 1 2 + p x 2 0 - 3 / 2) ∧
        (π 2).toReal = (p x 0 1 - 1 / 2) / (p x 0 1 + p x 1 2 + p x 2 0 - 3 / 2)) ∧
      ∃! π : PMF (Fin 3), IsVonNeumannWinner (p x) π) := by
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨r, rfl⟩
    have key : ∀ y y', 1 / 2 < bradleyTerry r x y y' → r (x, y') < r (x, y) := fun y y' h ↦ by
      rwa [bradleyTerry_eq_sigmoid, one_div, ← sigmoid_zero, sigmoid_lt_iff, sub_pos] at h
    linarith [key 0 1 h01, key 1 2 h12, key 2 0 h20]
  -- the preferences of an answer over itself and of the reversed pairs
  have h00 : p x 0 0 = 1 / 2 := by linarith [hp 0 0]
  have h11 : p x 1 1 = 1 / 2 := by linarith [hp 1 1]
  have h22 : p x 2 2 = 1 / 2 := by linarith [hp 2 2]
  have h10 : p x 1 0 = 1 - p x 0 1 := by linarith [hp 0 1]
  have h21 : p x 2 1 = 1 - p x 1 2 := by linarith [hp 1 2]
  have h02 : p x 0 2 = 1 - p x 2 0 := by linarith [hp 2 0]
  have hD : 0 < p x 0 1 + p x 1 2 + p x 2 0 - 3 / 2 := by linarith
  have hwin : ∀ π : PMF (Fin 3), IsVonNeumannWinner (p x) π ↔
      (π 0).toReal = (p x 1 2 - 1 / 2) / (p x 0 1 + p x 1 2 + p x 2 0 - 3 / 2) ∧
      (π 1).toReal = (p x 2 0 - 1 / 2) / (p x 0 1 + p x 1 2 + p x 2 0 - 3 / 2) ∧
      (π 2).toReal = (p x 0 1 - 1 / 2) / (p x 0 1 + p x 1 2 + p x 2 0 - 3 / 2) := by
    intro π
    have hsum : (π 0).toReal + (π 1).toReal + (π 2).toReal = 1 := by
      rw [← Fin.sum_univ_three (fun y ↦ (π y).toReal)]
      exact MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one π
    rw [isVonNeumannWinner_iff_forall_pure]
    have hcond : (∀ y, 1 / 2 ≤ ∑ y', (π y').toReal * p x y' y) ↔
        (0 ≤ -(π 1).toReal * (p x 0 1 - 1 / 2) + (π 2).toReal * (p x 2 0 - 1 / 2) ∧
        0 ≤ (π 0).toReal * (p x 0 1 - 1 / 2) - (π 2).toReal * (p x 1 2 - 1 / 2) ∧
        0 ≤ -(π 0).toReal * (p x 2 0 - 1 / 2) + (π 1).toReal * (p x 1 2 - 1 / 2)) := by
      simp only [Fin.sum_univ_three]
      constructor
      · intro h
        refine ⟨?_, ?_, ?_⟩
        · have h0 := h 0
          simp only [h00, h10] at h0
          linarith
        · have h1 := h 1
          simp only [h11, h21] at h1
          linarith
        · have h2 := h 2
          simp only [h22, h02] at h2
          linarith
      · rintro ⟨g0, g1, g2⟩ y
        fin_cases y
        · simp only [Fin.zero_eta, h00, h10]
          linarith
        · simp only [Fin.mk_one, h11, h21]
          linarith
        · simp only [Fin.reduceFinMk, h22, h02]
          linarith
    rw [hcond]
    constructor
    · rintro ⟨g0, g1, g2⟩
      -- the weighted sum of the three conditions vanishes
      have hz : (p x 1 2 - 1 / 2) * (-(π 1).toReal * (p x 0 1 - 1 / 2) +
          (π 2).toReal * (p x 2 0 - 1 / 2)) + (p x 2 0 - 1 / 2) * ((π 0).toReal *
          (p x 0 1 - 1 / 2) - (π 2).toReal * (p x 1 2 - 1 / 2)) + (p x 0 1 - 1 / 2) *
          (-(π 0).toReal * (p x 2 0 - 1 / 2) + (π 1).toReal * (p x 1 2 - 1 / 2)) = 0 := by ring
      have k0 := mul_nonneg (show (0 : ℝ) ≤ p x 1 2 - 1 / 2 by linarith) g0
      have k1 := mul_nonneg (show (0 : ℝ) ≤ p x 2 0 - 1 / 2 by linarith) g1
      have k2 := mul_nonneg (show (0 : ℝ) ≤ p x 0 1 - 1 / 2 by linarith) g2
      have z1 : (π 0).toReal * (p x 0 1 - 1 / 2) - (π 2).toReal * (p x 1 2 - 1 / 2) = 0 :=
        (mul_eq_zero.1 (show (p x 2 0 - 1 / 2) * ((π 0).toReal * (p x 0 1 - 1 / 2) -
          (π 2).toReal * (p x 1 2 - 1 / 2)) = 0 by linarith)).resolve_left (by linarith)
      have z2 : -(π 0).toReal * (p x 2 0 - 1 / 2) + (π 1).toReal * (p x 1 2 - 1 / 2) = 0 :=
        (mul_eq_zero.1 (show (p x 0 1 - 1 / 2) * (-(π 0).toReal * (p x 2 0 - 1 / 2) +
          (π 1).toReal * (p x 1 2 - 1 / 2)) = 0 by linarith)).resolve_left (by linarith)
      have z0 : -(π 1).toReal * (p x 0 1 - 1 / 2) + (π 2).toReal * (p x 2 0 - 1 / 2) = 0 :=
        (mul_eq_zero.1 (show (p x 1 2 - 1 / 2) * (-(π 1).toReal * (p x 0 1 - 1 / 2) +
          (π 2).toReal * (p x 2 0 - 1 / 2)) = 0 by linarith)).resolve_left (by linarith)
      refine ⟨?_, ?_, ?_⟩ <;> rw [eq_div_iff hD.ne']
      · linear_combination z1 - z2 + (p x 1 2 - 1 / 2) * hsum
      · linear_combination -z0 + z2 + (p x 2 0 - 1 / 2) * hsum
      · linear_combination z0 - z1 + (p x 0 1 - 1 / 2) * hsum
    · rintro ⟨e0, e1, e2⟩
      have f0 : (π 0).toReal * (p x 0 1 + p x 1 2 + p x 2 0 - 3 / 2) = p x 1 2 - 1 / 2 := by
        rw [e0, div_mul_cancel₀ _ hD.ne']
      have f1 : (π 1).toReal * (p x 0 1 + p x 1 2 + p x 2 0 - 3 / 2) = p x 2 0 - 1 / 2 := by
        rw [e1, div_mul_cancel₀ _ hD.ne']
      have f2 : (π 2).toReal * (p x 0 1 + p x 1 2 + p x 2 0 - 3 / 2) = p x 0 1 - 1 / 2 := by
        rw [e2, div_mul_cancel₀ _ hD.ne']
      refine ⟨le_of_eq ?_, le_of_eq ?_, le_of_eq ?_⟩ <;>
        refine (mul_right_cancel₀ hD.ne' ?_).symm
      · linear_combination -(p x 0 1 - 1 / 2) * f1 + (p x 2 0 - 1 / 2) * f2
      · linear_combination (p x 0 1 - 1 / 2) * f0 - (p x 1 2 - 1 / 2) * f2
      · linear_combination -(p x 2 0 - 1 / 2) * f0 + (p x 1 2 - 1 / 2) * f1
  refine ⟨hwin, ?_⟩
  obtain ⟨π, hπ⟩ := exists_isVonNeumannWinner hp
  refine ⟨π, hπ, fun π' hπ' ↦ PMF.ext fun y ↦ ?_⟩
  have h := (hwin π).1 hπ
  have h' := (hwin π').1 hπ'
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top π' y) (PMF.apply_ne_top π y)).1 ?_
  fin_cases y
  · exact h'.1.trans h.1.symm
  · exact h'.2.1.trans h.2.1.symm
  · exact h'.2.2.trans h.2.2.symm

/-- **For two groups of raters of weights $2/3$ and $1/3$ with the rewards $(0, \log 2, 2 \log 2)$
and $(2 \log 6, \log 6, 0)$ on the answers $a, b, c$, the pooled preferences are
$P(a, b) = P(b, c) = 32/63$ and $P(c, a) = 301/555$, no reward gives them by the Bradley–Terry
model, and the von Neumann winners are the probabilities that give $a, b, c$ the probabilities
$185/1357$, $987/1357$ and $185/1357$; for three groups of weight $1/3$ with the rewards
$(2, 1, 0) \log 3$, $(0, 2, 1) \log 3$ and $(1, 0, 2) \log 3$,
$P(a, b) = P(b, c) = P(c, a) = 8/15$.** Let $X$ be a set of prompts and $x$ a prompt. A rater of a
group with the reward $r$ prefers the answer $y$ to the answer $y'$ with probability
$\sigma(r(y) - r(y'))$, where $\sigma(z) = 1/(1 + e^{-z})$, the rewards being the same at every
prompt, and the pooled preference $P(y, y')$ is the sum of these probabilities weighted by the
probabilities with which the groups answer. A von Neumann winner of the pooled preference at $x$ is
a probability $\pi$ on the answers with $\sum_{y, y'} \pi(y)\, \pi'(y')\, P(y, y') \ge 1/2$ for
every probability $\pi'$ on the answers. Then:

1. for the first group with the weight $2/3$ and the rewards $0$, $\log 2$, $2 \log 2$ for
   $a, b, c$, and the second group with the weight $1/3$ and the rewards $2 \log 6$, $\log 6$, $0$:
   $P(a, b) = 32/63$, $P(b, c) = 32/63$ and $P(c, a) = 301/555$; there is no reward $r$ on the pairs
   of a prompt and an answer whose Bradley–Terry probabilities are the pooled preferences at every
   prompt; and a probability $\pi$ on the answers is a von Neumann winner exactly when
   $\pi(a) = 185/1357$, $\pi(b) = 987/1357$ and $\pi(c) = 185/1357$;
2. for three groups, each with the weight $1/3$, and the rewards $2 \log 3$, $\log 3$, $0$, then
   $0$, $2 \log 3$, $\log 3$, and then $\log 3$, $0$, $2 \log 3$ for $a, b, c$:
   $P(a, b) = P(b, c) = P(c, a) = 8/15$.

Source: derived here. Background: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and
C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS
2023 (not read; unverified), and M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello,
M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human
Preferences*, AISTATS 2024 (not read; unverified), for the Bradley–Terry model; R. Munos et al.,
*Nash Learning from Human Feedback*, ICML 2024 (not read; unverified), for the preference game. -/
theorem pooledPreference_examples (x : X) :
    (let P := pooledPreference ![2 / 3, 1 / 3]
        ![fun q : X × Fin 3 ↦ ![0, log 2, 2 * log 2] q.2, fun q ↦ ![2 * log 6, log 6, 0] q.2];
      P x 0 1 = 32 / 63 ∧ P x 1 2 = 32 / 63 ∧ P x 2 0 = 301 / 555 ∧ ¬ FollowsBradleyTerry P ∧
      ∀ π : PMF (Fin 3), IsVonNeumannWinner (P x) π ↔
        (π 0).toReal = 185 / 1357 ∧ (π 1).toReal = 987 / 1357 ∧ (π 2).toReal = 185 / 1357) ∧
    (let P := pooledPreference ![1 / 3, 1 / 3, 1 / 3] ![fun q : X × Fin 3 ↦ log 3 * ![2, 1, 0] q.2,
        fun q ↦ log 3 * ![0, 2, 1] q.2, fun q ↦ log 3 * ![1, 0, 2] q.2] x;
      P 0 1 = 8 / 15 ∧ P 1 2 = 8 / 15 ∧ P 2 0 = 8 / 15) := by
  have h2 : exp (2 * log 2) = 4 := by rw [exp_two_mul_log two_pos]; norm_num
  have h6 : exp (2 * log 6) = 36 := by rw [exp_two_mul_log (by norm_num)]; norm_num
  have h3 : exp (log 3 * 2) = 9 := by rw [mul_comm, exp_two_mul_log (by norm_num)]; norm_num
  have l2 : exp (log 2) = 2 := exp_log two_pos
  have l3 : exp (log 3) = 3 := exp_log (by norm_num)
  have l6 : exp (log 6) = 6 := exp_log (by norm_num)
  refine ⟨?_, ?_⟩
  · intro P
    have v01 : P x 0 1 = 32 / 63 := by
      simp [P, pooledPreference, bradleyTerry, Fin.sum_univ_two, h6, l2, l6]
      norm_num
    have v12 : P x 1 2 = 32 / 63 := by
      simp [P, pooledPreference, bradleyTerry, Fin.sum_univ_two, h2, l2, l6]
      norm_num
    have v20 : P x 2 0 = 301 / 555 := by
      simp [P, pooledPreference, bradleyTerry, Fin.sum_univ_two, h2, h6]
      norm_num
    have hc := three_answer_cycle P x (by rw [v01]; norm_num) (by rw [v12]; norm_num)
      (by rw [v20]; norm_num)
    have hw : ∑ k, (![2 / 3, 1 / 3] : Fin 2 → ℝ) k = 1 := by
      simp [Fin.sum_univ_two]
      norm_num
    refine ⟨v01, v12, v20, hc.1, fun π ↦ ?_⟩
    rw [(hc.2 (pooledPreference_add_swap hw _ x)).1 π, v01, v12, v20]
    norm_num
  · intro P
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp [P, pooledPreference, bradleyTerry, Fin.sum_univ_three, h3, l3]
      norm_num

end Cslib.MachineLearning.PreferenceGame
