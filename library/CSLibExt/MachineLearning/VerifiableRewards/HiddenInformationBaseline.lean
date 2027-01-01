/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteConditioning
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A baseline that sees more than the policy

In training one often knows more than the model: the reference answer, the difficulty of the
question, the full state of a game. The policy must not use it. May the baseline of the policy
gradient use it, and how much does it help?

What the policy sees is $o$, the hidden part is $s$, and the answer $a$ is drawn from
$\pi(\cdot \mid o)$ whatever $s$; all three take finitely many values. The reward has the mean
$q(o, s, a)$ given $(o, s, a)$, and $g(o, a)$ is a score with $\sum_a \pi(a \mid o)\, g(o, a) = 0$,
such as $\nabla_\theta \log \pi_\theta(a \mid o)$. A baseline $b$ gives the estimate $(q - b)\, g$
of the gradient $E[q\, g]$, with the mean square $M(b) = E[(q - b)^2 |g|^2]$.

* `scoreSq`: $E[|g|^2 \mid o]$.
* `bestBaseline`: $b^\star(o, s) = E[|g|^2 q \mid o, s] / E[|g|^2 \mid o]$.
* `bestVisibleBaseline`: $b^\circ(o) = E[b^\star(o, s) \mid o]$.
* `meanSquare`: the mean square $M(b)$ of the estimate with the baseline $b$.
* `baseline_keeps_mean`: for a score with mean $0$ under the policy, every baseline $b(o, s)$ keeps
  the mean of the estimate; the baseline $q$, which uses the answer, gives the mean $0$.
* `best_hidden_baseline`: for nonnegative weights,
  $M(b) = M(b^\star) + E[E[|g|^2 \mid o]\, (b - b^\star)^2]$, so $b^\star$ is the best baseline that
  sees $(o, s)$; for probability laws and a score with mean $0$, the total variance is $M(b)$ minus
  the squared norm of the gradient.
* `worth_of_hidden_information`: for nonnegative weights, $b^\circ$ is the best baseline that sees
  only $o$, and the gap $M(b^\circ) - M(b^\star)$ is
  $E\bigl[E[|g|^2 \mid o]\, \mathrm{Var}(b^\star \mid o)\bigr] \ge 0$, zero exactly when $b^\star$
  does not depend on $s$ on the pairs of positive weight with $E[|g|^2 \mid o] > 0$.
* `easy_and_hard_question`: an easy and a hard question behind the same visible text, with the mean
  squares $21/200$, $17/400$ and $1/400$ without a baseline, with the best visible and with the best
  hidden baseline.

**Reading.** A baseline $b(o, s)$ may use what the policy cannot see: for a score with mean $0$ it
keeps the mean of the estimate. With the best baselines, the hidden part $s$ lowers the mean square
by the variance of $b^\star(o, s)$ given $o$, weighted by $E[|g|^2 \mid o]$. With a reward $1$ when
the answer matches one of two equally likely hidden cases, two equally likely answers and the scores
$\pm 1/2$, the hidden part decides which answer is good, yet the best hidden baseline is $1/2$ in
both cases, equal to the best visible baseline (see the tests). In the example of an easy and a hard
question behind the same text, the hidden difficulty removes $16/17$ of the mean square that is left
with the best visible baseline, and the total variance, the mean square minus $|\nabla|^2 = 1/400$,
falls from $1/25$ to $0$. Here $q$ is the mean reward given $(o, s, a)$. 

## References

* E. Greensmith, P. L. Bartlett and J. Baxter, *Variance Reduction Techniques for Gradient Estimates
  in Reinforcement Learning*, Journal of Machine Learning Research 5 (2004), 1471–1530, Section 5.3
  and Theorem 13, p. 1489, Corollary 15, p. 1491, and Theorem 16, p. 1492 (not read; unverified).
* Art B. Owen, *Monte Carlo Theory, Methods and Examples*, 2013, chapter 8, §8.9, p. 29 (not read;
  unverified).
* L. Weaver and N. Tao, *The Optimal Reward Baseline for Gradient-Based Reinforcement Learning*, UAI
  (2001), 538–545 (not read; unverified), on optimal reward baselines.
-/

@[expose] public section

namespace Cslib.MachineLearning.HiddenInformationBaseline

open Finset MathlibExt.Probability.FiniteConditioning

variable {O S A E : Type*} [Fintype O] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The mean square of the score given what the policy sees.** For real numbers $\pi(a \mid o)$
and vectors $g(o, a)$ of a real inner product space, with $a$ in a finite set of answers,
$G(o) = \sum_a \pi(a \mid o)\, |g(o, a)|^2$. When $\pi(\cdot \mid o)$ is a probability law it is
$E[|g|^2 \mid o]$.

Source: introduced here. -/
noncomputable def scoreSq (π : O → A → ℝ) (g : O → A → E) (o : O) : ℝ :=
  ∑ a, π o a * ‖g o a‖ ^ 2

/-- **The best baseline that sees the hidden part.** For real numbers $\pi(a \mid o)$ and
$q(o, s, a)$ and vectors $g(o, a)$ of a real inner product space, with finite sets of $o$, $s$ and
$a$, let $G(o) = \sum_a \pi(a \mid o)\, |g(o, a)|^2$ and

$$b^\star(o, s) = \frac{\sum_a \pi(a \mid o)\, q(o, s, a)\, |g(o, a)|^2}{G(o)},$$

with $x/0 = 0$, so $b^\star(o, s) = 0$ when $G(o) = 0$. When $\pi(\cdot \mid o)$ is a probability
law, $b^\star(o, s) = E[|g|^2 q \mid o, s] / E[|g|^2 \mid o]$ for an answer drawn from
$\pi(\cdot \mid o)$.

Source: for scores of policy gradients and probability laws, $b^\star(o, s)$ is the best baseline
that sees the state $(o, s)$, of Corollary 15, p. 1491, with Theorem 16, p. 1492, of E. Greensmith,
P. L. Bartlett and J. Baxter, *Variance Reduction Techniques for Gradient Estimates in Reinforcement
Learning*, Journal of Machine Learning Research 5 (2004), 1471–1530 (not read; unverified). For real
scores with $\sum_a \pi(a \mid o)\, g(o, a) = 0$, a probability law $\pi(\cdot \mid o)$ and $G(o) >
0$, $b^\star(o, s)$ is the optimal control-variate coefficient for one observation under the law
$\pi(\cdot \mid o)$, with the target $g\, q(o, s, \cdot)$ and the control $g$ of mean $0$: Art B.
Owen, *Monte Carlo Theory, Methods and Examples*, 2013, chapter 8, §8.9, p. 29 (not read;
unverified). -/
noncomputable def bestBaseline (π : O → A → ℝ) (q : O × S → A → ℝ) (g : O → A → E)
    (x : O × S) : ℝ :=
  (∑ a, π x.1 a * q x a * ‖g x.1 a‖ ^ 2) / scoreSq π g x.1

/-- **The best baseline that sees only what the policy sees.** For real weights $\rho(o, s)$ on
pairs of finite sets and the best hidden baseline $b^\star(o, s)$,

$$b^\circ(o) = \frac{\sum_s \rho(o, s)\, b^\star(o, s)}{\sum_s \rho(o, s)},$$

with $x/0 = 0$. When $\rho$ is a probability law it is the mean $E[b^\star(o, s) \mid o]$ of
$b^\star$ over the hidden part given $o$.

Source: for scores of policy gradients and probability laws, $b^\circ(o) = E[|g|^2 q \mid o]/E[|g|^2
\mid o]$ for every $o$ of positive probability, the best baseline that sees only the observation, of
Theorem 13, p. 1489, and Theorem 16, p. 1492, of E. Greensmith, P. L. Bartlett and J. Baxter,
*Variance Reduction Techniques for Gradient Estimates in Reinforcement Learning*, Journal of Machine
Learning Research 5 (2004), 1471–1530 (not read; unverified). -/
noncomputable def bestVisibleBaseline [DecidableEq O] (ρ : O × S → ℝ) (π : O → A → ℝ)
    (q : O × S → A → ℝ) (g : O → A → E) (o : O) : ℝ :=
  cellMean ρ Prod.fst (bestBaseline π q g) o

/-- **The mean square of the gradient estimate with a baseline.** For real numbers $\rho(o, s)$,
$\pi(a \mid o)$, $q(o, s, a)$ and $b(o, s)$ and vectors $g(o, a)$ of a real inner product space,
with finite sets of $o$, $s$ and $a$,

$$M(b) = \sum_{o, s, a} \rho(o, s)\, \pi(a \mid o)\, \bigl|(q(o, s, a) - b(o, s))\, g(o,
a)\bigr|^2.$$

When $\rho$ and every $\pi(\cdot \mid o)$ are probability laws it is the mean square of the estimate
$(q - b)\, g$ for $(o, s)$ drawn from $\rho$ and $a$ drawn from $\pi(\cdot \mid o)$.

Source: introduced here. -/
noncomputable def meanSquare (ρ : O × S → ℝ) (π : O → A → ℝ) (q : O × S → A → ℝ)
    (g : O → A → E) (b : O × S → ℝ) : ℝ :=
  ∑ x, ∑ a, ρ x * π x.1 a * ‖(q x a - b x) • g x.1 a‖ ^ 2

-- The square norm of a multiple of the score.
private theorem norm_smul_sq (c : ℝ) (v : E) : ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

-- The mean square, one pair `(o, s)` at a time.
private theorem meanSquare_eq (ρ : O × S → ℝ) (π : O → A → ℝ) (q : O × S → A → ℝ)
    (g : O → A → E) (b : O × S → ℝ) :
    meanSquare ρ π q g b = ∑ x, ρ x * ∑ a, π x.1 a * ‖(q x a - b x) • g x.1 a‖ ^ 2 := by
  simp only [meanSquare, Finset.mul_sum, mul_assoc]

-- For one pair `(o, s)`, the mean square of `(q - c) g` over the answers is the least one plus
-- `E[|g|^2 | o] (c - b*)^2`.
omit [Fintype O] [Fintype S] in
private theorem inner_eq (π : O → A → ℝ) (q : O × S → A → ℝ) (g : O → A → E)
    (hπ : ∀ o a, 0 ≤ π o a) (x : O × S) (c : ℝ) :
    ∑ a, π x.1 a * ‖(q x a - c) • g x.1 a‖ ^ 2 =
      ∑ a, π x.1 a * ‖(q x a - bestBaseline π q g x) • g x.1 a‖ ^ 2 +
        scoreSq π g x.1 * (c - bestBaseline π q g x) ^ 2 := by
  set G := scoreSq π g x.1 with hG
  set N := ∑ a, π x.1 a * q x a * ‖g x.1 a‖ ^ 2 with hN
  set A2 := ∑ a, π x.1 a * q x a ^ 2 * ‖g x.1 a‖ ^ 2 with hA2
  have expand : ∀ d : ℝ, ∑ a, π x.1 a * ‖(q x a - d) • g x.1 a‖ ^ 2 =
      A2 - 2 * d * N + d ^ 2 * G := by
    intro d
    simp only [hA2, hN, hG, scoreSq, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_smul_sq]
    ring
  have hNG : N = G * bestBaseline π q g x := by
    by_cases h0 : G = 0
    · have hz : ∀ a, π x.1 a * ‖g x.1 a‖ ^ 2 = 0 := fun a =>
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          mul_nonneg (hπ _ a) (sq_nonneg _)).1 h0 a (Finset.mem_univ a)
      rw [h0, zero_mul, hN]
      exact Finset.sum_eq_zero fun a _ => by
        rw [mul_right_comm, hz a, zero_mul]
    · simp only [bestBaseline, ← hG, ← hN]
      field_simp
  rw [expand, expand, hNG]
  ring

/-- **For a score with mean $0$ under the policy, $\sum_a \pi(a \mid o)\, g(o, a) = 0$ for every
$o$, every baseline $b(o, s)$ that may use the hidden part but not the answer keeps the mean of the
estimate $(q - b)\, g$; the baseline $q$ itself, which uses the answer, gives the mean $0$.** Let
$O$ (what the policy sees), $S$ (what stays hidden, such as a reference answer or the difficulty of
a question) and $A$ (the answers) be finite sets. Let $\rho(o, s)$ be the weight of a pair $(o, s)$,
$\pi(a \mid o)$ the weight of the answer $a$ given what the policy sees, whatever $s$, $q(o, s, a)$
the mean reward given $(o, s, a)$, and $g(o, a)$ a score in a real inner product space, such as
$\nabla_\theta \log \pi_\theta(a \mid o)$. A baseline $b(o, s)$ gives the estimate
$(q(o, s, a) - b(o, s))\, g(o, a)$ of the gradient
$\nabla = \sum_{o, s, a} \rho(o, s)\, \pi(a \mid o)\, q(o, s, a)\, g(o, a)$, and its mean square is

$$M(b) = \sum_{o, s, a} \rho(o, s)\, \pi(a \mid o)\, \bigl|(q(o, s, a) - b(o, s))\, g(o,
a)\bigr|^2.$$

When $\rho$ and every $\pi(\cdot \mid o)$ are probability laws, these are means over $(o, s)$ drawn
from $\rho$ and $a$ drawn from $\pi(\cdot \mid o)$. Assume $\sum_a \pi(a \mid o)\, g(o, a) = 0$ for
every $o$. Then:

1. $\sum_{o, s, a} \rho(o, s)\, \pi(a \mid o)\, (q(o, s, a) - b(o, s))\, g(o, a) = \nabla$ for every
   baseline $b(o, s)$;
2. with the baseline $b(o, s, a) = q(o, s, a)$, the mean of the estimate is $0$, whatever $\nabla$.

Both hold for all real weights $\rho$ and $\pi$.

Source: for scores of policy gradients and probability laws, item 1 is shown for a baseline that
uses the hidden state in Section 5.3 of E. Greensmith, P. L. Bartlett and J. Baxter, *Variance
Reduction Techniques for Gradient Estimates in Reinforcement Learning*, Journal of Machine Learning
Research 5 (2004), 1471–1530, p. 1489 (not read; unverified). Derived here: any score of mean $0$ in
a real inner product space, all real weights, and item 2, with their proofs. -/
theorem baseline_keeps_mean (ρ : O × S → ℝ) (π : O → A → ℝ) (q : O × S → A → ℝ)
    (g : O → A → E) (hg : ∀ o, ∑ a, π o a • g o a = 0) (b : O × S → ℝ) :
    ∑ x, ∑ a, (ρ x * π x.1 a) • ((q x a - b x) • g x.1 a) =
      ∑ x, ∑ a, (ρ x * π x.1 a) • (q x a • g x.1 a) ∧
    ∑ x, ∑ a, (ρ x * π x.1 a) • ((q x a - q x a) • g x.1 a) = 0 := by
  refine ⟨?_, by simp⟩
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∑ a, (ρ x * π x.1 a) • (b x • g x.1 a) = (ρ x * b x) • ∑ a, π x.1 a • g x.1 a := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, smul_smul]
    ring_nf
  simp only [sub_smul, smul_sub, Finset.sum_sub_distrib, h, hg, smul_zero, sub_zero]

/-- **For nonnegative weights $\rho(o, s)$ and $\pi(a \mid o)$, the mean square $M(b)$ of the
estimate $(q - b)\, g$ is least exactly for the baseline
$b^\star(o, s) = E[|g|^2 q \mid o, s] / E[|g|^2 \mid o]$, on the pairs $(o, s)$ with
$\rho(o, s) > 0$ and $E[|g|^2 \mid o] > 0$; when $\rho$ and every $\pi(\cdot \mid o)$ are
probability laws and the score has mean $0$ under $\pi(\cdot \mid o)$, $b^\star$ also gives the
least total variance.** Let $O$ (what the policy sees), $S$ (what stays hidden, such as a reference
answer or the difficulty of a question) and $A$ (the answers) be finite sets. Let $\rho(o, s)$ be
the weight of a pair $(o, s)$, $\pi(a \mid o)$ the weight of the answer $a$ given what the policy
sees, whatever $s$, $q(o, s, a)$ the mean reward given $(o, s, a)$, and $g(o, a)$ a score in a real
inner product space, such as $\nabla_\theta \log \pi_\theta(a \mid o)$. A baseline $b(o, s)$ gives
the estimate $(q(o, s, a) - b(o, s))\, g(o, a)$ of the gradient
$\nabla = \sum_{o, s, a} \rho(o, s)\, \pi(a \mid o)\, q(o, s, a)\, g(o, a)$, and its mean square is

$$M(b) = \sum_{o, s, a} \rho(o, s)\, \pi(a \mid o)\, \bigl|(q(o, s, a) - b(o, s))\, g(o,
a)\bigr|^2.$$

When $\rho$ and every $\pi(\cdot \mid o)$ are probability laws, these are means over $(o, s)$ drawn
from $\rho$ and $a$ drawn from $\pi(\cdot \mid o)$. Write
$G(o) = \sum_a \pi(a \mid o)\, |g(o, a)|^2$, which is $E[|g|^2 \mid o]$ for probability laws, and
$b^\star(o, s) = \sum_a \pi(a \mid o)\, q(o, s, a)\, |g(o, a)|^2 / G(o)$, which is
$E[|g|^2 q \mid o, s] / E[|g|^2 \mid o]$, with $x/0 = 0$. Assume $\rho \ge 0$ and $\pi \ge 0$. Then,
for every baseline $b(o, s)$:

1. $M(b) = M(b^\star) + \sum_{o, s} \rho(o, s)\, G(o)\, (b(o, s) - b^\star(o, s))^2$;
2. $M(b^\star) \le M(b)$;
3. $M(b) = M(b^\star)$ exactly when $b(o, s) = b^\star(o, s)$ on every pair with
   $\rho(o, s)\, G(o) > 0$;
4. if $\sum_{o, s} \rho(o, s) = 1$, $\sum_a \pi(a \mid o) = 1$ and
   $\sum_a \pi(a \mid o)\, g(o, a) = 0$ for every $o$, the total variance of the estimate is
   $$\sum_{o, s, a} \rho(o, s)\, \pi(a \mid o)\, \bigl|(q(o, s, a) - b(o, s))\, g(o, a) -
   \nabla\bigr|^2 = M(b) - |\nabla|^2.$$

Source: for scores of policy gradients and probability laws, items 1 to 3 follow from Corollary 15,
p. 1491, with Theorem 16, p. 1492, of E. Greensmith, P. L. Bartlett and J. Baxter, *Variance
Reduction Techniques for Gradient Estimates in Reinforcement Learning*, Journal of Machine Learning
Research 5 (2004), 1471–1530 (not read; unverified), for a baseline that sees the state, under any
policy, so also under one that ignores $s$. For real scores with $\sum_a \pi(a \mid o)\, g(o, a) =
0$ and probability laws $\pi(\cdot \mid o)$, item 1 is also, for each pair $(o, s)$ with $E[g^2 \mid
o] > 0$, the identity behind the optimal control-variate coefficient for one observation, under the
law $\pi(\cdot \mid o)$, with the target $g\, q(o, s, \cdot)$, the control $g$ and its mean $0$,
summed with the weights $\rho(o, s)$, and items 2 and 3 follow from it; when what the policy sees
and the hidden part each take one value of weight $1$, items 1 to 3 are cases of that result: Art B.
Owen, *Monte Carlo Theory, Methods and Examples*, 2013, chapter 8, §8.9, p. 29 (not read;
unverified). Optimal reward baselines for gradient-based reinforcement learning are the subject of
L. Weaver and N. Tao, *The Optimal Reward Baseline for Gradient-Based Reinforcement Learning*, UAI
(2001), 538–545 (not read; unverified). Derived here: the forms for any scores in a real inner
product space and nonnegative weights, with their proofs; item 4 is the identity of the variance as
the mean square minus the squared mean. -/
theorem best_hidden_baseline (ρ : O × S → ℝ) (π : O → A → ℝ) (q : O × S → A → ℝ)
    (g : O → A → E) (hρ : ∀ x, 0 ≤ ρ x) (hπ : ∀ o a, 0 ≤ π o a) (b : O × S → ℝ) :
    meanSquare ρ π q g b = meanSquare ρ π q g (bestBaseline π q g) +
      ∑ x, ρ x * scoreSq π g x.1 * (b x - bestBaseline π q g x) ^ 2 ∧
    meanSquare ρ π q g (bestBaseline π q g) ≤ meanSquare ρ π q g b ∧
    (meanSquare ρ π q g b = meanSquare ρ π q g (bestBaseline π q g) ↔
      ∀ x, 0 < ρ x * scoreSq π g x.1 → b x = bestBaseline π q g x) ∧
    ((∑ x, ρ x = 1) → (∀ o, ∑ a, π o a = 1) → (∀ o, ∑ a, π o a • g o a = 0) →
      ∑ x, ∑ a, ρ x * π x.1 a * ‖(q x a - b x) • g x.1 a -
          ∑ y, ∑ a', (ρ y * π y.1 a') • (q y a' • g y.1 a')‖ ^ 2 =
        meanSquare ρ π q g b - ‖∑ y, ∑ a', (ρ y * π y.1 a') • (q y a' • g y.1 a')‖ ^ 2) := by
  have hid : meanSquare ρ π q g b = meanSquare ρ π q g (bestBaseline π q g) +
      ∑ x, ρ x * scoreSq π g x.1 * (b x - bestBaseline π q g x) ^ 2 := by
    rw [meanSquare_eq, meanSquare_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inner_eq π q g hπ x (b x)]
    ring
  have hterm : ∀ x, 0 ≤ ρ x * scoreSq π g x.1 * (b x - bestBaseline π q g x) ^ 2 := fun x =>
    mul_nonneg (mul_nonneg (hρ x) (Finset.sum_nonneg fun a _ =>
      mul_nonneg (hπ _ a) (sq_nonneg _))) (sq_nonneg _)
  refine ⟨hid, ?_, ?_, ?_⟩
  · rw [hid]
    have := Finset.sum_nonneg fun x (_ : x ∈ univ) => hterm x
    linarith
  · rw [hid]
    constructor
    · intro h x hx
      have h0 : ∑ x, ρ x * scoreSq π g x.1 * (b x - bestBaseline π q g x) ^ 2 = 0 := by linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hterm x).1 h0 x (Finset.mem_univ x)
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 hx.ne'
      · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
    · intro h
      have h0 : ∑ x, ρ x * scoreSq π g x.1 * (b x - bestBaseline π q g x) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hnn : 0 ≤ ρ x * scoreSq π g x.1 := mul_nonneg (hρ x) (Finset.sum_nonneg fun a _ =>
          mul_nonneg (hπ x.1 a) (sq_nonneg ‖g x.1 a‖))
        rcases hnn.lt_or_eq with hlt | heq
        · rw [h x hlt, sub_self]; ring
        · rw [← heq]; ring
      linarith
  · intro hρ1 hπ1 hg
    set m := ∑ y, ∑ a', (ρ y * π y.1 a') • (q y a' • g y.1 a')
    have hmean := (baseline_keeps_mean ρ π q g hg b).1
    have hw : ∑ x, ∑ a, ρ x * π x.1 a = 1 := by
      rw [← hρ1]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, hπ1, mul_one]
    have hexp : ∀ x a, ρ x * π x.1 a * ‖(q x a - b x) • g x.1 a - m‖ ^ 2 =
        ρ x * π x.1 a * ‖(q x a - b x) • g x.1 a‖ ^ 2 -
          2 * inner ℝ ((ρ x * π x.1 a) • ((q x a - b x) • g x.1 a)) m +
          ρ x * π x.1 a * ‖m‖ ^ 2 := by
      intro x a
      simp only [norm_sub_sq_real, real_inner_smul_left]
      ring
    have h2 : ∑ x, ∑ a, 2 * inner ℝ ((ρ x * π x.1 a) • ((q x a - b x) • g x.1 a)) m =
        2 * inner ℝ (∑ x, ∑ a, (ρ x * π x.1 a) • ((q x a - b x) • g x.1 a)) m := by
      simp only [sum_inner, Finset.mul_sum]
    rw [hmean, real_inner_self_eq_norm_sq] at h2
    have h3 : ∑ x, ∑ a, ρ x * π x.1 a * ‖m‖ ^ 2 = ‖m‖ ^ 2 := by
      rw [show (∑ x, ∑ a, ρ x * π x.1 a * ‖m‖ ^ 2) = (∑ x, ∑ a, ρ x * π x.1 a) * ‖m‖ ^ 2 by
        simp only [Finset.sum_mul], hw, one_mul]
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h2, h3]
    simp only [meanSquare]
    ring

-- The cell mass times the cell variance is the weighted sum of squares on the cell.
private theorem cellMass_mul_cellVar {α C : Type*} [Fintype α] [DecidableEq C] {p : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (G : α → C) (Y : α → ℝ) (c : C) :
    cellMass p G c * cellVar p G Y c =
      ∑ x ∈ univ.filter (fun x => G x = c), p x * (Y x - cellMean p G Y c) ^ 2 := by
  by_cases h : cellMass p G c = 0
  · have hz : ∀ x ∈ univ.filter (fun x => G x = c), p x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hp x).1 h
    rw [h, zero_mul]
    exact (Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_mul]).symm
  · rw [cellVar, mul_div_cancel₀ _ h]

/-- **For nonnegative weights, the best baseline among those that see only what the policy sees is
$b^\circ(o) = E[b^\star(o, s) \mid o]$, the mean of the best hidden baseline $b^\star$ given $o$,
and the hidden part lowers the least mean square by exactly
$E\bigl[E[|g|^2 \mid o]\, \mathrm{Var}(b^\star(o, s) \mid o)\bigr] \ge 0$, which is zero exactly
when, on the pairs $(o, s)$ of positive weight with $E[|g|^2 \mid o] > 0$, $b^\star$ does not depend
on $s$.** Let $O$ (what the policy sees), $S$ (what stays hidden, such as a reference answer or the
difficulty of a question) and $A$ (the answers) be finite sets. Let $\rho(o, s)$ be the weight of a
pair $(o, s)$, $\pi(a \mid o)$ the weight of the answer $a$ given what the policy sees, whatever
$s$, $q(o, s, a)$ the mean reward given $(o, s, a)$, and $g(o, a)$ a score in a real inner product
space, such as $\nabla_\theta \log \pi_\theta(a \mid o)$. A baseline $b(o, s)$ gives the estimate
$(q(o, s, a) - b(o, s))\, g(o, a)$ of the gradient
$\nabla = \sum_{o, s, a} \rho(o, s)\, \pi(a \mid o)\, q(o, s, a)\, g(o, a)$, and its mean square is

$$M(b) = \sum_{o, s, a} \rho(o, s)\, \pi(a \mid o)\, \bigl|(q(o, s, a) - b(o, s))\, g(o,
a)\bigr|^2.$$

When $\rho$ and every $\pi(\cdot \mid o)$ are probability laws, these are means over $(o, s)$ drawn
from $\rho$ and $a$ drawn from $\pi(\cdot \mid o)$. Write
$G(o) = \sum_a \pi(a \mid o)\, |g(o, a)|^2$, which is $E[|g|^2 \mid o]$ for probability laws, and
$b^\star(o, s) = \sum_a \pi(a \mid o)\, q(o, s, a)\, |g(o, a)|^2 / G(o)$, which is
$E[|g|^2 q \mid o, s] / E[|g|^2 \mid o]$, with $x/0 = 0$. Let $P(o) = \sum_s \rho(o, s)$, let
$b^\circ(o) = \sum_s \rho(o, s)\, b^\star(o, s) / P(o)$ and

$$\mathrm{Var}(b^\star \mid o) = \frac{1}{P(o)} \sum_s \rho(o, s)\, \bigl(b^\star(o, s) -
b^\circ(o)\bigr)^2,$$

with $x/0 = 0$. Assume $\rho \ge 0$ and $\pi \ge 0$. Then:

1. $b^\circ(o) = \sum_s \rho(o, s) \sum_a \pi(a \mid o)\, q(o, s, a)\, |g(o, a)|^2 / (P(o)\, G(o))$,
   which is $E[|g|^2 q \mid o] / E[|g|^2 \mid o]$ for probability laws;
2. for every baseline $c(o)$ that sees only $o$,
   $M(c) = M(b^\circ) + \sum_o P(o)\, G(o)\, (c(o) - b^\circ(o))^2$;
3. $M(b^\circ) - M(b^\star) = \sum_o P(o)\, G(o)\, \mathrm{Var}(b^\star \mid o)$;
4. this difference is at least $0$;
5. it is $0$ exactly when $b^\star(o, s) = b^\circ(o)$ on every pair with $\rho(o, s)\, G(o) > 0$.

Source: for scores of policy gradients and probability laws, items 1 and 2, the best baseline
$E[|g|^2 q \mid o]/E[|g|^2 \mid o]$ that sees only the observation and the excess of another one,
follow from Theorem 13, p. 1489, and Theorem 16, p. 1492, of E. Greensmith, P. L. Bartlett and J.
Baxter, *Variance Reduction Techniques for Gradient Estimates in Reinforcement Learning*, Journal of
Machine Learning Research 5 (2004), 1471–1530 (not read; unverified). For real scores with $\sum_a
\pi(a \mid o)\, g(o, a) = 0$ and probability laws $\pi(\cdot \mid o)$, items 1 and 2 are also, for
each visible value $o$ with $P(o)\, E[g^2 \mid o] > 0$, the optimal control-variate coefficient for
one observation and the identity behind it, under the law of $(s, a)$ given $o$, with the target
$g\, q$, the control $g$ and its mean $0$: Art B. Owen, *Monte Carlo Theory, Methods and Examples*,
2013, chapter 8, §8.9, p. 29 (not read; unverified). Derived here: the forms for any scores in a
real inner product space and nonnegative weights, and items 3 to 5, with their proofs. -/
theorem worth_of_hidden_information [DecidableEq O] (ρ : O × S → ℝ) (π : O → A → ℝ)
    (q : O × S → A → ℝ) (g : O → A → E) (hρ : ∀ x, 0 ≤ ρ x) (hπ : ∀ o a, 0 ≤ π o a) :
    (∀ o, bestVisibleBaseline ρ π q g o =
      (∑ x ∈ univ.filter (fun x => x.1 = o), ρ x * ∑ a, π o a * q x a * ‖g o a‖ ^ 2) /
        (cellMass ρ Prod.fst o * scoreSq π g o)) ∧
    (∀ c : O → ℝ, meanSquare ρ π q g (fun x => c x.1) =
      meanSquare ρ π q g (fun x => bestVisibleBaseline ρ π q g x.1) +
        ∑ o, cellMass ρ Prod.fst o * scoreSq π g o * (c o - bestVisibleBaseline ρ π q g o) ^ 2) ∧
    meanSquare ρ π q g (fun x => bestVisibleBaseline ρ π q g x.1) -
        meanSquare ρ π q g (bestBaseline π q g) =
      ∑ o, cellMass ρ Prod.fst o * scoreSq π g o * cellVar ρ Prod.fst (bestBaseline π q g) o ∧
    0 ≤ ∑ o, cellMass ρ Prod.fst o * scoreSq π g o *
      cellVar ρ Prod.fst (bestBaseline π q g) o ∧
    (meanSquare ρ π q g (fun x => bestVisibleBaseline ρ π q g x.1) =
        meanSquare ρ π q g (bestBaseline π q g) ↔
      ∀ x, 0 < ρ x * scoreSq π g x.1 →
        bestBaseline π q g x = bestVisibleBaseline ρ π q g x.1) := by
  set bs := bestBaseline π q g with hbs
  set bv := bestVisibleBaseline ρ π q g with hbv
  have hfib : ∀ F : O × S → ℝ, ∑ x, F x = ∑ o, ∑ x ∈ univ.filter (fun x => x.1 = o), F x :=
    fun F => (Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ x.1) F).symm
  have hG0 : ∀ o, 0 ≤ scoreSq π g o := fun o =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hπ o a) (sq_nonneg _)
  -- `b° (o) ⋅ P(o) = Σ_{s} ρ(o, s) b*(o, s)`
  have hmean : ∀ o, cellMass ρ Prod.fst o * bv o =
      ∑ x ∈ univ.filter (fun x => x.1 = o), ρ x * bs x :=
    fun o => cellMass_mul_cellMean hρ Prod.fst bs o
  -- the excess of a baseline `c (o)` over the best baseline
  have hexc : ∀ c : O → ℝ, meanSquare ρ π q g (fun x => c x.1) =
      meanSquare ρ π q g bs + ∑ x, ρ x * scoreSq π g x.1 * (c x.1 - bs x) ^ 2 :=
    fun c => (best_hidden_baseline ρ π q g hρ hπ (fun x => c x.1)).1
  have hcell : ∀ c : O → ℝ, ∀ o, ∑ x ∈ univ.filter (fun x => x.1 = o),
      ρ x * scoreSq π g x.1 * ((c x.1 - bs x) ^ 2 - (bv x.1 - bs x) ^ 2) =
      cellMass ρ Prod.fst o * scoreSq π g o * (c o - bv o) ^ 2 := by
    intro c o
    have e : ∀ x ∈ univ.filter (fun x : O × S => x.1 = o),
        ρ x * scoreSq π g x.1 * ((c x.1 - bs x) ^ 2 - (bv x.1 - bs x) ^ 2) =
        scoreSq π g o * (c o - bv o) * ((c o + bv o) * ρ x - 2 * (ρ x * bs x)) := by
      intro x hx
      rw [(Finset.mem_filter.1 hx).2]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hmean o]
    simp only [cellMass]
    ring
  refine ⟨fun o => ?_, fun c => ?_, ?_, ?_, ?_⟩
  · -- the formula for `b°`
    simp only [hbv, bestVisibleBaseline, cellMean]
    rw [mul_comm (cellMass ρ Prod.fst o), ← div_div]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [bestBaseline, (Finset.mem_filter.1 hx).2]
    ring
  · -- every visible baseline
    rw [hexc c, hexc bv]
    have : ∑ x, ρ x * scoreSq π g x.1 * (c x.1 - bs x) ^ 2 =
        ∑ x, ρ x * scoreSq π g x.1 * (bv x.1 - bs x) ^ 2 +
          ∑ o, cellMass ρ Prod.fst o * scoreSq π g o * (c o - bv o) ^ 2 := by
      rw [← Finset.sum_congr rfl fun o _ => hcell c o, ← hfib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [this]
    ring
  · -- the gap
    rw [hexc bv, add_sub_cancel_left, hfib]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [show cellMass ρ Prod.fst o * scoreSq π g o * cellVar ρ Prod.fst bs o =
      scoreSq π g o * (cellMass ρ Prod.fst o * cellVar ρ Prod.fst bs o) by ring,
      cellMass_mul_cellVar hρ Prod.fst bs o, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.1 hx).2]
    simp only [hbv, bestVisibleBaseline]
    ring
  · exact Finset.sum_nonneg fun o _ => mul_nonneg (mul_nonneg (Finset.sum_nonneg fun x _ => hρ x)
      (hG0 o)) (div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hρ x) (sq_nonneg _))
        (Finset.sum_nonneg fun x _ => hρ x))
  · rw [(best_hidden_baseline ρ π q g hρ hπ (fun x => bv x.1)).2.2.1]
    exact forall_congr' fun x => imp_congr_right fun _ => eq_comm

/-- **Behind one visible text, with an easy and a hard question equally likely, two equally likely
answers with the scores $1/2$ and $-1/2$, and mean rewards $1$ and $4/5$ for the easy question and
$1/5$ and $0$ for the hard one: the best hidden baseline is $9/10$ and $1/10$, the best visible
baseline is $1/2$, and the mean square of the estimate is $21/200$ without a baseline, $17/400$ with
the best visible baseline and $1/400$ with the best hidden baseline, while the squared norm of the
gradient is $1/400$.** Let what the policy sees take one value and the hidden part be the easy or
the hard question, each with probability $1/2$. The two answers have probability $1/2$ each and the
real scores $1/2$ and $-1/2$, the score of the first logit of a softmax policy with equal logits.
The mean rewards are $1$ and $4/5$ for the two answers to the easy question, of mean $9/10$, and
$1/5$ and $0$ to the hard one, of mean $1/10$. With the best hidden baseline $b^\star$, the best
visible baseline $b^\circ$ and the mean square $M$ of the estimate $(q - b)\, g$:

1. $b^\star = 9/10$ for the easy question;
2. $b^\star = 1/10$ for the hard question;
3. $b^\circ = 1/2$;
4. $M(0) = 21/200$;
5. $M(b^\circ) = 17/400$;
6. $M(b^\star) = 1/400$;
7. the gradient $\nabla = E[q\, g]$ has $|\nabla|^2 = 1/400$.

Source: derived here. -/
theorem easy_and_hard_question :
    let ρ : Unit × Bool → ℝ := fun _ => 1 / 2
    let π : Unit → Bool → ℝ := fun _ _ => 1 / 2
    let g : Unit → Bool → ℝ := fun _ a => if a then 1 / 2 else -(1 / 2)
    let q : Unit × Bool → Bool → ℝ := fun x a =>
      if x.2 then (if a then 1 else 4 / 5) else (if a then 1 / 5 else 0)
    bestBaseline π q g ((), true) = 9 / 10 ∧ bestBaseline π q g ((), false) = 1 / 10 ∧
    bestVisibleBaseline ρ π q g () = 1 / 2 ∧
    meanSquare ρ π q g (fun _ => 0) = 21 / 200 ∧
    meanSquare ρ π q g (fun x => bestVisibleBaseline ρ π q g x.1) = 17 / 400 ∧
    meanSquare ρ π q g (bestBaseline π q g) = 1 / 400 ∧
    ‖∑ x, ∑ a, (ρ x * π x.1 a) • (q x a • g x.1 a)‖ ^ 2 = 1 / 400 := by
  intro ρ π g q
  have hb1 : bestBaseline π q g ((), true) = 9 / 10 := by
    simp only [bestBaseline, scoreSq, Fintype.sum_bool, π, q, g, ↓reduceIte, Bool.false_eq_true,
      Real.norm_eq_abs]
    norm_num
  have hb0 : bestBaseline π q g ((), false) = 1 / 10 := by
    simp only [bestBaseline, scoreSq, Fintype.sum_bool, π, q, g, ↓reduceIte, Bool.false_eq_true,
      Real.norm_eq_abs]
    norm_num
  have hbs : bestBaseline π q g = fun x => if x.2 then 9 / 10 else 1 / 10 := by
    funext x
    obtain ⟨u, s⟩ := x
    cases u
    cases s
    · simpa using hb0
    · simpa using hb1
  have hbv : bestVisibleBaseline ρ π q g () = 1 / 2 := by
    simp only [bestVisibleBaseline, cellMean, cellMass, hbs, ρ]
    simp [Fintype.sum_prod_type]
    norm_num
  refine ⟨hb1, hb0, hbv, ?_, ?_, ?_, ?_⟩
  · simp [meanSquare, Fintype.sum_prod_type, ρ, π, q, g]
    norm_num
  · have : (fun x : Unit × Bool => bestVisibleBaseline ρ π q g x.1) = fun _ => 1 / 2 := by
      funext x
      rw [hbv]
    rw [this]
    simp [meanSquare, Fintype.sum_prod_type, ρ, π, q, g]
    norm_num
  · rw [hbs]
    simp [meanSquare, Fintype.sum_prod_type, ρ, π, q, g]
    norm_num
  · simp [Fintype.sum_prod_type, ρ, π, q, g]
    norm_num

end Cslib.MachineLearning.HiddenInformationBaseline
