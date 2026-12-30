/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.SoftmaxEntropy

/-!
# Answers that do not finish and the policy gradient

Some answers of a language model hit the length limit before they end, and they cannot be graded. A
common remedy is to leave them out of the update. Is this harmless? Here $Y$ is a nonempty finite
set of answers to one prompt and $\pi$ the softmax policy of logits $z \in \mathbb{R}^Y$. An answer
$y$ drawn from $\pi$ finishes with probability $f(y) \in [0, 1]$, and its reward given $y$ and that
it finishes has mean $r(y)$, an assumption on conditional means. Let $Z = \sum_y \pi(y) f(y)$ be the
probability to finish, $S = \sum_y \pi(y) f(y) r(y)$ the mean reward when an unfinished answer
counts $0$, and $A = S/Z$ the mean reward of an answer given that it finishes. The gradient of
$\log \pi(y)$ in the logits, the score, is $e_y - \pi$. For a number $b$, the baseline, the mean
update over the finished answers is the mean of $(\text{reward} - b)(e_y - \pi)$ for an answer drawn
from $\pi$ given that it finishes, that is $\sum_y q(y)(r(y) - b)(e_y - \pi)$ with
$q(y) = \pi(y) f(y)/Z$; the mean update that keeps the unfinished answers with reward $0$ is
$\sum_y \pi(y)(f(y) r(y) - b)(e_y - \pi)$. For conditional means, finished-only updates and
derivatives involving $\log Z$ or $S/Z$ assume $Z > 0$.

* `finishProb`, `zeroCountedReward`, `finishedMean`: the numbers $Z$, $S$ and $A$.
* `finishedUpdate`, `keptUpdate`: the two mean updates.
* `hasFDerivAt_finished`: the score is $e_y - \pi$; the gradients of $Z$, $\log Z$, $S$ and $A$ in
  the logits are $\pi(y)(f(y) - Z)$, $\pi(y)(f(y) - Z)/Z$, $\pi(y)(f(y) r(y) - S)$ and
  $q(y)(r(y) - A)$; $\nabla S = Z\, \nabla A + A\, \nabla Z$; and $\nabla S = c\, \nabla A$ when
  $f = c$ is constant.
* `finishedUpdate_eq`: for $Z > 0$ the mean update over the finished answers is
  $\nabla S/Z - b\, \nabla \log Z$, with coordinate $q(y)(r(y) - b) - (A - b)\pi(y)$; it is
  $\nabla S/Z$ for $b = 0$ and $\nabla A$ for $b = A$.
* `keptUpdate_eq`: the mean update that keeps the unfinished answers with reward $0$ is $\nabla S$,
  for every baseline $b$.
* `two_answers_opposite`: for two answers with $f(0), f(1) > 0$,
  $\langle \nabla A, \nabla S \rangle$ is a positive multiple of
  $(r(1) - r(0))(f(1) r(1) - f(0) r(0))$; for $f = (1, 1/20)$ and $r = (1/2, 1)$ it is negative at
  every softmax policy, while $A < 1$ and $S < 1/2$.
* `finishedMean_le_and_tendsto`: for $f \ge 0$ and $Z > 0$, $A$ is at most every bound of $r$ on the
  answers with $f > 0$; along the logits $z + t\, e_{y_0}$ with $f(y_0) > 0$, $A$ tends to $r(y_0)$
  and $S$ to $f(y_0) r(y_0)$ as $t \to \infty$.

**Reading.** For $0 \le f \le 1$, $Z > 0$ and the conditional means above, leaving out the
unfinished answers keeps the direction of $\nabla S$ without a baseline, where the mean update is
$\nabla S/Z$, and in general not with the mean $A$ of the finished answers as baseline, where the
mean update is $\nabla A$, the gradient of the mean reward given that an answer finishes. Since
$\nabla A = (\nabla S - A\, \nabla Z)/Z$, the part $A\, \nabla Z/Z$, which for $A > 0$ pushes
towards finishing, is lost, and the update only compares the finished answers with one another,
through the coordinates $q(y)(r(y) - A)$. Small steps along this mean update raise $A$ wherever
$\nabla A \ne 0$, and softmax policies bring $A$ near the reward $r(y_0)$ of an answer that finishes
with any positive probability $f(y_0)$, however small, while $S$ is then near $f(y_0) r(y_0)$: with
two answers, $f = (1, 1/20)$ and $r = (1/2, 1)$, $\nabla A$ and $\nabla S$ point in opposite
directions at every softmax policy, $A$ approaches $1$ and $S$ approaches $1/20$ along the logits
$z + t\, e_1$, while $S$ approaches $1/2$ along $z + t\, e_0$. In the same model, counting an
unfinished answer as $0$, with the same baseline for all answers, gives the mean update $\nabla S$
for every baseline. When every answer finishes with the same probability $f_0 > 0$,
$\nabla S = f_0\, \nabla A$, and leaving out the unfinished answers only rescales the update.

**Not claimed:** mean updates of finite batches, which are ratios of sums; a baseline computed from
the same batch; partial credit for unfinished answers; how the length limit is chosen.

## References

* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of Policy Gradient Methods:
  Optimality, Approximation, and Distribution Shift*, arXiv:1908.00261v5, equation (10) and Lemma
  C.1 (not read; unverified); JMLR 22(98) (2021), equation (10) and Lemma 40 (not read; unverified).
* A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms*,
  https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf, Lemma 12.2 (not read; unverified).
* G. Cui et al., *The Entropy Mechanism of Reinforcement Learning for Reasoning Language Models*,
  preprint, 2025 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards

open Finset Real Filter Topology

variable {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- **Finishing probability.** For a nonempty finite set $Y$, logits $z \in \mathbb{R}^Y$ and
$f \in \mathbb{R}^Y$, the number $Z = \sum_y \pi(y) f(y)$ with $\pi$ the softmax policy of $z$. For
$0 \le f \le 1$, with $f(y)$ the probability that the answer $y$ finishes, it is the probability
that an answer drawn from $\pi$ finishes.

Source: introduced here. -/
noncomputable def finishProb (z f : Y → ℝ) : ℝ := f ⬝ᵥ softmax z

/-- **Mean reward with unfinished answers counted as zero.** For a nonempty finite set $Y$, logits
$z \in \mathbb{R}^Y$ and $f, r \in \mathbb{R}^Y$, the number $S = \sum_y \pi(y) f(y) r(y)$ with
$\pi$ the softmax policy of $z$. For $0 \le f \le 1$, with $f(y)$ the probability that $y$ finishes
and $r(y)$ the mean reward of $y$ given $y$ and that it finishes, it is the mean reward of an answer
drawn from $\pi$ when an unfinished answer counts $0$.

Source: introduced here. -/
noncomputable def zeroCountedReward (z f r : Y → ℝ) : ℝ := (f * r) ⬝ᵥ softmax z

/-- **Mean reward of the finished answers.** For a nonempty finite set $Y$, logits
$z \in \mathbb{R}^Y$ and $f, r \in \mathbb{R}^Y$, the number $A = S/Z$ with $Z = \sum_y \pi(y) f(y)$
and $S = \sum_y \pi(y) f(y) r(y)$ for the softmax policy $\pi$ of $z$, and $A = 0$ when $Z = 0$. For
$0 \le f \le 1$, $Z > 0$, $f(y)$ the probability that $y$ finishes and $r(y)$ the mean reward of $y$
given $y$ and that it finishes, it is the mean reward of an answer drawn from $\pi$ given that it
finishes.

Source: introduced here. -/
noncomputable def finishedMean (z f r : Y → ℝ) : ℝ := zeroCountedReward z f r / finishProb z f

/-- **Mean update over the finished answers.** For a nonempty finite set $Y$, logits
$z \in \mathbb{R}^Y$, $f, r \in \mathbb{R}^Y$ and a baseline $b \in \mathbb{R}$, the vector with
coordinates $\sum_y q(y)(r(y) - b)(\delta_{y'y} - \pi(y'))$, $y' \in Y$, where $\pi$ is the softmax
policy of $z$, $Z = \sum_y \pi(y) f(y)$ and $q(y) = \pi(y) f(y)/Z$. For $0 \le f \le 1$ and $Z > 0$,
with $f(y)$ the probability that $y$ finishes and $r(y)$ the mean reward of $y$ given $y$ and that
it finishes, $q$ is the law of an answer drawn from $\pi$ given that it finishes, and the vector is
the mean of $(\text{reward} - b)$ times the score $e_y - \pi$ over this law.

Source: introduced here. -/
noncomputable def finishedUpdate (z f r : Y → ℝ) (b : ℝ) (y' : Y) : ℝ :=
  ∑ y, softmax z y * f y / finishProb z f * (r y - b) * ((if y' = y then 1 else 0) - softmax z y')

/-- **Mean update with the unfinished answers kept with reward zero.** For a nonempty finite set
$Y$, logits $z \in \mathbb{R}^Y$, $f, r \in \mathbb{R}^Y$ and a baseline $b \in \mathbb{R}$, the
vector with coordinates $\sum_y \pi(y)(f(y) r(y) - b)(\delta_{y'y} - \pi(y'))$, $y' \in Y$, where
$\pi$ is the softmax policy of $z$. For $0 \le f \le 1$, with $f(y)$ the probability that $y$
finishes and $r(y)$ the mean reward of $y$ given $y$ and that it finishes, $f(y) r(y)$ is the mean
of the reward times the indicator of finishing given $y$, and the vector is the mean of
$(\text{reward} \cdot 1[\text{finished}] - b)$ times the score $e_y - \pi$ for an answer drawn from
$\pi$.

Source: introduced here. -/
noncomputable def keptUpdate (z f r : Y → ℝ) (b : ℝ) (y' : Y) : ℝ :=
  ∑ y, softmax z y * (f y * r y - b) * ((if y' = y then 1 else 0) - softmax z y')

omit [DecidableEq Y] [Nonempty Y] in
-- The finishing probability and the reward counted with zero as softmax sums.
private theorem finishProb_eq (z f : Y → ℝ) : finishProb z f = ∑ y, softmax z y * f y := by
  simp only [finishProb, dotProduct, mul_comm]

omit [DecidableEq Y] [Nonempty Y] in
-- The reward counted with zero as a softmax sum.
private theorem zeroCountedReward_eq (z f r : Y → ℝ) :
    zeroCountedReward z f r = ∑ y, softmax z y * (f y * r y) := by
  simp only [zeroCountedReward, dotProduct, Pi.mul_apply, mul_comm]

omit [Nonempty Y] in
-- A sum `∑ y, g y (δ_{y' y} - π y')` against the score.
private theorem sum_mul_score (z : Y → ℝ) (g : Y → ℝ) (y' : Y) :
    ∑ y, g y * ((if y' = y then 1 else 0) - softmax z y') = g y' - softmax z y' * ∑ y, g y := by
  simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true,
    ← sum_mul]
  ring

/-! ### Gradients -/

omit [DecidableEq Y] in
/-- **For a softmax policy with logits $z$ and $Z = \sum_y \pi(y) f(y) > 0$, the score of $y$ is
$e_y - \pi$, the gradients of $Z$, $\log Z$, $S = \sum_y \pi(y) f(y) r(y)$ and $A = S/Z$ are
$\pi(y)(f(y) - Z)$, $\pi(y)(f(y) - Z)/Z$, $\pi(y)(f(y) r(y) - S)$ and $\pi(y) f(y)(r(y) - A)/Z$,
$\nabla S = Z\, \nabla A + A\, \nabla Z$, and $\nabla S = c\, \nabla A$ when $f = c$ is constant.**
Let $Y$ be a nonempty finite set of answers to one prompt, $z \in \mathbb{R}^Y$ the logits of the
softmax policy $\pi(y) = e^{z_y}/\sum_{y'} e^{z_{y'}}$, and $f, r \in \mathbb{R}^Y$. Write
$Z = \sum_y \pi(y) f(y)$, $S = \sum_y \pi(y) f(y) r(y)$ and, for $Z \ne 0$, $A = S/Z$. Suppose
$Z > 0$. In the model, an answer $y$ drawn from $\pi$ ends before the length limit (finishes) with
probability $f(y) \in [0, 1]$, an unfinished answer cannot be graded, and the reward of $y$ given
$y$ and that it finishes has mean $r(y)$ (an assumption on conditional means); then $Z$ is the
probability that an answer finishes, $S$ the mean reward when an unfinished answer counts $0$, and
$A$ the mean reward of an answer given that it finishes. Then:

1. for every $y$, the derivative of $w \mapsto \log \pi_w(y)$ at $z$ is
   $v \mapsto v_y - \sum_{y'} \pi(y') v_{y'}$: the gradient $e_y - \pi$;
2. $Z$ has gradient $(\pi(y)(f(y) - Z))_y$;
3. $\log Z$ has gradient $(\pi(y)(f(y) - Z)/Z)_y$;
4. $S$ has gradient $(\pi(y)(f(y) r(y) - S))_y$;
5. $A$ has gradient $(\pi(y) f(y)(r(y) - A)/Z)_y$;
6. $\nabla S = Z\, \nabla A + A\, \nabla Z$ coordinatewise;
7. if $f(y) = c$ for every $y$, then $\nabla S = c\, \nabla A$.

Each gradient means that the function of the logits has at $z$ the derivative
$v \mapsto \sum_y v_y g(y)$.

Source: derived here, except that items 2 and 4, for every $f$ and $r$, are for one state, discount
$0$ and the rewards $f$ and $f r$ the policy gradient theorem for softmax policies, and that item 5
is it when $f > 0$ everywhere, since $A$ is then the mean of $r$ under the softmax policy of the
logits $z + \log f$: A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of Policy
Gradient Methods: Optimality, Approximation, and Distribution Shift*, arXiv:1908.00261v5, equation
(10) and Lemma C.1 (not read; unverified); JMLR 22(98) (2021), equation (10) and Lemma 40 (not read;
unverified); A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
Algorithms*, https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf, Lemma 12.2 (not read;
unverified); and, with the same rewards, they are the gradient of the expected reward of a softmax
policy: G. Cui et al., *The Entropy Mechanism of Reinforcement Learning for Reasoning Language
Models*, preprint, 2025 (not read; unverified), for a softmax policy updated by one small
policy-gradient step, to first order in the step; the gradient for every real reward is derived in
the library. The rest is derived here. -/
theorem hasFDerivAt_finished (z f r : Y → ℝ) (hZ : 0 < finishProb z f) :
    (∀ y, HasFDerivAt (fun w ↦ log (softmax w y))
      (ContinuousLinearMap.proj y - dotL (softmax z)) z) ∧
    HasFDerivAt (fun w ↦ finishProb w f)
      (dotL fun y ↦ softmax z y * (f y - finishProb z f)) z ∧
    HasFDerivAt (fun w ↦ log (finishProb w f))
      (dotL fun y ↦ softmax z y * (f y - finishProb z f) / finishProb z f) z ∧
    HasFDerivAt (fun w ↦ zeroCountedReward w f r)
      (dotL fun y ↦ softmax z y * (f y * r y - zeroCountedReward z f r)) z ∧
    HasFDerivAt (fun w ↦ finishedMean w f r)
      (dotL fun y ↦ softmax z y * f y * (r y - finishedMean z f r) / finishProb z f) z ∧
    (∀ y, softmax z y * (f y * r y - zeroCountedReward z f r) =
      finishProb z f * (softmax z y * f y * (r y - finishedMean z f r) / finishProb z f) +
        finishedMean z f r * (softmax z y * (f y - finishProb z f))) ∧
    ∀ c, (∀ y, f y = c) → ∀ y, softmax z y * (f y * r y - zeroCountedReward z f r) =
      c * (softmax z y * f y * (r y - finishedMean z f r) / finishProb z f) := by
  set Z := finishProb z f with hZdef
  set S := zeroCountedReward z f r with hSdef
  have hZne : Z ≠ 0 := hZ.ne'
  have hZd : HasFDerivAt (fun w ↦ finishProb w f)
      (dotL fun y ↦ softmax z y * (f y - Z)) z := hasFDerivAt_dotProduct_softmax f z
  have hSd : HasFDerivAt (fun w ↦ zeroCountedReward w f r)
      (dotL fun y ↦ softmax z y * (f y * r y - S)) z := by
    exact hasFDerivAt_dotProduct_softmax (f * r) z
  refine ⟨fun y ↦ ?_, hZd, ?_, hSd, ?_, fun y ↦ ?_, fun c hc y ↦ ?_⟩
  · have h := (hasFDerivAt_apply y z).sub (hasFDerivAt_logSumExp z)
    convert h using 1
    funext w
    exact log_softmax w y
  · convert hZd.log hZne using 1
    ext v
    simp only [dotL_apply, smul_apply, smul_eq_mul, dotProduct, mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    simp only [← hZdef]
    field_simp
  · have hinv := (hasDerivAt_inv hZne).comp_hasFDerivAt z hZd
    have hmul := hSd.mul hinv
    convert hmul using 1
    · funext w; simp only [finishedMean, div_eq_mul_inv]; rfl
    · ext v
      simp only [dotL_apply, add_apply, smul_apply,
        smul_eq_mul, dotProduct, Function.comp, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y _ ↦ ?_
      simp only [finishedMean, ← hZdef, ← hSdef]
      field_simp
      ring
  · simp only [finishedMean, ← hZdef, ← hSdef]
    field_simp
    ring
  · have hZc : Z = c := by
      rw [hZdef, finishProb_eq]
      simp only [hc, ← sum_mul, sum_softmax, one_mul]
    simp only [finishedMean, ← hZdef, ← hSdef, hc]
    rw [← hZc]
    field_simp

/-! ### The two updates -/

omit [Nonempty Y] in
/-- **For a softmax policy with $Z > 0$ and a baseline $b$, the mean update over the finished
answers is $\nabla S/Z - b\, \nabla \log Z$, with coordinate $q(y)(r(y) - b) - (A - b)\pi(y)$,
$q(y) = \pi(y) f(y)/Z$; it is $\nabla S/Z$ for $b = 0$ and $\nabla A$ for $b = A$.** Let $Y$ be a
nonempty finite set of answers to one prompt, $z \in \mathbb{R}^Y$ the logits of the softmax policy
$\pi(y) = e^{z_y}/\sum_{y'} e^{z_{y'}}$, and $f, r \in \mathbb{R}^Y$. Write
$Z = \sum_y \pi(y) f(y)$, $S = \sum_y \pi(y) f(y) r(y)$ and, for $Z \ne 0$, $A = S/Z$. Suppose
$Z > 0$. In the model, an answer $y$ drawn from $\pi$ ends before the length limit (finishes) with
probability $f(y) \in [0, 1]$, an unfinished answer cannot be graded, and the reward of $y$ given
$y$ and that it finishes has mean $r(y)$ (an assumption on conditional means); then $Z$ is the
probability that an answer finishes, $S$ the mean reward when an unfinished answer counts $0$, and
$A$ the mean reward of an answer given that it finishes. The mean update over the finished answers
is then the mean of $(\text{reward} - b)(e_y - \pi)$ for an answer drawn from $\pi$ given that it
finishes. For every $b \in \mathbb{R}$ its coordinate $y$:

1. is $q(y)(r(y) - b) - (A - b)\pi(y)$;
2. is $\pi(y)(f(y) r(y) - S)/Z - b\, \pi(y)(f(y) - Z)/Z$, the coordinate $y$ of
   $\nabla S/Z - b\, \nabla \log Z$;
3. for $b = 0$, is $\pi(y)(f(y) r(y) - S)/Z$, the coordinate $y$ of $\nabla S/Z$;
4. for $b = A$, is $\pi(y) f(y)(r(y) - A)/Z$, the coordinate $y$ of $\nabla A$.

Source: derived here, except that the gradient of $S$ in item 3, for the reward $f r$, and the
gradient of $A$ in item 4 when $f > 0$ everywhere, where $A$ is the mean of $r$ under the softmax
policy of the logits $z + \log f$, are for one state and discount $0$ the policy gradient theorem
for softmax policies: A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of Policy
Gradient Methods: Optimality, Approximation, and Distribution Shift*, arXiv:1908.00261v5, equation
(10) and Lemma C.1 (not read; unverified); JMLR 22(98) (2021), equation (10) and Lemma 40 (not read;
unverified); A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
Algorithms*, https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf, Lemma 12.2 (not read;
unverified); and, with the same rewards, they are the gradient of the expected reward of a softmax
policy: G. Cui et al., *The Entropy Mechanism of Reinforcement Learning for Reasoning Language
Models*, preprint, 2025 (not read; unverified), for a softmax policy updated by one small
policy-gradient step, to first order in the step; the gradient for every real reward is derived in
the library. That the mean update has these values is derived here. -/
theorem finishedUpdate_eq (z f r : Y → ℝ) (hZ : 0 < finishProb z f) (b : ℝ) :
    (∀ y, finishedUpdate z f r b y = softmax z y * f y / finishProb z f * (r y - b) -
      (finishedMean z f r - b) * softmax z y) ∧
    (∀ y, finishedUpdate z f r b y =
      softmax z y * (f y * r y - zeroCountedReward z f r) / finishProb z f -
        b * (softmax z y * (f y - finishProb z f) / finishProb z f)) ∧
    (∀ y, finishedUpdate z f r 0 y =
      softmax z y * (f y * r y - zeroCountedReward z f r) / finishProb z f) ∧
    ∀ y, finishedUpdate z f r (finishedMean z f r) y =
      softmax z y * f y * (r y - finishedMean z f r) / finishProb z f := by
  have hZne : finishProb z f ≠ 0 := hZ.ne'
  -- the mean of `r - b` over the finished answers is `A - b`
  have hmean : ∀ b : ℝ, ∑ y, softmax z y * f y / finishProb z f * (r y - b) =
      finishedMean z f r - b := by
    intro b
    have h1 : ∑ y, softmax z y * f y / finishProb z f * (r y - b) =
        (∑ y, softmax z y * (f y * r y) - b * ∑ y, softmax z y * f y) / finishProb z f := by
      rw [mul_sum, ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun y _ ↦ by ring
    rw [h1, ← zeroCountedReward_eq, ← finishProb_eq, finishedMean]
    field_simp
  have h1 : ∀ (b : ℝ) y, finishedUpdate z f r b y =
      softmax z y * f y / finishProb z f * (r y - b) - (finishedMean z f r - b) * softmax z y := by
    intro b y
    unfold finishedUpdate
    rw [sum_mul_score z (fun y ↦ softmax z y * f y / finishProb z f * (r y - b)) y, hmean]
    ring
  have h2 : ∀ (b : ℝ) y, softmax z y * f y / finishProb z f * (r y - b) -
      (finishedMean z f r - b) * softmax z y =
      softmax z y * (f y * r y - zeroCountedReward z f r) / finishProb z f -
        b * (softmax z y * (f y - finishProb z f) / finishProb z f) := by
    intro b y
    rw [finishedMean]
    field_simp
    ring
  refine ⟨h1 b, fun y ↦ (h1 b y).trans (h2 b y), fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [(h1 0 y).trans (h2 0 y)]; ring
  · rw [h1, sub_self, zero_mul, sub_zero]
    ring

/-- **For a softmax policy and every baseline $b$, the mean update that keeps the unfinished answers
with reward zero is $\nabla S$, with coordinate $\pi(y)(f(y) r(y) - S)$.** Let $Y$ be a nonempty
finite set of answers, $z \in \mathbb{R}^Y$ the logits of the softmax policy $\pi$,
$f, r \in \mathbb{R}^Y$, $b \in \mathbb{R}$ and $S = \sum_y \pi(y) f(y) r(y)$. In the model, an
answer $y$ drawn from $\pi$ finishes with probability $f(y) \in [0, 1]$ and its reward given $y$ and
that it finishes has mean $r(y)$; then $S$ is the mean reward when an unfinished answer counts $0$,
and the update is the mean of $(\text{reward} \cdot 1[\text{finished}] - b)(e_y - \pi)$. Then for
every $y$ its coordinate $y$ is $\pi(y)(f(y) r(y) - S)$, whatever $b$.

Source: derived here, except that this is, for one state, discount $0$ and the reward $f r$, the
policy gradient theorem for softmax policies, stated as a mean over the score with a baseline: A.
Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of Policy Gradient Methods:
Optimality, Approximation, and Distribution Shift*, arXiv:1908.00261v5, equation (10) and Lemma C.1
(not read; unverified); JMLR 22(98) (2021), equation (10) and Lemma 40 (not read; unverified); A.
Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms*,
https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf, Lemma 12.2 (not read; unverified); and,
with the same reward, the gradient of the expected reward of a softmax policy: G. Cui et al., *The
Entropy Mechanism of Reinforcement Learning for Reasoning Language Models*, preprint, 2025 (not
read; unverified), for a softmax policy updated by one small policy-gradient step, to first order in
the step; the gradient for every real reward is derived in the library. -/
theorem keptUpdate_eq (z f r : Y → ℝ) (b : ℝ) (y : Y) :
    keptUpdate z f r b y = softmax z y * (f y * r y - zeroCountedReward z f r) := by
  unfold keptUpdate
  rw [sum_mul_score z (fun y ↦ softmax z y * (f y * r y - b)) y]
  have h : ∑ y, softmax z y * (f y * r y - b) = zeroCountedReward z f r - b := by
    rw [zeroCountedReward_eq]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_softmax, one_mul]
  rw [h]
  ring

/-! ### Two answers -/

/-- **For two answers with $f(0), f(1) > 0$ and every softmax policy,
$\langle \nabla A, \nabla S \rangle$ is a positive multiple of
$(r(1) - r(0))(f(1) r(1) - f(0) r(0))$; for $f = (1, 1/20)$ and $r = (1/2, 1)$ it is negative at
every softmax policy, with $A < 1$ and $S < 1/2$.** Let $Y = \{0, 1\}$, $z \in \mathbb{R}^2$ the
logits of the softmax policy $\pi$, $f, r \in \mathbb{R}^2$ with $f(0), f(1) > 0$,
$Z = \sum_y \pi(y) f(y)$, $S = \sum_y \pi(y) f(y) r(y)$ and $A = S/Z$, with the gradients
$\nabla A(y) = \pi(y) f(y)(r(y) - A)/Z$ and $\nabla S(y) = \pi(y)(f(y) r(y) - S)$ in the logits.
Then:

1. there is $c > 0$ with
   $\langle \nabla A, \nabla S \rangle = c\,(r(1) - r(0))(f(1) r(1) - f(0) r(0))$, so the two sides
   are $0$ together, exactly when $r(0) = r(1)$ or $f(0) r(0) = f(1) r(1)$;
2. $\langle \nabla A, \nabla S \rangle < 0$ if and only if
   $(r(1) - r(0))(f(1) r(1) - f(0) r(0)) < 0$;
3. for $f = (1, 1/20)$, $r = (1/2, 1)$ and every logits $w$:
   $\langle \nabla A, \nabla S \rangle < 0$, $A < 1$ and $S < 1/2$ at the softmax policy of $w$.

The gradients have two coordinates of sum $0$ each, so in item 3 they point in opposite directions
at every softmax policy.

Source: derived here. -/
theorem two_answers_opposite (z f r : Fin 2 → ℝ) (hf0 : 0 < f 0) (hf1 : 0 < f 1) :
    (∃ c > 0, ∑ y, softmax z y * f y * (r y - finishedMean z f r) / finishProb z f *
        (softmax z y * (f y * r y - zeroCountedReward z f r)) =
      c * ((r 1 - r 0) * (f 1 * r 1 - f 0 * r 0))) ∧
    (∑ y, softmax z y * f y * (r y - finishedMean z f r) / finishProb z f *
        (softmax z y * (f y * r y - zeroCountedReward z f r)) < 0 ↔
      (r 1 - r 0) * (f 1 * r 1 - f 0 * r 0) < 0) ∧
    ∀ w : Fin 2 → ℝ,
      ∑ y, softmax w y * ![1, 1 / 20] y *
          (![1 / 2, 1] y - finishedMean w ![1, 1 / 20] ![1 / 2, 1]) / finishProb w ![1, 1 / 20] *
        (softmax w y * (![1, 1 / 20] y * ![1 / 2, 1] y -
          zeroCountedReward w ![1, 1 / 20] ![1 / 2, 1])) < 0 ∧
      finishedMean w ![1, 1 / 20] ![1 / 2, 1] < 1 ∧
      zeroCountedReward w ![1, 1 / 20] ![1 / 2, 1] < 1 / 2 := by
  -- the inner product as a positive multiple of `(r₁ - r₀)(f₁ r₁ - f₀ r₀)`
  have key : ∀ (z f r : Fin 2 → ℝ), 0 < f 0 → 0 < f 1 →
      ∑ y, softmax z y * f y * (r y - finishedMean z f r) / finishProb z f *
        (softmax z y * (f y * r y - zeroCountedReward z f r)) =
      2 * (softmax z 0 * softmax z 1) ^ 2 * (f 0 * f 1) / finishProb z f ^ 2 *
        ((r 1 - r 0) * (f 1 * r 1 - f 0 * r 0)) := by
    intro z f r hf0 hf1
    have hs : softmax z 0 + softmax z 1 = 1 := by
      have := sum_softmax z
      rwa [Fin.sum_univ_two] at this
    have hp0 := softmax_pos z 0
    have hp1 := softmax_pos z 1
    have hZ : finishProb z f = softmax z 0 * f 0 + softmax z 1 * f 1 := by
      rw [finishProb_eq, Fin.sum_univ_two]
    have hS : zeroCountedReward z f r =
        softmax z 0 * (f 0 * r 0) + softmax z 1 * (f 1 * r 1) := by
      rw [zeroCountedReward_eq, Fin.sum_univ_two]
    have hZpos : 0 < softmax z 0 * f 0 + softmax z 1 * f 1 := by positivity
    rw [Fin.sum_univ_two, finishedMean, hZ, hS]
    have h1 : softmax z 1 = 1 - softmax z 0 := by linarith
    rw [h1] at hZpos ⊢
    field_simp
    ring
  have pos : ∀ (z f : Fin 2 → ℝ), 0 < f 0 → 0 < f 1 →
      0 < 2 * (softmax z 0 * softmax z 1) ^ 2 * (f 0 * f 1) / finishProb z f ^ 2 := by
    intro z f hf0 hf1
    have hZpos : 0 < finishProb z f := by
      rw [finishProb_eq, Fin.sum_univ_two]
      have := softmax_pos z 0
      have := softmax_pos z 1
      positivity
    have := softmax_pos z 0
    have := softmax_pos z 1
    positivity
  refine ⟨⟨_, pos z f hf0 hf1, key z f r hf0 hf1⟩, ?_, fun w ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [key z f r hf0 hf1]
    exact ⟨fun h ↦ neg_of_mul_neg_right h (pos z f hf0 hf1).le,
      fun h ↦ mul_neg_of_pos_of_neg (pos z f hf0 hf1) h⟩
  · rw [key w _ _ (by norm_num) (by norm_num)]
    exact mul_neg_of_pos_of_neg (pos w _ (by norm_num) (by norm_num)) (by norm_num)
  · have hp0 := softmax_pos w 0
    have hp1 := softmax_pos w 1
    rw [finishedMean, zeroCountedReward_eq, finishProb_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      div_lt_one (by norm_num; positivity)]
    norm_num
    linarith
  · have hs : softmax w 0 + softmax w 1 = 1 := by
      have := sum_softmax w
      rwa [Fin.sum_univ_two] at this
    have hp1 := softmax_pos w 1
    rw [zeroCountedReward_eq, Fin.sum_univ_two]
    norm_num
    linarith

/-! ### The largest mean among the finished answers -/

omit [Nonempty Y] in
-- Along the logits `z + t e_{y₀}` the softmax tends to the point mass at `y₀`.
private theorem tendsto_softmax_single (z : Y → ℝ) (y₀ y : Y) :
    Tendsto (fun t : ℝ ↦ softmax (z + t • Pi.single y₀ 1) y) atTop
      (𝓝 (if y = y₀ then 1 else 0)) := by
  -- subtract `t` from every logit
  set w : ℝ → Y → ℝ := fun t j ↦ if j = y₀ then z j else z j - t with hw
  have hshift : ∀ t, softmax (z + t • Pi.single y₀ 1) y = softmax (w t) y := by
    intro t
    rw [← softmax_add_const (w t) t y]
    congr 1
    funext j
    by_cases hj : j = y₀
    · subst hj; simp [hw]
    · simp [hw, hj]
  have hexp : ∀ j, Tendsto (fun t ↦ exp (w t j)) atTop (𝓝 (if j = y₀ then exp (z y₀) else 0)) := by
    intro j
    by_cases hj : j = y₀
    · subst hj; simp [hw]
    · simp only [hw, hj, ite_false, exp_sub]
      have := (tendsto_exp_atTop.inv_tendsto_atTop).const_mul (exp (z j))
      simpa [div_eq_mul_inv] using this
  have hden : Tendsto (fun t ↦ ∑ j, exp (w t j)) atTop (𝓝 (exp (z y₀))) := by
    have := tendsto_finsetSum (univ : Finset Y) fun j _ ↦ hexp j
    simpa using this
  have h := (hexp y).div hden (exp_pos _).ne'
  have hfun : (fun t : ℝ ↦ softmax (z + t • Pi.single y₀ 1) y) =
      fun t ↦ exp (w t y) / ∑ j, exp (w t j) := funext fun t ↦ by rw [hshift]; rfl
  rw [hfun]
  convert h using 2
  by_cases hy : y = y₀
  · simp only [hy, ite_true, div_self (exp_pos _).ne']
  · simp only [hy, ite_false, zero_div]

/-- **For $f \ge 0$ and $Z > 0$, the mean $A$ of the finished answers is at most every bound of $r$
on the answers with $f > 0$; along the logits $z + t\, e_{y_0}$ with $f(y_0) > 0$, $A$ tends to
$r(y_0)$ and $S$ to $f(y_0) r(y_0)$ as $t \to \infty$.** Let $Y$ be a nonempty finite set of
answers, $z \in \mathbb{R}^Y$ the logits of the softmax policy $\pi$, $f, r \in \mathbb{R}^Y$ with
$f \ge 0$, $Z = \sum_y \pi(y) f(y)$, $S = \sum_y \pi(y) f(y) r(y)$ and $A = S/Z$. Then:

1. if $Z > 0$ and $r(y) \le m$ for every $y$ with $f(y) > 0$, then $A \le m$;
2. for every $y_0$ with $f(y_0) > 0$, at the softmax policy of the logits $z + t\, e_{y_0}$, $A$
   tends to $r(y_0)$ and $S$ tends to $f(y_0) r(y_0)$ as $t \to \infty$.

If some answer has positive finishing probability, the largest value of $r$ on the answers with
$f > 0$ bounds $A$ and is approached by softmax policies, whatever $f$ is on those answers, while
$S$ is then near $f(y_0) r(y_0)$.

Source: derived here. -/
theorem finishedMean_le_and_tendsto (z f r : Y → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (0 < finishProb z f → ∀ m, (∀ y, 0 < f y → r y ≤ m) → finishedMean z f r ≤ m) ∧
    ∀ y₀, 0 < f y₀ →
      Tendsto (fun t : ℝ ↦ finishedMean (z + t • Pi.single y₀ 1) f r) atTop (𝓝 (r y₀)) ∧
      Tendsto (fun t : ℝ ↦ zeroCountedReward (z + t • Pi.single y₀ 1) f r) atTop
        (𝓝 (f y₀ * r y₀)) := by
  refine ⟨fun hZ m hm ↦ ?_, fun y₀ hy₀ ↦ ?_⟩
  · rw [finishedMean, div_le_iff₀ hZ, zeroCountedReward_eq, finishProb_eq, mul_sum]
    refine sum_le_sum fun y _ ↦ ?_
    have hp := (softmax_pos z y).le
    rcases (hf y).eq_or_lt with h | h
    · rw [← h]; simp
    · have h1 := mul_nonneg (mul_nonneg hp h.le) (sub_nonneg.2 (hm y h))
      nlinarith
  · have hlim : ∀ g : Y → ℝ, Tendsto (fun t : ℝ ↦ ∑ y, softmax (z + t • Pi.single y₀ 1) y * g y)
        atTop (𝓝 (g y₀)) := by
      intro g
      have := tendsto_finsetSum (univ : Finset Y) fun y _ ↦
        (tendsto_softmax_single z y₀ y).mul_const (g y)
      simpa using this
    have hS : Tendsto (fun t : ℝ ↦ zeroCountedReward (z + t • Pi.single y₀ 1) f r) atTop
        (𝓝 (f y₀ * r y₀)) := by
      simpa only [zeroCountedReward_eq] using hlim (fun y ↦ f y * r y)
    have hZ : Tendsto (fun t : ℝ ↦ finishProb (z + t • Pi.single y₀ 1) f) atTop (𝓝 (f y₀)) := by
      simpa only [finishProb_eq] using hlim f
    refine ⟨?_, hS⟩
    have := hS.div hZ hy₀.ne'
    rwa [mul_div_cancel_left₀ _ hy₀.ne'] at this

end Cslib.MachineLearning.VerifiableRewards
