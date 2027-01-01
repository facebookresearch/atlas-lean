/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import CSLibExt.MachineLearning.VerifiableRewards.PunishedAnswers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One step against a wrong answer can lower a rare right answer

A softmax policy $\pi$ on finitely many answers, with logits $\theta$ and all weights positive,
takes one exact gradient step of size $\eta > 0$ against $\log \pi(y)$ of one answer $y$, for
instance a wrong answer: the logits move by $-\eta(e_y - \pi)$, where $e_y$ is $1$ at $y$ and $0$
elsewhere. The new policy $\pi'$ gives $y$ less probability when there are at least two answers;
when $y$ is the only answer nothing changes. Another answer $z$ gains if and only if

$$\sum_w \pi(w) e^{\eta \pi(w) - \eta [w = y]} < e^{\eta \pi(z)},$$

where $[w = y]$ is $1$ for $w = y$ and $0$ otherwise; every most probable answer other than $y$
gains, but a rare answer can lose (tests).

* `negStep`: the logits after one exact gradient step of size $\eta$ against $\log \pi(y)$; they are
  those of a punished answer in `PunishedAnswers`.
* `softmax_negStep`: the new probability of an answer $z$ is $\pi(z) e^{\eta \pi(z) - \eta [z = y]}$
  divided by $\sum_w \pi(w) e^{\eta \pi(w) - \eta [w = y]}$.
* `softmax_negStep_lt`: for $\eta > 0$ and at least two answers, the probability of $y$ decreases.
* `lt_softmax_negStep_iff`: an answer $z \ne y$ gains if and only if
  $\sum_w \pi(w) e^{\eta \pi(w) - \eta [w = y]} < e^{\eta \pi(z)}$.
* `lt_softmax_negStep_of_le`: for $\eta > 0$, every most probable answer other than $y$ gains.

**Reading.** For the probabilities $1/10$, $17/20$ and $1/20$ and $\eta = 1$, one step against the
first answer raises the second above $9/10$ and lowers the third from $1/20$ to less than $3/100$
(tests): if the third answer is the right one, one step against a wrong answer lowers the
probability of success by more than a third.

## References

* Y. Ren and D. J. Sutherland, *Learning Dynamics of LLM Finetuning*, International Conference on
  Learning Representations (ICLR), 2025.
* X. Zhu et al., *The Surprising Effectiveness of Negative Reinforcement in LLM Reasoning*,
  preprint, 2025.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.NegativeSampleStep

open Real Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The logits after one exact gradient step of size $\eta$ against $\log \pi(y)$.** For logits
$\theta$ on a finite set of answers, the softmax policy $\pi$ of $\theta$, an answer $y$ and a real
$\eta$, the new logits are $\theta + \eta(\pi - e_y)$, where $e_y$ is $1$ at $y$ and $0$ elsewhere.
Since $\pi - e_y$ is the gradient of $-\log \pi(y)$ in the logits, this is one exact ascent step of
size $\eta$ on $-\log \pi(y)$. It lowers $\log \pi(y)$ when $\eta > 0$ and there are at least two
answers; with one answer the step is $0$.

Source: introduced here, as notation. -/
noncomputable def negStep (η : ℝ) (θ : V → ℝ) (y : V) : V → ℝ :=
  θ + η • (softmax θ - Pi.single y 1)

-- the step is the punishment of the answer `y`
private theorem negStep_eq_punish (η : ℝ) (θ : V → ℝ) (y : V) :
    negStep η θ y = PunishedAnswers.punish θ y η := by
  funext w
  simp only [negStep, PunishedAnswers.punish, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    Pi.single_apply, smul_eq_mul]
  ring

-- the exponents of `PunishedAnswers.punish_step` in the form used here
private theorem mul_sub_ite (η x : ℝ) (p : Prop) [Decidable p] :
    η * (x - if p then 1 else 0) = η * x - if p then η else 0 := by
  split_ifs <;> ring

/-- **After one step, the probability of an answer $z$ is $\pi(z) e^{\eta \pi(z) - \eta [z = y]}$
divided by $\sum_w \pi(w) e^{\eta \pi(w) - \eta [w = y]}$.** For logits $\theta$ on a finite set of
answers with softmax policy $\pi$, an answer $y$, a real $\eta$ and an answer $z$, the softmax
policy of the logits after the step gives $z$ the probability

$$\frac{\pi(z) e^{\eta \pi(z) - \eta [z = y]}}{\sum_w \pi(w) e^{\eta \pi(w) - \eta [w = y]}},$$

where $[w = y]$ is $1$ for $w = y$ and $0$ otherwise.

Source: derived here, from the step of a punished answer. -/
theorem softmax_negStep (η : ℝ) (θ : V → ℝ) (y z : V) :
    softmax (negStep η θ y) z = softmax θ z * exp (η * softmax θ z - if z = y then η else 0) /
      ∑ w, softmax θ w * exp (η * softmax θ w - if w = y then η else 0) := by
  have h := (PunishedAnswers.punish_step θ y η).1 z
  simp only [mul_sub_ite] at h
  rw [negStep_eq_punish, h]

/-- **For $\eta > 0$ and at least two answers, one step lowers the probability of $y$.** For logits
$\theta$ on a finite set of at least two answers with softmax policy $\pi$, an answer $y$ and
$\eta > 0$, the probability of $y$ after the step is less than $\pi(y)$.

Source: derived here, from the step of a punished answer. -/
theorem softmax_negStep_lt [Nontrivial V] {η : ℝ} (hη : 0 < η) (θ : V → ℝ) (y : V) :
    softmax (negStep η θ y) y < softmax θ y := by
  rw [negStep_eq_punish]
  exact (PunishedAnswers.punish_step θ y η).2.2.1 hη (exists_ne y)

/-- **An answer $z \ne y$ gains if and only if
$\sum_w \pi(w) e^{\eta \pi(w) - \eta [w = y]} < e^{\eta \pi(z)}$.** For logits $\theta$ on a finite
set of answers with softmax policy $\pi$, a real $\eta$ and answers $z \ne y$, the probability of
$z$ after the step is larger than $\pi(z)$ if and only if
$\sum_w \pi(w) e^{\eta \pi(w) - \eta [w = y]} < e^{\eta \pi(z)}$, where $[w = y]$ is $1$ for $w = y$
and $0$ otherwise.

Source: derived here. -/
theorem lt_softmax_negStep_iff {η : ℝ} (θ : V → ℝ) {y z : V} (hz : z ≠ y) :
    softmax θ z < softmax (negStep η θ y) z ↔
      ∑ w, softmax θ w * exp (η * softmax θ w - if w = y then η else 0) <
        exp (η * softmax θ z) := by
  have : Nonempty V := ⟨y⟩
  have hπ := softmax_pos θ
  set Z := ∑ w, softmax θ w * exp (η * softmax θ w - if w = y then η else 0) with hZdef
  have hZ : 0 < Z :=
    Finset.sum_pos (fun w _ => mul_pos (hπ w) (exp_pos _)) ⟨y, Finset.mem_univ y⟩
  rw [softmax_negStep, ← hZdef]
  simp only [hz, ↓reduceIte, sub_zero]
  rw [mul_div_assoc]
  constructor
  · intro h
    have h' : 1 < exp (η * softmax θ z) / Z := by
      by_contra hle
      have := mul_le_mul_of_nonneg_left (not_lt.1 hle) (hπ z).le
      linarith
    exact (one_lt_div hZ).1 h'
  · intro h
    have := mul_lt_mul_of_pos_left ((one_lt_div hZ).2 h) (hπ z)
    linarith

/-- **For $\eta > 0$, every answer other than $y$ that is most probable among the answers other
than $y$ gains.** For logits $\theta$ on a finite set of answers with softmax policy $\pi$,
$\eta > 0$ and two answers $z \ne y$ with $\pi(w) \le \pi(z)$ for every $w \ne y$, the probability
of $z$ after the step is larger than $\pi(z)$.

Source: in substance, the squeezing effect of a negative gradient described by Y. Ren and D. J.
Sutherland, *Learning Dynamics of LLM Finetuning*, International Conference on Learning
Representations (ICLR), 2025. Derived here: this statement, from the step of a punished answer. -/
theorem lt_softmax_negStep_of_le {η : ℝ} (hη : 0 < η) (θ : V → ℝ) {y z : V} (hz : z ≠ y)
    (hmax : ∀ w, w ≠ y → softmax θ w ≤ softmax θ z) :
    softmax θ z < softmax (negStep η θ y) z := by
  rw [negStep_eq_punish]
  exact (PunishedAnswers.punish_step θ y η).2.2.2.2 hη z hz hmax

end Cslib.MachineLearning.VerifiableRewards.NegativeSampleStep
