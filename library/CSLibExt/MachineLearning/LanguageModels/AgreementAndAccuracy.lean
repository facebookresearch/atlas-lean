/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.CollisionSeedObstruction
public import MathlibExt.InformationTheory.LeftoverHash
public import MathlibExt.Probability.FiniteProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Agreement and accuracy

Without the right answers one cannot measure how often a language model is right. But one can sample
two answers to the same question and see whether they agree, answers being compared after equivalent
ones are grouped. When does the rate of agreement tell the accuracy? The setting is a finite set of
questions $x$ with weights $m(x)$, a finite set of answers $y$, the probability $\pi(x, y)$ that the
model gives the answer $y$ to $x$, and the probability $\rho(x, y)$ that $y$ is right for $x$ (one,
several or no right answers). The accuracy of one sampled answer is
$A = \sum_x m(x) \sum_y \pi(x, y) \rho(x, y)$ and the agreement of two independent samples is
$C = \sum_x m(x) \sum_y \pi(x, y)^2$. The model is calibrated when, at every level $p > 0$, among
the pairs $(x, y)$ with $\pi(x, y) = p$, weighted by $m(x)$, a share $p$ is right:
$\sum_{\pi(x, y) = p} m(x) \rho(x, y) = p \sum_{\pi(x, y) = p} m(x)$. Nothing is asked at the level
$0$.

* For a calibrated model with $\pi \ge 0$, $A = C$, for any real weights and any real $\rho$. The
  levels may be shared by several questions, each of which alone is not calibrated.
* In general $A - C = \sum_p p \sum_{\pi(x, y) = p} m(x)(\rho(x, y) - p)$, so for $\pi \ge 0$,
  $|A - C|$ is at most the calibration error with each level $p$ counted $p$ times.
* For one question, two independent samples from a law $q$ agree with the probability
  $c = \sum_y q(y)^2$, and the largest probability of an answer lies between $c$ and $\sqrt{c}$: two
  samples that often agree show a likely answer.
* For weights of sum $1$, a model that always gives the same answer to a question has $C = 1$, and
  every accuracy in $[0, 1]$ is possible; it is calibrated exactly when its weighted accuracy is
  $1$, that is, for shares $m$ and probabilities $\rho$, when it is right with probability one on
  every question of positive weight.

What one gains: no right answer is needed, only pairs of samples. What one does not get: the
accuracy of the most likely answer, since $A$ is the accuracy of a sampled answer; and a check of
the calibration itself, since agreement alone cannot tell a calibrated model from an overconfident
one, as the model that always gives the same answer shows.

## Main results

* `accuracy_eq_agreement`: accuracy equals agreement for a calibrated model.
* `accuracy_sub_agreement`: the difference, level by level, and its bound.
* `agreement_one_question`: one question.
* `constant_answer`: a model that always gives the same answer.

## Implementation notes

Laws and probabilities are real functions; `accuracy` and `agreement` are the two rates, `agreement`
uses the collision sum `collision` of `MathlibExt.InformationTheory.CollisionSeedObstruction`, and
the probability that two samples agree is an `expectation` under the product weight of
`MathlibExt.Probability.FiniteProbability`. `levels` is the set of values of the model, `levelSet`
the pairs at one level, and `IsCalibrated` the calibration.

## References

* Y. Jiang, V. Nagarajan, C. Baek and J. Z. Kolter, *Assessing Generalization of SGD via
  Disagreement*, International Conference on Learning Representations (ICLR) 2022 (not read;
  unverified)
* S. P. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science 7, 2012
  (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.LanguageModels.AgreementAndAccuracy

open Finset MathlibExt.Probability.FiniteProbability
open MathlibExt.InformationTheory.CollisionSeedObstruction

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-! ### Accuracy, agreement and calibration -/

/-- **Accuracy of one sampled answer.** Let $X$ be a finite set of questions with real weights
$m(x)$, $Y$ a finite set of answers, and $\pi(x, y)$, $\rho(x, y)$ real numbers: the probability
that the model gives the answer $y$ to $x$ and the probability that $y$ is right for $x$. The
accuracy is $A = \sum_x m(x) \sum_y \pi(x, y) \rho(x, y)$.

Source: introduced here. -/
noncomputable def accuracy (m : X → ℝ) (π ρ : X → Y → ℝ) : ℝ :=
  ∑ x, m x * ∑ y, π x y * ρ x y

/-- **Agreement of two sampled answers.** Let $X$ be a finite set of questions with real weights
$m(x)$, $Y$ a finite set of answers and $\pi(x, y)$ real numbers, the probability that the model
gives the answer $y$ to $x$. The agreement is $C = \sum_x m(x) \sum_y \pi(x, y)^2$.

Source: introduced here. -/
noncomputable def agreement (m : X → ℝ) (π : X → Y → ℝ) : ℝ :=
  ∑ x, m x * collision (π x)

/-- **Levels of a model.** For finite sets $X$ and $Y$ and real numbers $\pi(x, y)$, the levels are
the finitely many values $\pi(x, y)$, $(x, y) \in X \times Y$.

Source: introduced here as notation. -/
noncomputable def levels (π : X → Y → ℝ) : Finset ℝ :=
  univ.image fun z : X × Y => π z.1 z.2

/-- **Pairs at one level.** For finite sets $X$ and $Y$, real numbers $\pi(x, y)$ and a real $p$, it
is the set of the pairs $(x, y)$ with $\pi(x, y) = p$.

Source: introduced here as notation. -/
noncomputable def levelSet (π : X → Y → ℝ) (p : ℝ) : Finset (X × Y) :=
  univ.filter fun z => π z.1 z.2 = p

/-- **Calibration of a model, weighted by the questions.** Let $X$ be a finite set of questions with
real weights $m(x)$, $Y$ a finite set of answers and $\pi(x, y)$, $\rho(x, y)$ real numbers. The
model is calibrated when, at every level $p > 0$, $\sum_{\pi(x, y) = p} m(x) \rho(x, y) = p
\sum_{\pi(x, y) = p} m(x)$, the sums being over the pairs $(x, y)$ with $\pi(x, y) = p$; nothing is
asked at the level $0$.

Source: introduced here. -/
def IsCalibrated (m : X → ℝ) (π ρ : X → Y → ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → ∑ z ∈ levelSet π p, m z.1 * ρ z.1 z.2 = p * ∑ z ∈ levelSet π p, m z.1

/-! ### Accuracy and agreement -/

/-- **The accuracy of a sampled answer minus the agreement of two samples is the sum over the levels
$p$ of the model of $p$ times the weighted excess of right answers at that level; for nonnegative
probabilities, its absolute value is at most the calibration error with each level $p$ counted $p$
times.** Let $X$ be a finite set of questions with weights $m(x)$ (any real numbers; the shares of
the questions when they are nonnegative and sum to $1$), $Y$ a finite set of answers, $\pi(x, y)$
real numbers (the probability that the model gives the answer $y$ to the question $x$ when each
$\pi(x, \cdot)$ is a probability law) and $\rho(x, y)$ real numbers (the probability that $y$ is a
right answer to $x$ when they lie in $[0, 1]$; a question may have one, several or no right
answers). The accuracy is $A = \sum_x m(x) \sum_y \pi(x, y) \rho(x, y)$ and the agreement is $C =
\sum_x m(x) \sum_y \pi(x, y)^2$. The levels are the values $p$ taken by $\pi$. Then:

1. $A - C = \sum_p p \sum_{\pi(x, y) = p} m(x) (\rho(x, y) - p)$, the outer sum over the levels, for
   any real numbers $m$, $\pi$ and $\rho$;
2. if $\pi \ge 0$, then $|A - C| \le \sum_p p \, |\sum_{\pi(x, y) = p} m(x) (\rho(x, y) - p)|$.

Source: a bound of the difference between the expected test error and the expected disagreement of
an ensemble of classifiers by a calibration error is from Y. Jiang, V. Nagarajan, C. Baek and J. Z.
Kolter, *Assessing Generalization of SGD via Disagreement*, International Conference on Learning
Representations (ICLR) 2022 (not read; unverified). Derived here, with their proofs: the identity of
item 1, level by level, and the bound of item 2 in this form. -/
theorem accuracy_sub_agreement (m : X → ℝ) (π ρ : X → Y → ℝ) :
    accuracy m π ρ - agreement m π =
      ∑ p ∈ levels π, p * ∑ z ∈ levelSet π p, m z.1 * (ρ z.1 z.2 - p) ∧
    ((∀ x y, 0 ≤ π x y) → |accuracy m π ρ - agreement m π| ≤
      ∑ p ∈ levels π, p * |∑ z ∈ levelSet π p, m z.1 * (ρ z.1 z.2 - p)|) := by
  have hid : accuracy m π ρ - agreement m π =
      ∑ p ∈ levels π, p * ∑ z ∈ levelSet π p, m z.1 * (ρ z.1 z.2 - p) := by
    have h1 : accuracy m π ρ - agreement m π =
        ∑ z : X × Y, m z.1 * π z.1 z.2 * (ρ z.1 z.2 - π z.1 z.2) := by
      rw [accuracy, agreement, ← sum_sub_distrib, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [collision, ← mul_sub, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      ring
    rw [h1, ← sum_fiberwise_of_maps_to (s := univ) (t := levels π)
      (g := fun z : X × Y => π z.1 z.2) (fun z _ => mem_image_of_mem _ (mem_univ z))]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have hzp : π z.1 z.2 = p := (mem_filter.mp hz).2
    rw [hzp]
    ring
  refine ⟨hid, fun hπ => ?_⟩
  rw [hid]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun p hp => ?_))
  obtain ⟨z, _, hz⟩ := mem_image.mp hp
  rw [abs_mul, abs_of_nonneg (hz ▸ hπ z.1 z.2)]

/-- **For a calibrated model with nonnegative probabilities, the probability that a sampled answer
is right equals the probability that two independent samples agree.** Let $X$ be a finite set of
questions with weights $m(x)$ (any real numbers; the shares of the questions when they are
nonnegative and sum to $1$), $Y$ a finite set of answers, $\pi(x, y)$ real numbers (the probability
that the model gives the answer $y$ to the question $x$ when each $\pi(x, \cdot)$ is a probability
law) and $\rho(x, y)$ real numbers (the probability that $y$ is a right answer to $x$ when they lie
in $[0, 1]$; a question may have one, several or no right answers). The accuracy is $A = \sum_x m(x)
\sum_y \pi(x, y) \rho(x, y)$ and the agreement is $C = \sum_x m(x) \sum_y \pi(x, y)^2$. The levels
are the values $p$ taken by $\pi$. The model is calibrated when, at every level $p > 0$,
$\sum_{\pi(x, y) = p} m(x) \rho(x, y) = p \sum_{\pi(x, y) = p} m(x)$, the sums being over the pairs
$(x, y)$ with $\pi(x, y) = p$: among the answers given with the probability $p$, weighted by their
questions, a share $p$ is right. Nothing is asked at the level $0$, the answers that are never
given. If $\pi \ge 0$ and the model is calibrated, then $A = C$. When the weights are shares, the
laws $\pi(x, \cdot)$ probability laws and the numbers $\rho$ probabilities, $A$ is the probability
that a sampled answer to a question drawn with the weights is right, and $C$ the probability that
two answers sampled independently for the same question agree.

Source: for a calibrated ensemble of classifiers, the equality of the expected test error and the
expected rate of disagreement of two of its members is from Y. Jiang, V. Nagarajan, C. Baek and J.
Z. Kolter, *Assessing Generalization of SGD via Disagreement*, International Conference on Learning
Representations (ICLR) 2022 (not read; unverified). Derived here, with its proof: the statement for
real weights and for any real numbers $\rho(x, y)$, so that a question may have one, several or no
right answers. -/
theorem accuracy_eq_agreement (m : X → ℝ) {π ρ : X → Y → ℝ} (hπ : ∀ x y, 0 ≤ π x y)
    (hcal : IsCalibrated m π ρ) : accuracy m π ρ = agreement m π := by
  have h := (accuracy_sub_agreement m π ρ).1
  have h0 : ∑ p ∈ levels π, p * ∑ z ∈ levelSet π p, m z.1 * (ρ z.1 z.2 - p) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨z, _, hz⟩ := mem_image.mp hp
    rcases (hz ▸ hπ z.1 z.2 : 0 ≤ p).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · have hc := hcal p hpos
      have hs : ∑ z ∈ levelSet π p, m z.1 * (ρ z.1 z.2 - p) =
          ∑ z ∈ levelSet π p, m z.1 * ρ z.1 z.2 - p * ∑ z ∈ levelSet π p, m z.1 := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun z _ => by ring
      rw [hs, hc, sub_self, mul_zero]
  linarith

/-! ### One question -/

/-- **For one question, two independent samples from a law $q$ agree with probability
$\sum_y q(y)^2$, and the largest probability of an answer lies between this number and its square
root.** Let $Y$ be a finite nonempty set of answers and $q(y)$ real numbers. Then:

1. the sum of $q(y) q(y')$ over the pairs $(y, y')$ with $y = y'$ is $\sum_y q(y)^2$: when $q$ is a
   probability law, two answers drawn independently from $q$ are equal with the probability
   $\sum_y q(y)^2$;
2. if $q \ge 0$ and $\sum_y q(y) = 1$, then $\sum_y q(y)^2 \le \max_y q(y)$;
3. $\max_y q(y) \le \sqrt{\sum_y q(y)^2}$, for any real numbers $q(y)$.

Source: for a probability law, the identity of item 1, that two independent samples agree with
probability $\sum_y q(y)^2$, is in S. P. Vadhan, *Pseudorandomness*, Foundations and Trends in
Theoretical Computer Science 7, 2012, Lemma 4.8 (not read; unverified). Derived here: item 1 for any
real numbers $q(y)$, and items 2 and 3, with their proofs. -/
theorem agreement_one_question [Nonempty Y] [DecidableEq Y] (q : Y → ℝ) :
    expectation (fun z : Y × Y => q z.1 * q z.2) (fun z => if z.1 = z.2 then 1 else 0) =
      collision q ∧
    ((∀ y, 0 ≤ q y) → ∑ y, q y = 1 → collision q ≤ univ.sup' univ_nonempty q) ∧
    univ.sup' univ_nonempty q ≤ √(collision q) := by
  refine ⟨?_, fun h0 h1 => ?_, ?_⟩
  · -- two independent samples agree with probability `∑ y, q(y)²`
    have hind : (fun z : Y × Y => if z.1 = z.2 then (1 : ℝ) else 0) =
        fun z => ∑ y, (if z.1 = y then (1 : ℝ) else 0) * (if z.2 = y then 1 else 0) := by
      funext z
      rw [sum_eq_single z.1 (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      by_cases h : z.1 = z.2 <;> simp [h, eq_comm]
    have hone : ∀ y, expectation q (fun a => if a = y then (1 : ℝ) else 0) = q y := by
      intro y
      simp [expectation]
    rw [hind, expectation_sum, collision]
    refine sum_congr rfl fun y _ => ?_
    exact (expectation_prod_mul q q (fun a => if a = y then (1 : ℝ) else 0)
      (fun a => if a = y then 1 else 0)).trans (by rw [hone, sq])
  · exact InformationTheory.collision_le_of_le q h0 h1 _ fun y => le_sup' q (mem_univ y)
  · obtain ⟨y, _, hy⟩ := exists_mem_eq_sup' (univ_nonempty (α := Y)) q
    rw [hy]
    have hsq : q y ^ 2 ≤ collision q :=
      single_le_sum (f := fun y => q y ^ 2) (fun y _ => sq_nonneg (q y)) (mem_univ y)
    calc q y ≤ |q y| := le_abs_self _
      _ = √(q y ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √(collision q) := Real.sqrt_le_sqrt hsq

/-! ### A model that always gives the same answer -/

/-- **A model that always gives the same answer to a question agrees with itself with probability
one, whatever its accuracy, and is calibrated exactly when its weighted accuracy is one: for shares
of questions and probabilities of being right, when it is right with probability one on every
question of positive weight.** Let $X$ be a finite set of questions with real weights $m(x)$ of
total weight $\sum_x m(x) = 1$, $Y$ a finite set of answers, $f(x)$ the answer that the model gives
to the question $x$, so that $\pi(x, y)$ is $1$ for $y = f(x)$ and $0$ otherwise, and $\rho(x, y)$
real numbers. With the accuracy $A = \sum_x m(x) \sum_y \pi(x, y) \rho(x, y)$, the agreement
$C = \sum_x m(x) \sum_y \pi(x, y)^2$ and the calibration at every level $p > 0$,
$\sum_{\pi(x, y) = p} m(x) \rho(x, y) = p \sum_{\pi(x, y) = p} m(x)$:

1. $C = 1$;
2. $A = \sum_x m(x) \rho(x, f(x))$;
3. the model is calibrated exactly when $\sum_x m(x) \rho(x, f(x)) = 1$; for shares $m$ and
   probabilities $\rho$, this means that its answer is right with probability one on every question
   of positive weight;
4. for every real $a$, when every answer is right with the probability $a$, $A = a$: every accuracy
   $a \in [0, 1]$ occurs with $C = 1$.

Source: derived here. -/
theorem constant_answer [DecidableEq Y] {m : X → ℝ} (hm1 : ∑ x, m x = 1) (f : X → Y)
    (ρ : X → Y → ℝ) :
    agreement m (fun x y => if y = f x then 1 else 0) = 1 ∧
    accuracy m (fun x y => if y = f x then 1 else 0) ρ = ∑ x, m x * ρ x (f x) ∧
    (IsCalibrated m (fun x y => if y = f x then 1 else 0) ρ ↔ ∑ x, m x * ρ x (f x) = 1) ∧
    ∀ a : ℝ, accuracy m (fun x y => if y = f x then 1 else 0) (fun _ _ => a) = a := by
  have hacc : ∀ ρ : X → Y → ℝ,
      accuracy m (fun x y => if y = f x then 1 else 0) ρ = ∑ x, m x * ρ x (f x) := by
    intro ρ
    simp [accuracy]
  -- the sum over the answers given with probability one
  have hgraph : ∀ g : X × Y → ℝ,
      ∑ z ∈ levelSet (fun x y => if y = f x then (1 : ℝ) else 0) 1, g z = ∑ x, g (x, f x) := by
    intro g
    rw [levelSet, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp
  have hempty : ∀ p : ℝ, p ≠ 0 → p ≠ 1 →
      levelSet (fun x y => if y = f x then (1 : ℝ) else 0) p = ∅ := by
    intro p h0 h1
    rw [levelSet, filter_eq_empty_iff]
    intro z _
    by_cases h : z.2 = f z.1 <;> simp [h, Ne.symm h0, Ne.symm h1]
  refine ⟨?_, hacc ρ, ⟨fun hcal => ?_, fun h p hp => ?_⟩, fun a => ?_⟩
  · simp [agreement, collision, hm1]
  · have h := hcal 1 one_pos
    rw [hgraph, hgraph, one_mul, hm1] at h
    exact h
  · by_cases hp1 : p = 1
    · subst hp1
      rw [hgraph, hgraph, one_mul, hm1, h]
    · rw [hempty p hp.ne' hp1, sum_empty, sum_empty, mul_zero]
  · rw [hacc, ← sum_mul, hm1, one_mul]

end Cslib.MachineLearning.LanguageModels.AgreementAndAccuracy
