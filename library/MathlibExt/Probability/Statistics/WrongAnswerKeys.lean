/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Wrong answer keys

Some of the answer keys of a benchmark are wrong. A model agrees with the key on some questions. How
many questions has it answered correctly, and can wrong keys change the ranking of two models?

A benchmark has a finite set of $n$ questions, of which $W$ have a wrong key. On each question the
model's answer is right or wrong, and it matches the key or not: with a right key, the answer
matches exactly when it is right; with a wrong key, a right answer does not match, and a wrong
answer may match or not. Let $G$ be the number of matches, the score times $n$, and $R$ the number
of right answers.

* `IsGrading`: these rules.
* `right_count_bounds`: $\max(G - W, 0) \le R \le \min(G + W, 2n - W - G)$.
* `exists_grading_of_bounds`: every number of right answers in this range occurs.
* `score_difference_bounds`: for two models on the same questions, the difference of the numbers of
  matches is within $2W$ of the difference of the numbers of right answers.
* `score_difference_attained`: the distance $2W$ is attained, by a model with $W$ more right answers
  and $W$ fewer matches.
* `matched_wrong_keys`: a model matches at least $G - (n - W)$ wrong keys, each with a wrong answer.
* `mean_score_of_independent_key_errors`: when the keys are wrong independently of the answers, the
  mean score is affine in the accuracy, with slope $1 - \eta - \eta c$.

**Reading.** For $n \ge 1$, with a share $\eta = W/n$ of wrong keys, a score $m = G/n$ (the number
of matches divided by $n$) says only that the accuracy $R/n$ lies between $\max(m - \eta, 0)$ and
$\min(m + \eta, 2 - \eta - m)$, and every value in this range, in steps of $1/n$, can occur. Two
scores that differ by less than $2\eta$ can be in the wrong order; when they differ by $2\eta$ or
more, the model with the higher score has at least as many right answers, and by more than $2\eta$,
more. A score above $1 - \eta$ means that the model reproduces errors of the key. Errors of the key
that do not depend on the models multiply the differences of the mean scores by $1 - \eta - \eta c$,
where $c$ is the probability that a wrong answer matches a wrong key: for $0 \le \eta, c \le 1$,
when $c$ is the same for both models and $\eta(1 + c) < 1$, the order is kept and no difference
grows; with different values of $c$ the order can change even for a small $\eta$. Nothing is claimed
on estimating $\eta$, on questions with several valid answers, or on partial credit.
-/

@[expose] public section

open Finset

namespace MathlibExt.Probability.Statistics.WrongAnswerKeys

variable {Q : Type*} [Fintype Q]

/-- **A grading.** For a set $Q$ of questions, three statements on each question $q$: its key is
wrong, the model's answer is right, the answer matches the key. They form a grading if, on every
question,

1. when the key is right, the answer matches it exactly when the answer is right;
2. when the key is wrong, a right answer does not match it.

When the key is wrong, a wrong answer may match it or not.

Source: introduced here. -/
def IsGrading (wrong right agree : Q → Bool) : Prop :=
  ∀ q, (wrong q = false → agree q = right q) ∧ (wrong q = true → right q = true → agree q = false)

-- A count of questions as a sum of indicators.
private theorem card_filter_eq (f : Q → Bool) :
    (univ.filter fun q ↦ f q).card = ∑ q, if f q then 1 else 0 :=
  card_filter _ _

-- The same count, as an integer.
private theorem cast_card_filter_eq (f : Q → Bool) :
    ((univ.filter fun q ↦ f q).card : ℤ) = ∑ q, if f q then (1 : ℤ) else 0 := by
  rw [card_filter_eq]
  push_cast
  rfl

/-- **On $n$ questions with $W$ wrong keys, a model whose answers match the key on $G$ questions has
between $\max(G - W, 0)$ and $\min(G + W, 2n - W - G)$ right answers.** Let $Q$ be a finite set of
$n$ questions, and for each question $q$ let it be known whether its key is wrong, whether the
model's answer is right and whether the answer matches the key, subject to the rules of a grading.
Let $W$ be the number of wrong keys, $G$ the number of matches and $R$ the number of right answers.
Then

1. $G \le R + W$;
2. $R \le G + W$;
3. $R + G + W \le 2n$.

Source: derived here. -/
theorem right_count_bounds {wrong right agree : Q → Bool} (h : IsGrading wrong right agree) :
    let W := (univ.filter fun q ↦ wrong q).card
    let G := (univ.filter fun q ↦ agree q).card
    let R := (univ.filter fun q ↦ right q).card
    G ≤ R + W ∧ R ≤ G + W ∧ R + G + W ≤ 2 * Fintype.card Q := by
  intro W G R
  simp only [W, G, R, card_filter_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    have := h q
    cases hw : wrong q <;> cases hr : right q <;> cases ha : agree q <;> simp_all
  · rw [← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    have := h q
    cases hw : wrong q <;> cases hr : right q <;> cases ha : agree q <;> simp_all
  · rw [← sum_add_distrib, ← sum_add_distrib, ← card_univ, card_eq_sum_ones, mul_sum]
    refine sum_le_sum fun q _ ↦ ?_
    have := h q
    cases hw : wrong q <;> cases hr : right q <;> cases ha : agree q <;> simp_all

/-- **Every number of right answers allowed by the bounds occurs: for $n$ questions and all
$W \le n$, $G$ and $R$ with $G \le R + W$, $R \le G + W$ and $R + G + W \le 2n$, some grading has
$W$ wrong keys, $G$ matches and $R$ right answers.** Let $Q$ be a finite set of $n$ questions and
$W$, $G$, $R$ natural numbers with $W \le n$, $G \le R + W$, $R \le G + W$ and $R + G + W \le 2n$.
Then there is a grading on $Q$ with exactly $W$ wrong keys, $G$ matches and $R$ right answers.

So these bounds are all that the numbers of matches and of wrong keys say about the number of right
answers.

Source: derived here. -/
theorem exists_grading_of_bounds {W G R : ℕ} (hW : W ≤ Fintype.card Q) (h1 : G ≤ R + W)
    (h2 : R ≤ G + W) (h3 : R + G + W ≤ 2 * Fintype.card Q) :
    ∃ wrong right agree : Q → Bool, IsGrading wrong right agree ∧
      (univ.filter fun q ↦ wrong q).card = W ∧ (univ.filter fun q ↦ agree q).card = G ∧
      (univ.filter fun q ↦ right q).card = R := by
  set n := Fintype.card Q with hn
  -- Five kinds of questions: right key and right answer (`x`), right key and wrong answer
  -- (`y`), wrong key and right answer (`z`), wrong key and a wrong answer that matches it
  -- (`u`), wrong key and a wrong answer that does not match it (`v`).
  set u := max (G + W - n) (G - R) with hu
  set x := G - u
  set z := u + R - G
  set v := W - u - z
  set y := n - W - x
  have hu1 : G + W - n ≤ u := le_max_left _ _
  have hu2 : G - R ≤ u := le_max_right _ _
  have hu3 : u ≤ G := max_le (by omega) (by omega)
  have hu4 : 2 * u + R ≤ G + W := by
    rcases le_total (G + W - n) (G - R) with h | h
    · rw [hu, max_eq_right h]; omega
    · rw [hu, max_eq_left h]; omega
  let T := Fin x ⊕ Fin y ⊕ Fin z ⊕ Fin u ⊕ Fin v
  have hT : Fintype.card Q = Fintype.card T := by
    simp only [T, Fintype.card_sum, Fintype.card_fin]
    omega
  let e : Q ≃ T := Fintype.equivOfCardEq hT
  let wT : T → Bool := Sum.elim (fun _ ↦ false) (Sum.elim (fun _ ↦ false) fun _ ↦ true)
  let rT : T → Bool := Sum.elim (fun _ ↦ true)
    (Sum.elim (fun _ ↦ false) (Sum.elim (fun _ ↦ true) fun _ ↦ false))
  let aT : T → Bool := Sum.elim (fun _ ↦ true)
    (Sum.elim (fun _ ↦ false) (Sum.elim (fun _ ↦ false) (Sum.elim (fun _ ↦ true) fun _ ↦ false)))
  have hcount : ∀ f : T → Bool,
      (univ.filter fun q ↦ f (e q)).card = ∑ t, if f t then 1 else 0 := fun f ↦ by
    rw [card_filter_eq]
    exact Fintype.sum_equiv e _ _ fun q ↦ rfl
  refine ⟨fun q ↦ wT (e q), fun q ↦ rT (e q), fun q ↦ aT (e q), fun q ↦ ?_, ?_, ?_, ?_⟩
  · rcases h : e q with t | t | t | t | t <;> simp [h, wT, rT, aT]
  all_goals
    rw [hcount]
    simp only [T, Fintype.sum_sum_type, wT, rT, aT, Sum.elim_inl, Sum.elim_inr, ite_true,
      Bool.false_eq_true, ite_false, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      add_zero, zero_add, Fintype.card_sum, mul_zero]
    omega

/-- **For two models graded on the same questions with the same $W$ wrong keys, the difference of
their numbers of matches is within $2W$ of the difference of their numbers of right answers; so a
difference of matches larger than $2W$ has the sign of the difference of right answers.** Let $Q$ be
a finite set of questions, with the same keys for two models, each graded by the rules of a grading.
Let $W$ be the number of wrong keys, $G_1$ and $G_2$ the numbers of matches and $R_1$ and $R_2$ the
numbers of right answers of the two models. Then

1. $|(G_1 - G_2) - (R_1 - R_2)| \le 2W$;
2. if $G_1 - G_2 > 2W$, then $R_1 > R_2$.

The threshold $2W$ cannot be lowered in general: for $n = 2$ and $W = 1$ the numbers of matches of
two models can differ by $2$ while their numbers of right answers are equal (a test).

Source: derived here. -/
theorem score_difference_bounds {wrong right₁ agree₁ right₂ agree₂ : Q → Bool}
    (h₁ : IsGrading wrong right₁ agree₁) (h₂ : IsGrading wrong right₂ agree₂) :
    let W : ℤ := (univ.filter fun q ↦ wrong q).card
    let G₁ : ℤ := (univ.filter fun q ↦ agree₁ q).card
    let G₂ : ℤ := (univ.filter fun q ↦ agree₂ q).card
    let R₁ : ℤ := (univ.filter fun q ↦ right₁ q).card
    let R₂ : ℤ := (univ.filter fun q ↦ right₂ q).card
    |(G₁ - G₂) - (R₁ - R₂)| ≤ 2 * W ∧ (2 * W < G₁ - G₂ → R₂ < R₁) := by
  intro W G₁ G₂ R₁ R₂
  have hup : (G₁ - G₂) - (R₁ - R₂) ≤ 2 * W := by
    simp only [W, G₁, G₂, R₁, R₂, cast_card_filter_eq, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun q _ ↦ ?_
    have := h₁ q
    have := h₂ q
    cases hw : wrong q <;> cases hr₁ : right₁ q <;> cases ha₁ : agree₁ q <;>
      cases hr₂ : right₂ q <;> cases ha₂ : agree₂ q <;> simp_all
  have hlow : -(2 * W) ≤ (G₁ - G₂) - (R₁ - R₂) := by
    simp only [W, G₁, G₂, R₁, R₂, cast_card_filter_eq, ← sum_sub_distrib, mul_sum,
      ← sum_neg_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    have := h₁ q
    have := h₂ q
    cases hw : wrong q <;> cases hr₁ : right₁ q <;> cases ha₁ : agree₁ q <;>
      cases hr₂ : right₂ q <;> cases ha₂ : agree₂ q <;> simp_all
  exact ⟨abs_le.2 ⟨hlow, hup⟩, fun hG ↦ by linarith⟩

/-- **For every set of $W$ wrong keys, a model that is always right has $W$ fewer matches than a
model that is right where the key is right and matches the key elsewhere, although it has $W$ more
right answers.** Let $Q$ be a finite set of questions, some of whose keys are wrong, $W$ of them.
The first model gives a right answer on every question, so it matches exactly the right keys. The
second model gives a right answer where the key is right and, where the key is wrong, a wrong answer
that matches the key. Then both follow the rules of a grading, and

1. the number of matches of the first model minus that of the second is $-W$;
2. the number of right answers of the first model minus that of the second is $W$.

So the difference of the numbers of matches can be at the distance $2W$ from the difference of the
numbers of right answers, and, for $W \ge 1$, a model with more right answers can have fewer
matches.

Source: derived here. -/
theorem score_difference_attained (wrong : Q → Bool) :
    let W : ℤ := (univ.filter fun q ↦ wrong q).card
    let count : (Q → Bool) → ℤ := fun f ↦ (univ.filter fun q ↦ f q).card
    IsGrading wrong (fun _ ↦ true) (fun q ↦ !wrong q) ∧
      IsGrading wrong (fun q ↦ !wrong q) (fun _ ↦ true) ∧
      count (fun q ↦ !wrong q) - count (fun _ ↦ true) = -W ∧
      count (fun _ ↦ true) - count (fun q ↦ !wrong q) = W := by
  intro W count
  have hsum : count (fun q ↦ !wrong q) + W = count (fun _ ↦ true) := by
    simp only [count, W, cast_card_filter_eq, ← sum_add_distrib]
    refine sum_congr rfl fun q _ ↦ ?_
    rcases Bool.eq_false_or_eq_true (wrong q) with h | h <;> simp [h]
  refine ⟨fun q ↦ ?_, fun q ↦ ?_, by linarith, by linarith⟩
  · cases h : wrong q <;> simp [h]
  · cases h : wrong q <;> simp [h]

/-- **A model that matches the key on $G$ of $n$ questions with $W$ wrong keys matches at least
$G - (n - W)$ wrong keys, each with a wrong answer; so, for $n \ge 1$, a score $G/n$ above $1 - W/n$
means that the model reproduces errors of the key.** Let $Q$ be a finite set of $n$ questions, and
for each question $q$ let it be known whether its key is wrong, whether the model's answer is right
and whether the answer matches the key, subject to the rules of a grading. Let $W$ be the number of
wrong keys, $G$ the number of matches and $R$ the number of right answers. Then

1. $G + W \le M + n$, where $M$ is the number of questions whose key is wrong and matched;
2. on every question whose key is wrong and matched, the answer is wrong.

Source: derived here. -/
theorem matched_wrong_keys {wrong right agree : Q → Bool} (h : IsGrading wrong right agree) :
    (univ.filter fun q ↦ agree q).card + (univ.filter fun q ↦ wrong q).card ≤
      (univ.filter fun q ↦ wrong q && agree q).card + Fintype.card Q ∧
    ∀ q, wrong q = true → agree q = true → right q = false := by
  refine ⟨?_, fun q hw ha ↦ ?_⟩
  · rw [card_filter_eq, card_filter_eq, card_filter_eq, ← sum_add_distrib, ← card_univ,
      card_eq_sum_ones, ← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    cases wrong q <;> cases agree q <;> simp
  · have := (h q).2 hw
    cases hr : right q <;> simp_all

/-- **If each key is wrong with probability $\eta$ independently of whether the answer is right, and
a wrong answer matches a wrong key with probability $c$, the probability of a match for an answer
that is right with probability $a$ is $(1 - \eta)a + \eta c(1 - a)$; differences between two models
are multiplied by $1 - \eta - \eta c$, and their order is kept when $\eta(1 + c) < 1$.** Let $\eta$,
$c$, $a$ and $a'$ be real numbers, and for a real number $b$ let
$$s(b) = \sum_{w, r \in \{0, 1\}} \Pr(w)\, \Pr_b(r)\, \Pr(\text{match} \mid w, r),$$
where $\Pr(1) = \eta$ and $\Pr(0) = 1 - \eta$ for the key being wrong ($w = 1$), $\Pr_b(1) = b$ and
$\Pr_b(0) = 1 - b$ for the answer being right ($r = 1$), and the probability of a match is $1$ for a
right key and a right answer, $0$ for a right key and a wrong answer, $0$ for a wrong key and a
right answer, and $c$ for a wrong key and a wrong answer. Then

1. $s(a) = (1 - \eta)a + \eta c(1 - a)$;
2. $s(a) - s(a') = (1 - \eta - \eta c)(a - a')$;
3. if $\eta(1 + c) < 1$ and $a < a'$, then $s(a) < s(a')$.

The identities hold for all real numbers. For $0 \le \eta, c, a \le 1$, $s(a)$ is the probability
that the answer matches the key, the mean score per question of a model of accuracy $a$. Item 3
compares two models with the same $c$: with different values of $c$ the order can change even for a
small $\eta$, for instance $a = 1/2$ with $c = 1$ and $a' = 11/20$ with $c' = 0$ give the mean
scores $1/2$ and $11/25$ for $\eta = 1/5$.

Source: derived here. -/
theorem mean_score_of_independent_key_errors (η c a a' : ℝ) :
    let score : ℝ → ℝ := fun a ↦ ∑ w : Bool, ∑ r : Bool, (if w then η else 1 - η) *
      (if r then a else 1 - a) * (if w then (if r then 0 else c) else (if r then 1 else 0))
    score a = (1 - η) * a + η * c * (1 - a) ∧
    score a - score a' = (1 - η - η * c) * (a - a') ∧
    (η * (1 + c) < 1 → a < a' → score a < score a') := by
  intro score
  have hs : ∀ b, score b = (1 - η) * b + η * c * (1 - b) := fun b ↦ by
    simp only [score, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    ring
  refine ⟨hs a, by rw [hs, hs]; ring, fun hη ha ↦ ?_⟩
  have := mul_pos (by linarith : (0 : ℝ) < 1 - η - η * c) (sub_pos.2 ha)
  rw [hs, hs]
  nlinarith

end MathlibExt.Probability.Statistics.WrongAnswerKeys
