/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Fintype.BigOperators

/-!
# What agreement with oneself says about accuracy

There is often no answer key. One can still ask a model every question twice, independently, or ask
two models, and see how often the two answers agree. What does the agreement rate say about the
rate of right answers?

Finitely many questions $x$ have weights $\omega(x) \ge 0$ with $\sum_x \omega(x) = 1$. Every
question has its answers in a finite set $Y$ and one right answer $c(x)$, and $p_x$, $q_x$ are the
laws of the answers of two models to $x$. For a question drawn with the weights $\omega$, the
accuracy $A = \sum_x \omega(x)\, p_x(c(x))$ is the probability that the answer of the first model
is right, the self-agreement $G = \sum_x \omega(x) \sum_y p_x(y)^2$ the probability that two
independent answers of this model agree, and the agreement of the two models
$G' = \sum_x \omega(x) \sum_y p_x(y)\, q_x(y)$ the probability that independent answers of the two
models agree.

* `accuracy_sq_le_agreement`: $A^2 \le G$; if $Y$ has at most $K$ elements,
  $(KA - 1)^2 \le (K - 1)(KG - 1)$, so $A$ is at most $(1 + \sqrt{(K - 1)(KG - 1)})/K$ and at least
  $(1 - \sqrt{(K - 1)(KG - 1)})/K$. The first bound is attained for every $A \in [1/K, 1]$, the
  second, for $K \ge 2$, for every $A \in [0, 1/K]$.
* `exists_agreement_eq_and_accuracy_eq_zero`: with one more possible answer that the model never
  gives and that is the right one, the self-agreement is the same and the accuracy is $0$.
* `accuracy_add_accuracy_le_one_add_agreement`: two models satisfy $A + A' \le 1 + G'$ and
  $G'^2 \le G\,G_2$, with $A'$ and $G_2$ the accuracy and the self-agreement of the second one; for
  $m \ge 2$ models the mean error rate is at least half of the mean disagreement of two distinct
  models.

**Reading.** Agreement gives a ceiling on the accuracy: when two independent answers of a model
disagree with probability $0.4$, its accuracy is at most $\sqrt{0.6} < 0.78$. It gives no positive
lower bound when the number of possible answers is not bounded. Nothing is claimed on the estimation
of $G$ from finitely many questions, on dependent answers, or on answers that mean the same but are
written differently.

## References

* X. Wang, J. Wei, D. Schuurmans, Q. Le, E. Chi, S. Narang, A. Chowdhery and D. Zhou,
  *Self-Consistency Improves Chain of Thought Reasoning in Language Models*, ICLR 2023 (not read;
  unverified).
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.LanguageModels.SelfAgreement

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Accuracy of a model on weighted questions.** For finite sets of questions $x$ and answers $y$,
real weights $\omega(x)$, real entries $p(x, y)$ and right answers $c(x)$, the accuracy is $A =
\sum_x \omega(x)\, p(x, c(x))$. When $\omega$ and every $p(x, \cdot)$ are probability laws, it is
the probability that the answer of the model to a question drawn with the weights $\omega$ is right.

Source: introduced here as notation. -/
def accuracy (ω : X → ℝ) (p : X → Y → ℝ) (c : X → Y) : ℝ := ∑ x, ω x * p x (c x)

/-- **Agreement of two models on weighted questions.** For finite sets of questions $x$ and answers
$y$, real weights $\omega(x)$ and real entries $p(x, y)$ and $q(x, y)$, the agreement is $G(p, q) =
\sum_x \omega(x) \sum_y p(x, y)\, q(x, y)$. When $\omega$ is a probability law and $p(x, \cdot)$ and
$q(x, \cdot)$ are probability laws for every $x$, this is the probability that answers drawn
independently from those laws given the same question drawn from $\omega$ are equal, and $G(p, p)$
is the self-agreement of $p$.

Source: introduced here as notation. -/
def agreement (ω : X → ℝ) (p q : X → Y → ℝ) : ℝ := ∑ x, ω x * ∑ y, p x y * q x y

-- Jensen's inequality for the square with weights `ω ≥ 0` of sum `1`.
private theorem sq_sum_le_sum_sq {ω : X → ℝ} (hω : ∀ x, 0 ≤ ω x) (hω1 : ∑ x, ω x = 1)
    (f : X → ℝ) : (∑ x, ω x * f x) ^ 2 ≤ ∑ x, ω x * f x ^ 2 := by
  have h := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two).map_sum_le (t := univ) (w := ω)
    (p := f) (fun x _ ↦ hω x) hω1 (fun _ _ ↦ Set.mem_univ _)
  simpa only [smul_eq_mul] using h

-- At one question with at most `K` answers and a law summing to `1`, the accuracy `a` and the
-- self-agreement `g` satisfy `(K a - 1)² ≤ (K - 1)(K g - 1)`.
private theorem sq_sub_le_of_card_le {K : ℕ} (hK : Fintype.card Y ≤ K)
    (r : Y → ℝ) (hr : ∑ y, r y = 1) (z : Y) :
    ((K : ℝ) * r z - 1) ^ 2 ≤ ((K : ℝ) - 1) * (K * ∑ y, r y * r y - 1) := by
  classical
  have hsplit := Finset.add_sum_erase univ r (mem_univ z)
  have hsplit2 := Finset.add_sum_erase univ (fun y ↦ r y * r y) (mem_univ z)
  have hcard : ((univ.erase z).card : ℝ) ≤ (K : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ z), card_univ]
    have h1 : 1 ≤ Fintype.card Y := Fintype.card_pos_iff.mpr ⟨z⟩
    rw [Nat.cast_sub h1]
    push_cast
    linarith [(Nat.cast_le (α := ℝ)).mpr hK]
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ.erase z) (f := r)
  have hnn : 0 ≤ ∑ y ∈ univ.erase z, r y ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrest : (1 - r z) ^ 2 ≤ ((K : ℝ) - 1) * ∑ y ∈ univ.erase z, r y ^ 2 := by
    have : ∑ y ∈ univ.erase z, r y = 1 - r z := by linarith
    rw [← this]
    exact hcs.trans (mul_le_mul_of_nonneg_right hcard hnn)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  simp only [← sq] at hsplit2 ⊢
  rw [← hsplit2]
  nlinarith [mul_le_mul_of_nonneg_left hrest hK0]

-- One question with `K` answers: the right one with probability `a`, the others equally likely.
private theorem exists_law_of_accuracy {K : ℕ} (hK : 1 ≤ K) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hK1 : K = 1 → a = 1) :
    ∃ (q : Unit → Fin K → ℝ) (d : Unit → Fin K), (∀ x y, 0 ≤ q x y) ∧
      (∀ x, ∑ y, q x y = 1) ∧ accuracy (fun _ ↦ 1) q d = a ∧
      ((K : ℝ) - 1) * (K * agreement (fun _ ↦ 1) q q - 1) = ((K : ℝ) * a - 1) ^ 2 := by
  classical
  set z : Fin K := ⟨0, hK⟩ with hz
  set b : ℝ := (1 - a) / ((K : ℝ) - 1) with hb
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hsum : ∀ u v : ℝ, ∑ y : Fin K, (if y = z then u else v) = u + ((K : ℝ) - 1) * v := by
    intro u v
    rw [← Finset.add_sum_erase univ _ (mem_univ z), ite_eq_left rfl,
      sum_congr rfl fun y hy ↦ ite_eq_right (ne_of_mem_erase hy), sum_const, card_erase_of_mem
        (mem_univ z), card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hK]
    push_cast
    ring
  -- With one answer `a = 1`; with more, the other answers share `1 - a`.
  have hbK : ((K : ℝ) - 1) * b = 1 - a := by
    rcases eq_or_lt_of_le hK with h | h
    · have hKone : (K : ℝ) = 1 := by rw [← h]; norm_num
      rw [hKone, hK1 h.symm]
      ring
    · have h1 : (1 : ℝ) < K := by exact_mod_cast h
      have h2 : (K : ℝ) - 1 ≠ 0 := by linarith
      rw [hb]
      field_simp
  have hb0 : 0 ≤ b := div_nonneg (by linarith) (by linarith)
  refine ⟨fun _ y ↦ if y = z then a else b, fun _ ↦ z, fun _ y ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> linarith
  · rw [hsum, hbK]
    ring
  · simp [accuracy]
  · have hG : agreement (fun _ : Unit ↦ (1 : ℝ)) (fun _ y ↦ if y = z then a else b)
        (fun _ y ↦ if y = z then a else b) = a ^ 2 + ((K : ℝ) - 1) * b ^ 2 := by
      simp only [agreement, Fintype.univ_unit, sum_singleton, one_mul]
      rw [← hsum]
      exact sum_congr rfl fun y _ ↦ by split_ifs <;> ring
    have h : ((K : ℝ) - 1) * (((K : ℝ) - 1) * b ^ 2) = (1 - a) ^ 2 := by
      rw [← hbK]
      ring
    rw [hG]
    linear_combination (K : ℝ) * h

/-- **For weights $\omega \ge 0$ with $\sum_x \omega(x) = 1$, the accuracy $A$ and self-agreement
$G$ satisfy $A^2 \le G$; if $\sum_y p(x, y) = 1$ for every question $x$ and there are at most $K$
answers, then $(KA - 1)^2 \le (K - 1)(KG - 1)$, so $A$ lies between $(1 - \sqrt{(K - 1)(KG - 1)})/K$
and $(1 + \sqrt{(K - 1)(KG - 1)})/K$; the upper bound is attained for every $K \ge 1$ and $A \in
[1/K, 1]$, the lower one for every $K \ge 2$ and $A \in [0, 1/K]$.** Let $X$ and $Y$ be finite sets,
$\omega : X \to \mathbb R$ with $\omega(x) \ge 0$ and $\sum_x \omega(x) = 1$, $p : X \times Y \to
\mathbb R$ and $c : X \to Y$. Let $A = \sum_x \omega(x)\, p(x, c(x))$ and $G = \sum_x \omega(x)
\sum_y p(x, y)^2$. Then:

1. $A^2 \le G$;
2. if $\sum_y p(x, y) = 1$ for every $x$ and $Y$ has at most $K$ elements, then
   $(KA - 1)^2 \le (K - 1)(KG - 1)$ and
   $(1 - \sqrt{(K - 1)(KG - 1)})/K \le A \le (1 + \sqrt{(K - 1)(KG - 1)})/K$;
3. for every natural number $K \ge 1$ and every real $a$ with $1/K \le a \le 1$, there are a law
   $p$ on a set $Y$ of $K$ answers and a right answer $c$ such that, for one question of weight
   $1$, $A = a$ and $a = (1 + \sqrt{(K - 1)(KG - 1)})/K$;
4. for every natural number $K \ge 2$ and every real $a$ with $0 \le a \le 1/K$, there are a law
   $p$ on a set $Y$ of $K$ answers and a right answer $c$ such that, for one question of weight
   $1$, $A = a$ and $a = (1 - \sqrt{(K - 1)(KG - 1)})/K$.

Source: derived here. The use of the agreement of several sampled answers of a language model, by a
majority vote, is the subject of X. Wang, J. Wei, D. Schuurmans, Q. Le, E. Chi, S. Narang, A.
Chowdhery and D. Zhou, *Self-Consistency Improves Chain of Thought Reasoning in Language Models*,
ICLR 2023 (not read; unverified). -/
theorem accuracy_sq_le_agreement {ω : X → ℝ} (hω : ∀ x, 0 ≤ ω x) (hω1 : ∑ x, ω x = 1)
    (p : X → Y → ℝ) (c : X → Y) :
    accuracy ω p c ^ 2 ≤ agreement ω p p ∧
    (∀ K : ℕ, Fintype.card Y ≤ K → (∀ x, ∑ y, p x y = 1) →
      ((K : ℝ) * accuracy ω p c - 1) ^ 2 ≤ ((K : ℝ) - 1) * (K * agreement ω p p - 1) ∧
      (1 - √(((K : ℝ) - 1) * (K * agreement ω p p - 1))) / K ≤ accuracy ω p c ∧
      accuracy ω p c ≤ (1 + √(((K : ℝ) - 1) * (K * agreement ω p p - 1))) / K) ∧
    (∀ K : ℕ, 1 ≤ K → ∀ a : ℝ, 1 / (K : ℝ) ≤ a → a ≤ 1 →
      ∃ (q : Unit → Fin K → ℝ) (d : Unit → Fin K), (∀ x y, 0 ≤ q x y) ∧
        (∀ x, ∑ y, q x y = 1) ∧ accuracy (fun _ ↦ 1) q d = a ∧
        a = (1 + √(((K : ℝ) - 1) * (K * agreement (fun _ ↦ 1) q q - 1))) / K) ∧
    (∀ K : ℕ, 2 ≤ K → ∀ a : ℝ, 0 ≤ a → a ≤ 1 / (K : ℝ) →
      ∃ (q : Unit → Fin K → ℝ) (d : Unit → Fin K), (∀ x y, 0 ≤ q x y) ∧
        (∀ x, ∑ y, q x y = 1) ∧ accuracy (fun _ ↦ 1) q d = a ∧
        a = (1 - √(((K : ℝ) - 1) * (K * agreement (fun _ ↦ 1) q q - 1))) / K) := by
  classical
  refine ⟨?_, fun K hK hp1 ↦ ?_, fun K hK a ha ha1 ↦ ?_, fun K hK a ha0 ha ↦ ?_⟩
  · -- Jensen, then one square is at most the sum of the squares.
    refine (sq_sum_le_sum_sq hω hω1 fun x ↦ p x (c x)).trans (sum_le_sum fun x _ ↦ ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hω x)
    simp only [← sq]
    exact single_le_sum (f := fun y ↦ p x y ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ (c x))
  · have hineq :
        ((K : ℝ) * accuracy ω p c - 1) ^ 2 ≤ ((K : ℝ) - 1) * (K * agreement ω p p - 1) := by
      have hlin : (K : ℝ) * accuracy ω p c - 1 = ∑ x, ω x * (K * p x (c x) - 1) := by
        simp only [accuracy, mul_sub, mul_one, sum_sub_distrib, hω1, mul_sum]
        congr 1
        exact sum_congr rfl fun x _ ↦ by ring
      have hlin2 : ((K : ℝ) - 1) * (K * agreement ω p p - 1) =
          ∑ x, ω x * (((K : ℝ) - 1) * (K * ∑ y, p x y * p x y - 1)) := by
        simp only [agreement]
        rw [show ∑ x, ω x * (((K : ℝ) - 1) * (K * ∑ y, p x y * p x y - 1)) =
          ((K : ℝ) - 1) * (K * ∑ x, ω x * ∑ y, p x y * p x y - ∑ x, ω x) by
            rw [mul_sum, ← sum_sub_distrib, mul_sum]
            exact sum_congr rfl fun x _ ↦ by ring, hω1]
      rw [hlin, hlin2]
      exact (sq_sum_le_sum_sq hω hω1 _).trans (sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (sq_sub_le_of_card_le hK (p x) (hp1 x) (c x)) (hω x))
    -- The number `K` is positive, since `Y` is not empty.
    obtain ⟨x₀, -⟩ : ∃ x, x ∈ (univ : Finset X) := by
      by_contra h
      push Not at h
      rw [Finset.eq_empty_of_forall_notMem h, sum_empty] at hω1
      exact zero_ne_one hω1
    have hKpos : (0 : ℝ) < K := by
      have := Fintype.card_pos_iff.mpr ⟨c x₀⟩
      exact_mod_cast this.trans_le hK
    have h := Real.sqrt_le_sqrt hineq
    rw [Real.sqrt_sq_eq_abs] at h
    refine ⟨hineq, ?_, ?_⟩
    · rw [div_le_iff₀ hKpos]
      linarith [neg_abs_le ((K : ℝ) * accuracy ω p c - 1)]
    · rw [le_div_iff₀ hKpos]
      linarith [le_abs_self ((K : ℝ) * accuracy ω p c - 1)]
  · -- The upper bound is attained when the other answers are equally likely.
    have hKr : (0 : ℝ) < K := by exact_mod_cast hK
    have ha' : 1 ≤ (K : ℝ) * a := by rwa [div_le_iff₀ hKr, mul_comm] at ha
    obtain ⟨q, d, h0, hs, hA, hG⟩ := exists_law_of_accuracy hK
      (le_trans (by positivity) ha) ha1 fun h ↦ le_antisymm ha1 (by simpa [h] using ha')
    refine ⟨q, d, h0, hs, hA, ?_⟩
    rw [hG, Real.sqrt_sq (by linarith)]
    field_simp
    ring
  · -- So is the lower bound.
    have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have ha' : (K : ℝ) * a ≤ 1 := by rwa [le_div_iff₀ hKr, mul_comm] at ha
    have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    obtain ⟨q, d, h0, hs, hA, hG⟩ := exists_law_of_accuracy (by omega : 1 ≤ K) ha0
      (by nlinarith) fun h ↦ by omega
    refine ⟨q, d, h0, hs, hA, ?_⟩
    rw [hG, Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith)]
    field_simp
    ring

/-- **Making a new answer that the model never gives the right answer to every question preserves
self-agreement and gives accuracy $0$: without a bound on the number of possible answers,
self-agreement gives no positive lower bound on accuracy.** Let $X$ and $Y$ be finite sets, $\omega
: X \to \mathbb R$ and $p : X \times Y \to \mathbb R$. Let the set of answers be $Y$ with one more
answer $\star$, and let $p'(x, y) = p(x, y)$ for $y \in Y$ and $p'(x, \star) = 0$. Then $\sum_x
\omega(x) \sum_y p'(x, y)^2 = \sum_x \omega(x) \sum_y p(x, y)^2$, the sums over all the answers, and
with the right answer $\star$ for every question the accuracy $\sum_x \omega(x)\, p'(x, \star)$ is
$0$.

Source: derived here. -/
theorem exists_agreement_eq_and_accuracy_eq_zero (ω : X → ℝ) (p : X → Y → ℝ) :
    ∃ p' : X → Option Y → ℝ, (∀ x y, p' x (some y) = p x y) ∧ (∀ x, p' x none = 0) ∧
      agreement ω p' p' = agreement ω p p ∧ accuracy ω p' (fun _ ↦ none) = 0 := by
  refine ⟨fun x o ↦ o.elim 0 (p x), fun _ _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · simp [agreement, Fintype.sum_option]
  · simp [accuracy]

/-- **For weights $\omega \ge 0$ with $\sum_x \omega(x) = 1$ and answer laws $p$, $q$, the
accuracies satisfy $A + A' \le 1 + G'$ with $G'$ the agreement of the two models, $G'^2 \le G\,G_2$
with $G$, $G_2$ their self-agreements, and for $m$ models the sum over ordered pairs of distinct
models of $1 - G'$ is at most $2(m - 1)$ times the sum of the error rates.** Let $X$ and $Y$ be
finite sets, $\omega : X \to \mathbb R$ with $\omega(x) \ge 0$ and $c : X \to Y$. For
$p, q : X \times Y \to \mathbb R$ write $A(p) = \sum_x \omega(x)\, p(x, c(x))$ and
$G(p, q) = \sum_x \omega(x) \sum_y p(x, y)\, q(x, y)$. Then:

1. if $\sum_x \omega(x) = 1$, $p, q \ge 0$ and $\sum_y p(x, y) = \sum_y q(x, y) = 1$ for every
   $x$, then $A(p) + A(q) \le 1 + G(p, q)$;
2. $G(p, q)^2 \le G(p, p)\, G(q, q)$ for all $p, q$;
3. if $\sum_x \omega(x) = 1$ and $p_1, \dots, p_m \ge 0$ with $\sum_y p_i(x, y) = 1$ for every $i$
   and $x$, then $\sum_{i \ne j} (1 - G(p_i, p_j)) \le 2(m - 1) \sum_i (1 - A(p_i))$, the first sum
   over ordered pairs of distinct indices.

Source: derived here. -/
theorem accuracy_add_accuracy_le_one_add_agreement {ω : X → ℝ} (hω : ∀ x, 0 ≤ ω x) (c : X → Y) :
    (∑ x, ω x = 1 → ∀ p q : X → Y → ℝ, (∀ x y, 0 ≤ p x y) → (∀ x y, 0 ≤ q x y) →
      (∀ x, ∑ y, p x y = 1) → (∀ x, ∑ y, q x y = 1) →
      accuracy ω p c + accuracy ω q c ≤ 1 + agreement ω p q) ∧
    (∀ p q : X → Y → ℝ, agreement ω p q ^ 2 ≤ agreement ω p p * agreement ω q q) ∧
    (∑ x, ω x = 1 → ∀ (m : ℕ) (P : Fin m → X → Y → ℝ), (∀ i x y, 0 ≤ P i x y) →
      (∀ i x, ∑ y, P i x y = 1) →
      ∑ i, ∑ j ∈ univ.erase i, (1 - agreement ω (P i) (P j)) ≤
        2 * ((m : ℝ) - 1) * ∑ i, (1 - accuracy ω (P i) c)) := by
  classical
  -- Two error rates add up to at least the disagreement.
  have htwo : ∑ x, ω x = 1 → ∀ p q : X → Y → ℝ, (∀ x y, 0 ≤ p x y) → (∀ x y, 0 ≤ q x y) →
      (∀ x, ∑ y, p x y = 1) → (∀ x, ∑ y, q x y = 1) →
      accuracy ω p c + accuracy ω q c ≤ 1 + agreement ω p q := by
    intro hω1 p q hp hq hp1 hq1
    have hle : ∀ x, p x (c x) + q x (c x) ≤ 1 + ∑ y, p x y * q x y := by
      intro x
      have ha1 : p x (c x) ≤ 1 := (hp1 x) ▸ single_le_sum (fun y _ ↦ hp x y) (mem_univ (c x))
      have hb1 : q x (c x) ≤ 1 := (hq1 x) ▸ single_le_sum (fun y _ ↦ hq x y) (mem_univ (c x))
      have hab : p x (c x) * q x (c x) ≤ ∑ y, p x y * q x y :=
        single_le_sum (f := fun y ↦ p x y * q x y) (fun y _ ↦ mul_nonneg (hp x y) (hq x y))
          (mem_univ (c x))
      nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)]
    calc accuracy ω p c + accuracy ω q c = ∑ x, ω x * (p x (c x) + q x (c x)) := by
          simp only [accuracy, ← sum_add_distrib, mul_add]
      _ ≤ ∑ x, ω x * (1 + ∑ y, p x y * q x y) :=
          sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hle x) (hω x)
      _ = 1 + agreement ω p q := by
          simp only [agreement, mul_add, mul_one, sum_add_distrib, hω1]
  refine ⟨htwo, fun p q ↦ ?_, fun hω1 m P hP hP1 ↦ ?_⟩
  · -- Cauchy–Schwarz over the pairs (question, answer), with the weights split as square roots.
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (X × Y))
      (fun z ↦ √(ω z.1) * p z.1 z.2) (fun z ↦ √(ω z.1) * q z.1 z.2)
    have hsq : ∀ x, √(ω x) * √(ω x) = ω x := fun x ↦ Real.mul_self_sqrt (hω x)
    have hpq : ∀ (r s : X → Y → ℝ), ∑ z : X × Y, (√(ω z.1) * r z.1 z.2) * (√(ω z.1) * s z.1 z.2) =
        agreement ω r s := by
      intro r s
      rw [Fintype.sum_prod_type]
      simp only [agreement, mul_sum]
      exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
        rw [show √(ω x) * r x y * (√(ω x) * s x y) = (√(ω x) * √(ω x)) * (r x y * s x y) by ring,
          hsq]
    simp only [sq] at hcs
    rw [hpq, hpq, hpq] at hcs
    rw [sq]
    exact hcs
  · -- Sum the bound for two models over the ordered pairs.
    set e : Fin m → ℝ := fun i ↦ 1 - accuracy ω (P i) c with he
    have hpair : ∀ i j, 1 - agreement ω (P i) (P j) ≤ e i + e j := fun i j ↦ by
      have := htwo hω1 (P i) (P j) (hP i) (hP j) (hP1 i) (hP1 j)
      simp only [he]
      linarith
    calc ∑ i, ∑ j ∈ univ.erase i, (1 - agreement ω (P i) (P j))
        ≤ ∑ i, ∑ j ∈ univ.erase i, (e i + e j) :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hpair i j
      _ = ∑ i, (((m : ℝ) - 1) * e i + (∑ j, e j - e i)) := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ i), card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_erase_add univ e (mem_univ i)]
          rcases Nat.eq_zero_or_pos m with hm | hm
          · exact absurd i.2 (by omega)
          · rw [Nat.cast_sub hm]
            push_cast
            ring
      _ = 2 * ((m : ℝ) - 1) * ∑ i, e i := by
          rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← mul_sum]
          ring

end Cslib.MachineLearning.LanguageModels.SelfAgreement
