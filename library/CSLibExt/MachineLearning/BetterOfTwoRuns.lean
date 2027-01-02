/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import CSLibExt.MachineLearning.TwoExpertsMinimax
import Mathlib.Tactic

/-!
# Reporting the better of two runs that guess: the mean excess over half the questions

A model is run twice on a test of $n$ two-choice questions, and the better of the two scores is
reported. If the model only guesses, each run answers every question rightly with probability $1/2$,
independently of the other run and of the other questions, and each score has the mean $n/2$. How
much does reporting the better run add? The better score has the mean
$n/2 + n\binom{2n}{n}/(2 \cdot 4^n)$, so the excess over $n/2$ lies between $\sqrt n/4$ and
$\sqrt{2n}/4$, and divided by $\sqrt n$ it tends to $1/(2\sqrt\pi)$.

* `meanBetterScore`: the mean of the better of the two scores of two independent runs that guess
  every one of $n$ two-choice questions.
* `meanBetterScore_eq`: for every $n$, this mean is $n/2 + n\binom{2n}{n}/(2 \cdot 4^n)$.
* `meanBetterScore_bounds`: for every $n$, the excess over $n/2$ lies between $\sqrt n/4$ and
  $\sqrt{2n}/4$.
* `tendsto_meanBetterScore`: the excess over $n/2$ divided by $\sqrt n$ tends to $1/(2\sqrt\pi)$.

**Reading.** For a test of $1$ question the better score has the mean $3/4$, and for $2$ questions
the mean $11/8$. For a test of $100$ questions the excess lies between $2.5$ and $3.6$ questions, so
a model that only guesses reports an accuracy above $52.5\%$ on average (tests).

## References

* T. M. Cover, *Behavior of sequential predictors of binary sequences*, Transactions of the 4th
  Prague Conference on Information Theory, Statistical Decision Functions, Random Processes, 1965.
-/

@[expose] public section

namespace Cslib.MachineLearning.BetterOfTwoRuns

open Finset Filter Topology

/-- **The mean of the better of two scores of two independent runs that guess.** For $n$ two-choice
questions, a run is a list $a$ of $n$ answers, true for a right answer, and its score is the number
of right answers. Two independent runs $a$ and $b$ that guess are uniform among the $4^n$ pairs of
lists. The mean of the better score is the average of $\max(\text{score}(a), \text{score}(b))$ over
these pairs.

Source: introduced here, as notation. -/
noncomputable def meanBetterScore (n : ℕ) : ℝ :=
  (∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
    (max #{i | a i = true} #{i | b i = true} : ℝ)) / 4 ^ n

/-! ### Scores as sums of signs -/

-- The sign of an answer: `1` when right, `-1` when wrong.
private noncomputable def sgn (x : Bool) : ℝ := if x then 1 else -1

-- A score is half of the sum of the signs plus the number of questions.
private lemma score_eq {n : ℕ} (a : Fin n → Bool) :
    (#{i | a i = true} : ℝ) = ((∑ i, sgn (a i)) + n) / 2 := by
  have h : ∀ i, sgn (a i) = 2 * (if a i = true then (1 : ℝ) else 0) - 1 := by
    intro i
    unfold sgn
    cases a i <;> norm_num
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, Fintype.card_fin]
  simp

-- Reversing every answer changes the sign of the sum.
private lemma sum_sgn_not {n : ℕ} (b : Fin n → Bool) :
    ∑ i, sgn (!b i) = -∑ i, sgn (b i) := by
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold sgn
  cases b i <;> simp

-- Reversing is a bijection of the runs.
private lemma bijective_not (n : ℕ) :
    Function.Bijective (fun b : Fin n → Bool => fun i => !b i) := by
  refine Function.Involutive.bijective fun b => ?_
  funext i
  simp

-- A sum over the runs does not change when every answer is reversed.
private lemma sum_not_eq {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    ∑ b : Fin n → Bool, f (fun i => !b i) = ∑ b, f b :=
  Fintype.sum_bijective _ (bijective_not n) _ _ fun _ => rfl

-- The sum of the signs has mean `0`.
private lemma sum_sum_sgn (n : ℕ) : ∑ a : Fin n → Bool, ∑ i, sgn (a i) = 0 := by
  have h := sum_not_eq (fun a : Fin n → Bool => ∑ i, sgn (a i))
  simp only [sum_sgn_not, sum_neg_distrib] at h
  linarith

-- The better score is half the number of questions plus a quarter of the sum and of the
-- distance of the two sums of signs.
private lemma max_score_eq {n : ℕ} (a b : Fin n → Bool) :
    (max #{i | a i = true} #{i | b i = true} : ℝ) =
      n / 2 + ((∑ i, sgn (a i)) + ∑ i, sgn (b i)) / 4 +
        |(∑ i, sgn (a i)) - ∑ i, sgn (b i)| / 4 := by
  rw [score_eq a, score_eq b]
  rcases le_total (∑ i, sgn (a i)) (∑ i, sgn (b i)) with h | h
  · rw [max_eq_right (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]
    ring

-- The pairs of runs are the runs of twice as many questions.
private lemma sum_pairs_abs (n : ℕ) :
    ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, |(∑ i, sgn (a i)) - ∑ i, sgn (b i)| =
      2 ^ (2 * n) * Cslib.MachineLearning.TwoExpertsMinimax.walkAbs (2 * n) 0 := by
  have h1 : ∀ a : Fin n → Bool, ∑ b : Fin n → Bool, |(∑ i, sgn (a i)) - ∑ i, sgn (b i)| =
      ∑ b : Fin n → Bool, |(∑ i, sgn (a i)) + ∑ i, sgn (b i)| := by
    intro a
    rw [← sum_not_eq (fun b : Fin n → Bool => |(∑ i, sgn (a i)) - ∑ i, sgn (b i)|)]
    simp only [sum_sgn_not, sub_neg_eq_add]
  simp_rw [h1]
  rw [Cslib.MachineLearning.TwoExpertsMinimax.walkAbs, mul_div_cancel₀ _ (by positivity),
    two_mul]
  rw [← Fintype.sum_prod_type', ← (Fin.appendEquiv n n).sum_comp]
  refine Fintype.sum_congr _ _ fun p => ?_
  simp only [Fin.appendEquiv_apply, zero_add, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, sgn]

-- The mean better score through the value of two experts.
private lemma meanBetterScore_eq_minimaxValue (n : ℕ) :
    meanBetterScore n =
      n / 2 + Cslib.MachineLearning.TwoExpertsMinimax.minimaxValue (2 * n) / 2 := by
  have hsum : ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
      (max #{i | a i = true} #{i | b i = true} : ℝ) =
      4 ^ n * (n / 2) + 2 ^ (2 * n) * Cslib.MachineLearning.TwoExpertsMinimax.walkAbs (2 * n) 0 / 4
      := by
    simp_rw [max_score_eq]
    simp only [sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_pairs_abs, ← mul_sum, sum_sum_sgn]
    push_cast
    rw [show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
    ring
  rw [meanBetterScore, hsum, show (2 : ℝ) ^ (2 * n) = 4 ^ n by rw [pow_mul]; norm_num,
    Cslib.MachineLearning.TwoExpertsMinimax.minimaxValue]
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  ring

/-- **For two runs that answer each of $n$ two-choice questions rightly with probability $1/2$,
independently, the better score has the mean $n/2 + n\binom{2n}{n}/(2 \cdot 4^n)$.** Let two runs
answer each of $n$ two-choice
questions rightly with probability $1/2$, independently of each other and of the other questions.
Then for every $n \ge 0$ the mean of the better of the two scores is
$n/2 + n\binom{2n}{n}/(2 \cdot 4^n)$.

Source: derived here, from the closed form of the mean distance from $0$ of a sum of independent
uniform signs, which is de Moivre's formula for the mean absolute deviation of a binomial count. -/
theorem meanBetterScore_eq (n : ℕ) :
    meanBetterScore n = n / 2 + n * (2 * n).choose n / (2 * 4 ^ n) := by
  rw [meanBetterScore_eq_minimaxValue,
    (Cslib.MachineLearning.TwoExpertsMinimax.minimaxValue_closed_form n 0).1]
  ring

/-- **For two runs that answer each of $n$ two-choice questions rightly with probability $1/2$,
independently, the excess of the mean better score over $n/2$ lies between $\sqrt n/4$ and
$\sqrt{2n}/4$.** Let two runs answer each
of $n$ two-choice questions rightly with probability $1/2$, independently of each other and of the
other questions. Then for every $n \ge 0$ the mean of the better of the two scores minus $n/2$ lies
between $\sqrt n/4$ and $\sqrt{2n}/4$.

Source: derived here. -/
theorem meanBetterScore_bounds (n : ℕ) :
    √n / 4 ≤ meanBetterScore n - n / 2 ∧ meanBetterScore n - n / 2 ≤ √(2 * n) / 4 := by
  obtain ⟨-, -, -, hlo, hhi⟩ :=
    Cslib.MachineLearning.TwoExpertsMinimax.minimaxValue_closed_form 0 (2 * n)
  rw [meanBetterScore_eq_minimaxValue]
  push_cast at hlo hhi
  have h8 : √(2 * (n : ℝ) / 8) = √n / 2 := by
    rw [show 2 * (n : ℝ) / 8 = n / 2 ^ 2 by ring, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [h8] at hlo
  constructor <;> linarith

/-- **For two runs that answer each of $n$ two-choice questions rightly with probability $1/2$,
independently, the excess of the mean better score over $n/2$, divided by $\sqrt n$, tends to
$1/(2\sqrt\pi)$.** Let two runs answer
each of $n$ two-choice questions rightly with probability $1/2$, independently of each other and of
the other questions. Then, as $n \to \infty$, the mean of the better of the two scores minus $n/2$,
divided by $\sqrt n$, tends to $1/(2\sqrt\pi)$.

Source: derived here. -/
theorem tendsto_meanBetterScore :
    Tendsto (fun n : ℕ => (meanBetterScore n - n / 2) / √n) atTop (𝓝 (1 / (2 * √Real.pi))) := by
  have h2n : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n)) tendsto_id
  have hV := Cslib.MachineLearning.TwoExpertsMinimax.tendsto_minimaxValue_div_sqrt.comp h2n
  have hlim := hV.mul_const (√2 / 2)
  have hval : 1 / √(2 * Real.pi) * (√2 / 2) = 1 / (2 * √Real.pi) := by
    rw [Real.sqrt_mul (by norm_num)]
    have : (0 : ℝ) < √2 := by positivity
    have : (0 : ℝ) < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
    field_simp
  rw [hval] at hlim
  refine hlim.congr fun n => ?_
  simp only [Function.comp_apply, meanBetterScore_eq_minimaxValue, add_sub_cancel_left]
  push_cast
  rw [Real.sqrt_mul (by norm_num)]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
    have : (0 : ℝ) < √2 := by positivity
    field_simp

end Cslib.MachineLearning.BetterOfTwoRuns
