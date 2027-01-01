/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.BradleyTerryPlackettLuce
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Consistent verdicts of a judge asked in both orders

A judge that compares two answers often prefers the one shown first. One asks it twice, once in
each order. When the two verdicts disagree, is it noise or bias?

Two answers have scores that differ by $D$. With a bias $b$ for the first place, the first answer
wins with probability $f_1 = \sigma(D + b)$ when shown first and $f_2 = \sigma(D - b)$ when shown
second, where $\sigma(x) = 1/(1 + e^{-x})$; the two verdicts are independent.

* `four_outcomes`: the two verdicts are one draw from a softmax with the logits $D$, $-D$, $b$ and
  $-b$: the first answer wins twice, the second answer wins twice, the first place wins twice and
  the second place wins twice with probabilities proportional to $e^D$, $e^{-D}$, $e^b$, $e^{-b}$.
* `consistent_verdicts`: given that the verdicts agree, the first answer wins with probability
  $\sigma(2D)$, whatever $b$; given that they disagree, the first place wins with probability
  $\sigma(2b)$, whatever $D$. The verdicts agree with probability $\cosh D/(\cosh D + \cosh b)$,
  which decreases with $|b|$, tends to $0$, and increases with $|D|$.
* `random_bias`: if the bias changes from question to question, the consistent verdicts still give
  $\sigma(2D)$ exactly, while the mean log-odds of the two win rates lie between $0$ and $D$, and
  equal $D$ only when $D = 0$ or the bias does not change.
* `consistent_verdicts_scores`: for several answers and biases that do not depend on the direction
  of the pair, possibly random, the consistent verdicts follow the Bradley–Terry model with the
  doubled scores.

**Reading.** If one keeps only the pairs of verdicts that agree, nothing remains of the bias, even
when it changes from question to question. The mean log-odds of the win rates of the two orders do
not have this property when the bias varies and $D \ne 0$. For a fixed bias $b$, the average of the
two win rates is the win rate $F_1 = F_2$ for the bias $\pm b$ with probability $1/2$ each; so for
$b \ne 0$ and $D \ne 0$ its log-odds differ from $D$, and they lie between $0$ and $D$. The price
of the consistent verdicts is the share of pairs lost, which is large when $|b|$ is much larger
than $|D|$. If the bias is fixed but depends on the direction of the pair, $b_{ij} \ne b_{ji}$, the
consistent verdicts follow $\sigma(2(r_i - r_j) + b_{ij} - b_{ji})$ (not formalized). Nothing is
claimed on verdicts that depend on each other given the bias, or on real judges.

## References

* L. Zheng, W.-L. Chiang, Y. Sheng, S. Zhuang, Z. Wu, Y. Zhuang, Z. Lin, Z. Li, D. Li, E. P. Xing,
  H. Zhang, J. E. Gonzalez and I. Stoica, *Judging LLM-as-a-Judge with MT-Bench and Chatbot Arena*,
  NeurIPS 2023 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.ConsistentVerdicts

open Finset Filter Topology Real

/-- **Mean log-odds of two probabilities.** For real numbers $F_1$ and $F_2$, the mean log-odds is

$$\frac{1}{2}\Bigl(\log\frac{F_1}{1 - F_1} + \log\frac{F_2}{1 - F_2}\Bigr).$$

Source: introduced here. -/
noncomputable def meanLogOdds (F₁ F₂ : ℝ) : ℝ :=
  (log (F₁ / (1 - F₁)) + log (F₂ / (1 - F₂))) / 2

/-! ### The four outcomes -/

-- The logistic function of `D + b` and `D - b` in terms of `e^D` and `e^b`.
private lemma sigmoid_add_eq (D b : ℝ) :
    sigmoid (D + b) = exp D * exp b / (1 + exp D * exp b) := by
  have hx := exp_pos D
  have hy := exp_pos b
  rw [sigmoid_def, neg_add, exp_add, exp_neg, exp_neg]
  field_simp
  ring

private lemma sigmoid_sub_eq (D b : ℝ) : sigmoid (D - b) = exp D / (exp D + exp b) := by
  have hx := exp_pos D
  have hy := exp_pos b
  rw [sigmoid_def, neg_sub, exp_sub]
  field_simp

-- The logistic function of `2t` as a ratio of exponentials.
private lemma sigmoid_two_mul (t : ℝ) : sigmoid (2 * t) = exp t / (exp t + exp (-t)) := by
  have h := exp_pos t
  rw [sigmoid_def, show -(2 * t) = -t + -t by ring, exp_add, exp_neg]
  field_simp

/-- **The two independent verdicts in the two orders name the first answer twice, the second answer
twice, the first place twice and the second place twice with probabilities $e^D/Z$, $e^{-D}/Z$,
$e^b/Z$ and $e^{-b}/Z$, where $Z = e^D + e^{-D} + e^b + e^{-b}$.** Let $D$ and $b$ be real numbers
and $\sigma(x) = 1/(1 + e^{-x})$ the logistic function. A judge compares two answers whose scores
differ by $D$, with a bias $b$ for the first place: the first answer wins with probability
$f_1 = \sigma(D + b)$ when it is shown first and $f_2 = \sigma(D - b)$ when it is shown second, and
the two verdicts are independent. The first place wins twice when the first answer wins in the first
order and loses in the second. Let $Z = e^D + e^{-D} + e^b + e^{-b}$. Then:

1. $f_1 f_2 = e^D/Z$;
2. $(1 - f_1)(1 - f_2) = e^{-D}/Z$;
3. $f_1 (1 - f_2) = e^b/Z$;
4. $(1 - f_1) f_2 = e^{-b}/Z$.

Source: derived here. Background: L. Zheng, W.-L. Chiang, Y. Sheng, S. Zhuang, Z. Wu, Y. Zhuang, Z.
Lin, Z. Li, D. Li, E. P. Xing, H. Zhang, J. E. Gonzalez and I. Stoica, *Judging LLM-as-a-Judge with
MT-Bench and Chatbot Arena*, NeurIPS 2023 (not read; unverified). -/
theorem four_outcomes (D b : ℝ) :
    sigmoid (D + b) * sigmoid (D - b) = exp D / (exp D + exp (-D) + exp b + exp (-b)) ∧
    (1 - sigmoid (D + b)) * (1 - sigmoid (D - b)) =
      exp (-D) / (exp D + exp (-D) + exp b + exp (-b)) ∧
    sigmoid (D + b) * (1 - sigmoid (D - b)) =
      exp b / (exp D + exp (-D) + exp b + exp (-b)) ∧
    (1 - sigmoid (D + b)) * sigmoid (D - b) =
      exp (-b) / (exp D + exp (-D) + exp b + exp (-b)) := by
  have hx := exp_pos D
  have hy := exp_pos b
  simp only [sigmoid_add_eq, sigmoid_sub_eq, exp_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-! ### Consistent and inconsistent verdicts -/

/-- **The two verdicts agree with probability $\cosh D/(\cosh D + \cosh b)$; given that they agree,
the first answer wins with probability $\sigma(2D)$; given that they disagree, the first place wins
with probability $\sigma(2b)$; and the probability of agreement decreases strictly with $|b|$, tends
to $0$ as $b$ tends to plus or minus infinity, and increases strictly with $|D|$.** Let $D$ and $b$
be real numbers and $\sigma(x) = 1/(1 + e^{-x})$ the logistic function. A judge compares two answers
whose scores differ by $D$, with a bias $b$ for the first place: the first answer wins with
probability $f_1 = \sigma(D + b)$ when it is shown first and $f_2 = \sigma(D - b)$ when it is shown
second, and the two verdicts are independent. Then:

1. $f_1 f_2 + (1 - f_1)(1 - f_2) = \cosh D/(\cosh D + \cosh b)$;
2. $f_1 f_2 / (f_1 f_2 + (1 - f_1)(1 - f_2)) = \sigma(2D)$;
3. $f_1 (1 - f_2) / (f_1 (1 - f_2) + (1 - f_1) f_2) = \sigma(2b)$;
4. $\cosh D/(\cosh D + \cosh b_2) < \cosh D/(\cosh D + \cosh b_1)$ for all real $b_1, b_2$ with
   $|b_1| < |b_2|$;
5. $\cosh D/(\cosh D + \cosh b_1) \to 0$ as $b_1 \to \infty$;
6. $\cosh D/(\cosh D + \cosh b_1) \to 0$ as $b_1 \to -\infty$;
7. $\cosh D_1/(\cosh D_1 + \cosh b) < \cosh D_2/(\cosh D_2 + \cosh b)$ for all real $D_1, D_2$ with
   $|D_1| < |D_2|$.

Source: derived here. Background: L. Zheng, W.-L. Chiang, Y. Sheng, S. Zhuang, Z. Wu, Y. Zhuang, Z.
Lin, Z. Li, D. Li, E. P. Xing, H. Zhang, J. E. Gonzalez and I. Stoica, *Judging LLM-as-a-Judge with
MT-Bench and Chatbot Arena*, NeurIPS 2023 (not read; unverified). -/
theorem consistent_verdicts (D b : ℝ) :
    sigmoid (D + b) * sigmoid (D - b) + (1 - sigmoid (D + b)) * (1 - sigmoid (D - b)) =
      cosh D / (cosh D + cosh b) ∧
    sigmoid (D + b) * sigmoid (D - b) /
        (sigmoid (D + b) * sigmoid (D - b) + (1 - sigmoid (D + b)) * (1 - sigmoid (D - b))) =
      sigmoid (2 * D) ∧
    sigmoid (D + b) * (1 - sigmoid (D - b)) /
        (sigmoid (D + b) * (1 - sigmoid (D - b)) + (1 - sigmoid (D + b)) * sigmoid (D - b)) =
      sigmoid (2 * b) ∧
    (∀ b₁ b₂ : ℝ, |b₁| < |b₂| → cosh D / (cosh D + cosh b₂) < cosh D / (cosh D + cosh b₁)) ∧
    Tendsto (fun b₁ => cosh D / (cosh D + cosh b₁)) atTop (𝓝 0) ∧
    Tendsto (fun b₁ => cosh D / (cosh D + cosh b₁)) atBot (𝓝 0) ∧
    (∀ D₁ D₂ : ℝ, |D₁| < |D₂| → cosh D₁ / (cosh D₁ + cosh b) < cosh D₂ / (cosh D₂ + cosh b)) := by
  obtain ⟨h1, h2, h3, h4⟩ := four_outcomes D b
  have hZ : 0 < exp D + exp (-D) + exp b + exp (-b) := by positivity
  have hcD : 0 < cosh D := cosh_pos D
  have hcb : 0 < cosh b := cosh_pos b
  have hlim : Tendsto (fun b₁ => cosh D / (cosh D + cosh b₁)) atTop (𝓝 0) := by
    have hc : Tendsto cosh atTop atTop := by
      refine tendsto_atTop_mono (fun u => ?_) (tendsto_exp_atTop.atTop_div_const two_pos)
      rw [cosh_eq]
      have := exp_pos (-u)
      linarith
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop _ hc)
  refine ⟨?_, ?_, ?_, fun b₁ b₂ h => ?_, hlim, ?_, fun D₁ D₂ h => ?_⟩
  · rw [h1, h2, cosh_eq, cosh_eq]
    field_simp
    ring
  · rw [h1, h2, sigmoid_two_mul]
    field_simp
  · rw [h3, h4, sigmoid_two_mul]
    field_simp
  · have := cosh_lt_cosh.2 h
    exact div_lt_div_of_pos_left hcD (by linarith [cosh_pos b₁]) (by linarith)
  · refine (hlim.comp tendsto_neg_atBot_atTop).congr fun u => ?_
    simp only [Function.comp, cosh_neg]
  · have := cosh_lt_cosh.2 h
    have h₁ := cosh_pos D₁
    rw [div_lt_div_iff₀ (by linarith) (by linarith [cosh_pos D₂])]
    nlinarith

/-! ### A bias that changes from question to question -/

-- Some weight of a law on a finite set is positive.
private lemma exists_weight_pos {X : Type*} [Fintype X] {ω : X → ℝ} (hω1 : ∑ x, ω x = 1) :
    ∃ x, 0 < ω x := by
  obtain ⟨x, -, hx⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ)) (g := ω)
    (by simp [hω1])
  exact ⟨x, hx⟩

-- A weighted sum of positive terms with weights of a law is positive.
private lemma weighted_pos {X : Type*} [Fintype X] {ω : X → ℝ} (hω : ∀ x, 0 ≤ ω x)
    (hω1 : ∑ x, ω x = 1) {g : X → ℝ} (hg : ∀ x, 0 < g x) : 0 < ∑ x, ω x * g x := by
  obtain ⟨x₀, hx₀⟩ := exists_weight_pos hω1
  exact lt_of_lt_of_le (mul_pos hx₀ (hg x₀)) (single_le_sum (f := fun x => ω x * g x)
    (fun x _ => mul_nonneg (hω x) (hg x).le) (mem_univ x₀))

-- The consistent verdicts for a random bias.
private lemma weighted_consistent {X : Type*} [Fintype X] {ω : X → ℝ} (hω : ∀ x, 0 ≤ ω x)
    (hω1 : ∑ x, ω x = 1) (D : ℝ) (β : X → ℝ) :
    (∑ x, ω x * (sigmoid (D + β x) * sigmoid (D - β x))) /
        (∑ x, ω x * (sigmoid (D + β x) * sigmoid (D - β x) +
          (1 - sigmoid (D + β x)) * (1 - sigmoid (D - β x)))) = sigmoid (2 * D) := by
  have hW := weighted_pos hω hω1 (g := fun x => 1 / (exp D + exp (-D) + exp (β x) +
    exp (-β x))) (fun x => by positivity)
  have hn : ∑ x, ω x * (sigmoid (D + β x) * sigmoid (D - β x)) =
      exp D * ∑ x, ω x * (1 / (exp D + exp (-D) + exp (β x) + exp (-β x))) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [(four_outcomes D (β x)).1]
    ring
  have hd : ∑ x, ω x * (sigmoid (D + β x) * sigmoid (D - β x) +
      (1 - sigmoid (D + β x)) * (1 - sigmoid (D - β x))) =
      (exp D + exp (-D)) * ∑ x, ω x * (1 / (exp D + exp (-D) + exp (β x) + exp (-β x))) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [(four_outcomes D (β x)).1, (four_outcomes D (β x)).2.1]
    ring
  rw [hn, hd, sigmoid_two_mul, mul_div_mul_right _ _ hW.ne']

-- The gap between `e^{2D}` times the product of the losing probabilities and the product of the
-- winning probabilities, symmetrized over two values of the bias.
private lemma pair_terms (D β₁ β₂ : ℝ) :
    (exp (2 * D) * ((1 - sigmoid (D + β₁)) * (1 - sigmoid (D - β₂))) -
        sigmoid (D + β₁) * sigmoid (D - β₂)) +
      (exp (2 * D) * ((1 - sigmoid (D + β₂)) * (1 - sigmoid (D - β₁))) -
        sigmoid (D + β₂) * sigmoid (D - β₁)) =
    (exp D ^ 2 - 1) * (exp D ^ 2 * (exp β₂ - exp β₁) ^ 2 /
      ((1 + exp D * exp β₁) * (exp D + exp β₂) * (1 + exp D * exp β₂) * (exp D + exp β₁))) := by
  have hx := exp_pos D
  have h1 := exp_pos β₁
  have h2 := exp_pos β₂
  rw [show (2 : ℝ) * D = D + D by ring, exp_add]
  simp only [sigmoid_add_eq, sigmoid_sub_eq]
  field_simp
  ring

-- The excess of the two win rates over `1`, term by term.
private lemma win_rates_excess (D β : ℝ) :
    sigmoid (D + β) + sigmoid (D - β) - 1 =
      (exp D ^ 2 - 1) * (exp β / ((1 + exp D * exp β) * (exp D + exp β))) := by
  have hx := exp_pos D
  have h1 := exp_pos β
  simp only [sigmoid_add_eq, sigmoid_sub_eq]
  field_simp
  ring

/-- **If the bias for the first place is $\beta_x$ with probability $\omega(x)$, the same in both
orders, the first answer still wins the consistent verdicts with probability $\sigma(2D)$; but the
mean log-odds $L$ of the two win rates satisfies $0 \le L \le D$ when $D \ge 0$ and $D \le L \le 0$
when $D \le 0$, with $L = D$ exactly when $D = 0$ or all biases of positive probability are equal.**
Let $X$ be a finite set, $\omega : X \to \mathbb{R}$ with $\omega(x) \ge 0$ and
$\sum_x \omega(x) = 1$, $\beta : X \to \mathbb{R}$ and $D$ a real number, and let
$\sigma(x) = 1/(1 + e^{-x})$. With probability $\omega(x)$ the judge has the bias $\beta_x$ for the
first place, and given $x$ the two verdicts are independent, the first answer winning with
probability $\sigma(D + \beta_x)$ when shown first and $\sigma(D - \beta_x)$ when shown second. Let

$$F_1 = \sum_x \omega(x)\, \sigma(D + \beta_x), \qquad
F_2 = \sum_x \omega(x)\, \sigma(D - \beta_x)$$

be the win rates of the first answer in the two orders and
$L = \frac{1}{2}(\log\frac{F_1}{1 - F_1} + \log\frac{F_2}{1 - F_2})$. Then:

1. the probability that the first answer wins both verdicts, divided by the probability that the two
   verdicts agree, is $\sigma(2D)$;
2. if $D \ge 0$, then $0 \le L \le D$;
3. if $D \le 0$, then $D \le L \le 0$;
4. $L = D$ if and only if $D = 0$ or $\beta_x = \beta_y$ for all $x, y$ with $\omega(x) > 0$ and
   $\omega(y) > 0$.

Source: derived here. Background: L. Zheng, W.-L. Chiang, Y. Sheng, S. Zhuang, Z. Wu, Y. Zhuang, Z.
Lin, Z. Li, D. Li, E. P. Xing, H. Zhang, J. E. Gonzalez and I. Stoica, *Judging LLM-as-a-Judge with
MT-Bench and Chatbot Arena*, NeurIPS 2023 (not read; unverified). -/
theorem random_bias {X : Type*} [Fintype X] {ω : X → ℝ} (hω : ∀ x, 0 ≤ ω x)
    (hω1 : ∑ x, ω x = 1) (D : ℝ) (β : X → ℝ) :
    (∑ x, ω x * (sigmoid (D + β x) * sigmoid (D - β x))) /
        (∑ x, ω x * (sigmoid (D + β x) * sigmoid (D - β x) +
          (1 - sigmoid (D + β x)) * (1 - sigmoid (D - β x)))) = sigmoid (2 * D) ∧
    (0 ≤ D → 0 ≤ meanLogOdds (∑ x, ω x * sigmoid (D + β x)) (∑ x, ω x * sigmoid (D - β x)) ∧
      meanLogOdds (∑ x, ω x * sigmoid (D + β x)) (∑ x, ω x * sigmoid (D - β x)) ≤ D) ∧
    (D ≤ 0 → D ≤ meanLogOdds (∑ x, ω x * sigmoid (D + β x)) (∑ x, ω x * sigmoid (D - β x)) ∧
      meanLogOdds (∑ x, ω x * sigmoid (D + β x)) (∑ x, ω x * sigmoid (D - β x)) ≤ 0) ∧
    (meanLogOdds (∑ x, ω x * sigmoid (D + β x)) (∑ x, ω x * sigmoid (D - β x)) = D ↔
      D = 0 ∨ ∀ x y, 0 < ω x → 0 < ω y → β x = β y) := by
  set F₁ := ∑ x, ω x * sigmoid (D + β x) with hF₁
  set F₂ := ∑ x, ω x * sigmoid (D - β x) with hF₂
  -- the win rates lie strictly between `0` and `1`
  have hl₁ : 1 - F₁ = ∑ x, ω x * (1 - sigmoid (D + β x)) := by
    simp only [hF₁, mul_sub, mul_one, sum_sub_distrib, hω1]
  have hl₂ : 1 - F₂ = ∑ x, ω x * (1 - sigmoid (D - β x)) := by
    simp only [hF₂, mul_sub, mul_one, sum_sub_distrib, hω1]
  have p₁ : 0 < F₁ := weighted_pos hω hω1 fun x => sigmoid_pos _
  have p₂ : 0 < F₂ := weighted_pos hω hω1 fun x => sigmoid_pos _
  have q₁ : 0 < 1 - F₁ := by
    rw [hl₁]; exact weighted_pos hω hω1 fun x => sub_pos.2 (sigmoid_lt_one _)
  have q₂ : 0 < 1 - F₂ := by
    rw [hl₂]; exact weighted_pos hω hω1 fun x => sub_pos.2 (sigmoid_lt_one _)
  have hq : 0 < (1 - F₁) * (1 - F₂) := mul_pos q₁ q₂
  -- the mean log-odds as one logarithm
  have hL : meanLogOdds F₁ F₂ = log (F₁ * F₂ / ((1 - F₁) * (1 - F₂))) / 2 := by
    rw [meanLogOdds, ← log_mul (div_pos p₁ q₁).ne' (div_pos p₂ q₂).ne', div_mul_div_comm]
  have hR : 0 < F₁ * F₂ / ((1 - F₁) * (1 - F₂)) := div_pos (mul_pos p₁ p₂) hq
  -- the gap between `e^{2D}` times the losing odds and the winning odds
  set h : X → X → ℝ := fun x y => exp D ^ 2 * (exp (β y) - exp (β x)) ^ 2 /
    ((1 + exp D * exp (β x)) * (exp D + exp (β y)) * (1 + exp D * exp (β y)) *
      (exp D + exp (β x))) with hh
  set T : X → X → ℝ := fun x y => exp (2 * D) * ((1 - sigmoid (D + β x)) *
    (1 - sigmoid (D - β y))) - sigmoid (D + β x) * sigmoid (D - β y) with hT
  have hgap : exp (2 * D) * ((1 - F₁) * (1 - F₂)) - F₁ * F₂ =
      ∑ x, ∑ y, ω x * ω y * T x y := by
    rw [hl₁, hl₂, sum_mul_sum, sum_mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [hT]
    ring
  have hswap : ∑ x, ∑ y, ω x * ω y * T y x = ∑ x, ∑ y, ω x * ω y * T x y := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have hG : exp (2 * D) * ((1 - F₁) * (1 - F₂)) - F₁ * F₂ =
      (exp D ^ 2 - 1) * (∑ x, ∑ y, ω x * ω y * h x y) / 2 := by
    have e : ∑ x, ∑ y, ω x * ω y * (T x y + T y x) =
        (exp D ^ 2 - 1) * ∑ x, ∑ y, ω x * ω y * h x y := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [hT, hh]
      rw [pair_terms]
      ring
    have e2 : ∑ x, ∑ y, ω x * ω y * (T x y + T y x) =
        ∑ x, ∑ y, ω x * ω y * T x y + ∑ x, ∑ y, ω x * ω y * T y x := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [hgap]
    linarith [e, e2, hswap]
  have hGnn : 0 ≤ ∑ x, ∑ y, ω x * ω y * h x y :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hω x) (hω y))
      (by simp only [hh]; positivity)
  -- the excess of the two win rates over `1`
  have hexcess : F₁ + F₂ - 1 = (exp D ^ 2 - 1) * ∑ x, ω x * (exp (β x) /
      ((1 + exp D * exp (β x)) * (exp D + exp (β x)))) := by
    have : F₁ + F₂ - 1 = ∑ x, ω x * (sigmoid (D + β x) + sigmoid (D - β x) - 1) := by
      simp only [hF₁, hF₂, mul_sub, mul_add, mul_one, sum_sub_distrib, sum_add_distrib, hω1]
    rw [this, mul_sum]
    exact sum_congr rfl fun x _ => by rw [win_rates_excess]; ring
  have hEnn : 0 ≤ ∑ x, ω x * (exp (β x) / ((1 + exp D * exp (β x)) * (exp D + exp (β x)))) :=
    sum_nonneg fun x _ => mul_nonneg (hω x) (by positivity)
  -- comparisons of the mean log-odds
  have hupper : meanLogOdds F₁ F₂ ≤ D ↔ F₁ * F₂ ≤ exp (2 * D) * ((1 - F₁) * (1 - F₂)) := by
    rw [hL, div_le_iff₀ two_pos, mul_comm D 2, log_le_iff_le_exp hR, div_le_iff₀ hq]
  have hlower : D ≤ meanLogOdds F₁ F₂ ↔ exp (2 * D) * ((1 - F₁) * (1 - F₂)) ≤ F₁ * F₂ := by
    rw [hL, le_div_iff₀ two_pos, mul_comm D 2, le_log_iff_exp_le hR, le_div_iff₀ hq]
  have hzero : 0 ≤ meanLogOdds F₁ F₂ ↔ 0 ≤ F₁ + F₂ - 1 := by
    rw [hL, le_div_iff₀ two_pos, zero_mul, log_nonneg_iff hR, le_div_iff₀ hq, one_mul]
    constructor <;> intro h <;> nlinarith
  have hzero' : meanLogOdds F₁ F₂ ≤ 0 ↔ F₁ + F₂ - 1 ≤ 0 := by
    rw [hL, div_le_iff₀ two_pos, zero_mul, log_nonpos_iff hR.le, div_le_iff₀ hq, one_mul]
    constructor <;> intro h <;> nlinarith
  have hx := exp_pos D
  have hsq_nonneg : 0 ≤ D → 0 ≤ exp D ^ 2 - 1 := fun hD => by
    have := one_le_exp_iff.2 hD
    nlinarith
  have hsq_nonpos : D ≤ 0 → exp D ^ 2 - 1 ≤ 0 := fun hD => by
    have := exp_le_one_iff.2 hD
    nlinarith
  refine ⟨weighted_consistent hω hω1 D β, fun hD => ⟨?_, ?_⟩, fun hD => ⟨?_, ?_⟩, ?_⟩
  · rw [hzero, hexcess]
    exact mul_nonneg (hsq_nonneg hD) hEnn
  · rw [hupper]
    have := mul_nonneg (hsq_nonneg hD) hGnn
    linarith
  · rw [hlower]
    have := mul_nonpos_of_nonpos_of_nonneg (hsq_nonpos hD) hGnn
    linarith
  · rw [hzero', hexcess]
    exact mul_nonpos_of_nonpos_of_nonneg (hsq_nonpos hD) hEnn
  · -- equality exactly when the gap vanishes
    have heq : meanLogOdds F₁ F₂ = D ↔ F₁ * F₂ = exp (2 * D) * ((1 - F₁) * (1 - F₂)) := by
      rw [le_antisymm_iff, hupper, hlower, ← le_antisymm_iff]
    rw [heq]
    have hiff : F₁ * F₂ = exp (2 * D) * ((1 - F₁) * (1 - F₂)) ↔
        (exp D ^ 2 - 1) * (∑ x, ∑ y, ω x * ω y * h x y) = 0 := by
      constructor <;> intro h' <;> linarith [hG]
    rw [hiff, mul_eq_zero]
    have hD0 : exp D ^ 2 - 1 = 0 ↔ D = 0 := by
      constructor
      · intro h'
        have h1 : exp D = 1 := by nlinarith
        exact exp_eq_one_iff D |>.1 h1
      · intro h'
        rw [h', exp_zero]
        ring
    rw [hD0]
    have hterm : ∀ x y, 0 ≤ ω x * ω y * h x y := fun x y =>
      mul_nonneg (mul_nonneg (hω x) (hω y)) (by simp only [hh]; positivity)
    rw [sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun y _ => hterm x y]
    simp only [mem_univ, true_implies]
    constructor
    · rintro (h' | h')
      · exact Or.inl h'
      · right
        intro x y hx' hy'
        have h0 := (sum_eq_zero_iff_of_nonneg fun y _ => hterm x y).1 (h' x) y (mem_univ y)
        have hpos : 0 < ω x * ω y := mul_pos hx' hy'
        have hh0 : h x y = 0 := by
          rcases mul_eq_zero.1 h0 with h1 | h1
          · exact absurd h1 hpos.ne'
          · exact h1
        simp only [hh, div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
          at hh0
        rcases hh0 with (h1 | h1) | h1
        · exact absurd h1 hx.ne'
        · exact (exp_injective h1).symm
        · exfalso
          have : 0 < (1 + exp D * exp (β x)) * (exp D + exp (β y)) *
              (1 + exp D * exp (β y)) * (exp D + exp (β x)) := by positivity
          exact this.ne' (by
            rcases h1 with ((h2 | h2) | h2) | h2 <;> simp [h2])
    · rintro (h' | h')
      · exact Or.inl h'
      · right
        intro x
        refine sum_eq_zero fun y _ => ?_
        rcases (hω x).lt_or_eq with hx' | hx'
        · rcases (hω y).lt_or_eq with hy' | hy'
          · simp only [hh, h' x y hx' hy', sub_self]
            ring
          · rw [← hy']
            ring
        · rw [← hx']
          ring

/-! ### Several answers -/

/-- **If answers have scores $r_k$ and the bias for the first place in each pair is random but the
same for both directions of the pair, the first answer of a pair wins the consistent verdicts with
the Bradley–Terry probability $e^{2r_k}/(e^{2r_k} + e^{2r_l})$ of the doubled scores.** Let $I$ be a
set of answers with scores $r : I \to \mathbb{R}$, let $X$ be a finite set,
$\omega : X \to \mathbb{R}$ with $\omega(x) \ge 0$ and $\sum_x \omega(x) = 1$, and $b_x(k, l)$ real
biases with $b_x(k, l) = b_x(l, k)$ for all $x, k, l$. With probability $\omega(x)$ the biases are
$b_x$; given $x$, when $k$ is shown first and $l$ second, $k$ wins with probability
$\sigma(r_k - r_l + b_x(k, l))$, when $l$ is shown first, $l$ wins with probability
$\sigma(r_l - r_k + b_x(l, k))$, where $\sigma(x) = 1/(1 + e^{-x})$, and the two verdicts are
independent. Then for all $k, l \in I$ the probability that $k$ wins both verdicts, divided by the
probability that the two verdicts agree, is

$$\frac{e^{2r_k}}{e^{2r_k} + e^{2r_l}}.$$

Source: derived here. Background: L. Zheng, W.-L. Chiang, Y. Sheng, S. Zhuang, Z. Wu, Y. Zhuang, Z.
Lin, Z. Li, D. Li, E. P. Xing, H. Zhang, J. E. Gonzalez and I. Stoica, *Judging LLM-as-a-Judge with
MT-Bench and Chatbot Arena*, NeurIPS 2023 (not read; unverified). -/
theorem consistent_verdicts_scores {ι X : Type*} [Fintype X] {ω : X → ℝ}
    (hω : ∀ x, 0 ≤ ω x) (hω1 : ∑ x, ω x = 1) (r : ι → ℝ) (b : X → ι → ι → ℝ)
    (hb : ∀ x k l, b x k l = b x l k) (k l : ι) :
    (∑ x, ω x * (sigmoid (r k - r l + b x k l) * (1 - sigmoid (r l - r k + b x l k)))) /
      (∑ x, ω x * (sigmoid (r k - r l + b x k l) * (1 - sigmoid (r l - r k + b x l k)) +
        (1 - sigmoid (r k - r l + b x k l)) * sigmoid (r l - r k + b x l k))) =
    bradleyTerry (fun p : Unit × ι => 2 * r p.2) () k l := by
  have e : ∀ x, sigmoid (r l - r k + b x l k) = 1 - sigmoid (r k - r l - b x k l) := by
    intro x
    rw [← sigmoid_neg, hb x l k]
    congr 1
    ring
  simp only [e, sub_sub_cancel]
  have h := weighted_consistent hω hω1 (r k - r l) (fun x => b x k l)
  rw [h, bradleyTerry_eq_sigmoid]
  congr 1
  ring

end Cslib.MachineLearning.ConsistentVerdicts
