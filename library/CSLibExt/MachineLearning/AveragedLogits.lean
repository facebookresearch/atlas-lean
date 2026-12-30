/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Averaging the logits of several models

Several models answer the same question by choosing one answer among finitely many, each through the
softmax of its logits. They are combined by averaging their logits with weights $w_i \ge 0$ of sum
$1$. Is the combination better than its members?

## Results

* `averageLogits_odds`: for any answer $y_0$, when there is at least one other answer, the odds of
  $y_0$ under the averaged logits are at least the weighted geometric mean of its odds under the
  models, so its probability is at least that of the worst model of positive weight; there is
  equality exactly when the models of positive weight have the same law on the other answers given
  that the answer is not $y_0$. No positivity condition is needed, and $y_0$ need not be right.
* `different_mistakes_cancel`: for real $\ell$, two models with logits $(0,0,-\ell)$ and
  $(0,-\ell,0)$, the first answer right and the others wrong, are each right with probability
  $1/(2 + e^{-\ell}) < 1/2$; their equally averaged logits are right with probability $1/(1 + 2
  e^{-\ell/2})$, which is larger for $\ell \ne 0$ and tends to $1$ as $\ell \to \infty$.
* `two_right_answers`: with two right answers and one wrong one, let the models have laws
  $(1-\varepsilon-\delta,\delta,\varepsilon)$ and $(\delta,1-\varepsilon-\delta,\varepsilon)$, where
  $\varepsilon > 0$, $\delta > 0$ and $\varepsilon + \delta < 1$. Each model and their equal mixture
  are right with probability $1-\varepsilon$. Their equally averaged logits are right with
  probability $s/(s+\varepsilon)$, where $s=2\sqrt{\delta(1-\varepsilon-\delta)}$, at most
  $2\sqrt{\delta}/\varepsilon$, which tends to $0$ as $\delta \to 0$ from above for fixed
  $\varepsilon$.

So with one right answer the averaged logits are never worse than the worst model, and they can be
much better than every model when the models make different mistakes; nothing is claimed about the
best model. With two ways of being right, averaging the logits can make the probability of either
right answer arbitrarily small even when each model has a high probability of being right. Here one
right answer means one choice: one string, or answers grouped by their final result before the
logits are averaged. A model of text that is averaged token by token does not average the logits of
whole answers, and averaging the parameters of deep networks is not averaging their logits; neither
is treated. The mixture of the laws, which averages the probabilities, is treated only in the
example of the third theorem.

## Implementation notes

The models are given by their logits `z : ι → Y → ℝ` and the weights by a point `w` of the standard
simplex `Convexity.StdSimplex ℝ ι`; `averageLogits w z` is $\sum_i w_i z_i$, the laws are given by
`Real.softmax`, and `odds p y` is $p(y) / (1 - p(y))$. The first item of `averageLogits_odds` is
Jensen's inequality for the log odds $z(y_0) - \log \sum_{y \ne y_0} e^{z(y)}$, which are concave by
the convexity of weighted log-sum-exp; the equality case is the equality case of the inequality of
the arithmetic and geometric means for the laws on the other answers.

## References

* M. Wortsman and others, *Model Soups: Averaging Weights of Multiple Fine-Tuned Models Improves
  Accuracy without Increasing Inference Time*, ICML 2022 (not read; unverified), on the average of
  the parameters of fine-tuned models, a different combination.
-/

@[expose] public section

namespace Cslib.MachineLearning.AveragedLogits

open Finset Real Filter Topology

variable {ι Y : Type*} [Fintype ι] [Fintype Y]

/-! ### Definitions -/

/-- **Averaged logits of several models.** Let finitely many models have real logits $z_i(y)$ on a
set of answers, and let $w$ be a point of the standard simplex: weights $w_i \ge 0$ with $\sum_i
w_i = 1$. The averaged logits are $\bar z(y) = \sum_i w_i z_i(y)$.

Source: The two-model logit ensemble is studied by M. Wortsman and others, *Model Soups: Averaging
Weights of Multiple Fine-Tuned Models Improves Accuracy without Increasing Inference Time*, ICML
2022 (not read; unverified). -/
noncomputable def averageLogits (w : Convexity.StdSimplex ℝ ι) (z : ι → Y → ℝ) : Y → ℝ :=
  fun y => ∑ i, w.weights i * z i y

/-- **Odds of an answer under a law.** For a real function $p$ on a set of answers and an answer
$y$, the odds of $y$ are $p(y) / (1 - p(y))$, read as $0$ when $p(y) = 1$.

Source: introduced here as notation. -/
noncomputable def odds (p : Y → ℝ) (y : Y) : ℝ :=
  p y / (1 - p y)

/-! ### Helpers -/

section Helpers

private lemma sum_exp_pos' (z : Y → ℝ) (y₀ : Y) : 0 < ∑ y, exp (z y) :=
  sum_pos (fun _ _ => exp_pos _) ⟨y₀, mem_univ _⟩

variable [DecidableEq Y]

-- The sum of `exp z` over the answers other than `y₀`.
private noncomputable def otherMass (z : Y → ℝ) (y₀ : Y) : ℝ :=
  ∑ y ∈ univ.erase y₀, exp (z y)

private lemma otherMass_pos (z : Y → ℝ) {y₀ y : Y} (hy : y ≠ y₀) : 0 < otherMass z y₀ :=
  sum_pos (fun _ _ => exp_pos _) ⟨y, mem_erase.2 ⟨hy, mem_univ y⟩⟩

private lemma one_sub_softmax (z : Y → ℝ) (y₀ : Y) :
    1 - softmax z y₀ = otherMass z y₀ / ∑ y, exp (z y) := by
  have hT := sum_exp_pos' z y₀
  rw [softmax, eq_div_iff hT.ne', sub_mul, div_mul_cancel₀ _ hT.ne', one_mul, otherMass,
    ← add_sum_erase _ _ (mem_univ y₀)]
  ring

-- The odds of `y₀` and the law on the other answers, given that the answer is not `y₀`.
private lemma odds_softmax (z : Y → ℝ) (y₀ : Y) :
    odds (softmax z) y₀ = exp (z y₀) / otherMass z y₀ := by
  rw [odds, one_sub_softmax, softmax, div_div_div_cancel_right₀ (sum_exp_pos' z y₀).ne']

private lemma softmax_div_one_sub (z : Y → ℝ) (y₀ y : Y) :
    softmax z y / (1 - softmax z y₀) = exp (z y) / otherMass z y₀ := by
  rw [one_sub_softmax, softmax, div_div_div_cancel_right₀ (sum_exp_pos' z y₀).ne']

private lemma otherMass_eq (z : Y → ℝ) (y₀ : Y) :
    otherMass z y₀ = ∑ y, (if y = y₀ then (0 : ℝ) else 1) * exp (z y) := by
  rw [← add_sum_erase _ _ (mem_univ y₀), otherMass]
  simp only [↓reduceIte, zero_mul, zero_add]
  refine sum_congr rfl fun y hy => ?_
  simp [ne_of_mem_erase hy]

end Helpers

/-! ### The theorems -/

/-- **Averaging the logits of several models with nonnegative weights of sum $1$ keeps the odds of
an answer, when there is another answer, at least at their weighted geometric mean, and its
probability at least at that of the worst model of positive weight.** The softmax of logits $z$ on a
finite set of answers is the law $\pi(y) = e^{z(y)} / \sum_{y'} e^{z(y')}$, and the odds of an
answer $y$ under a law $\pi$ are $\pi(y) / (1 - \pi(y))$. Finitely many models have the logits $z_i$
and the laws $\pi_i$, their softmaxes, on a finite set of answers, and $w_i \ge 0$ are weights with
$\sum_i w_i = 1$. Let $\bar\pi$ be the softmax of the averaged logits $\bar z = \sum_i w_i z_i$. Let
$y_0$ be any answer, for instance the right one, and suppose that there is at least one other
answer. Then:

1. $\prod_i (\pi_i(y_0) / (1 - \pi_i(y_0)))^{w_i} \le \bar\pi(y_0) / (1 - \bar\pi(y_0))$;
2. some model of positive weight has $\pi_i(y_0) \le \bar\pi(y_0)$;
3. there is equality in the first item exactly when all the models of positive weight have the same
   law on the other answers given that the answer is not $y_0$, that is, the same
   $\pi_i(y) / (1 - \pi_i(y_0))$ for every $y \ne y_0$.

Source: derived here. A different combination of models, the average of the parameters of fine-tuned
models, is the subject of M. Wortsman and others, *Model Soups: Averaging Weights of Multiple
Fine-Tuned Models Improves Accuracy without Increasing Inference Time*, ICML 2022 (not read;
unverified). -/
theorem averageLogits_odds (w : Convexity.StdSimplex ℝ ι) (z : ι → Y → ℝ)
    (y₀ : Y) (hy : ∃ y, y ≠ y₀) :
    ∏ i, odds (softmax (z i)) y₀ ^ w.weights i ≤ odds (softmax (averageLogits w z)) y₀ ∧
    (∃ i, w.weights i ≠ 0 ∧ softmax (z i) y₀ ≤ softmax (averageLogits w z) y₀) ∧
    (∏ i, odds (softmax (z i)) y₀ ^ w.weights i = odds (softmax (averageLogits w z)) y₀ ↔
      ∀ i j, w.weights i ≠ 0 → w.weights j ≠ 0 → ∀ y, y ≠ y₀ →
        softmax (z i) y / (1 - softmax (z i) y₀) = softmax (z j) y / (1 - softmax (z j) y₀)) := by
  classical
  obtain ⟨y₁, hy₁⟩ := hy
  set zb := averageLogits w z with hzb
  have hw0 : ∀ i, 0 ≤ w.weights i := fun i => w.weights_nonneg i
  have hw1 : ∑ i, w.weights i = 1 := w.total_of_fintype
  have hS : ∀ v : Y → ℝ, 0 < otherMass v y₀ := fun v => otherMass_pos v hy₁
  have hodds : ∀ v : Y → ℝ, odds (softmax v) y₀ = exp (v y₀ - log (otherMass v y₀)) :=
    fun v => by rw [odds_softmax, exp_sub, exp_log (hS v)]
  have hodds_pos : ∀ v : Y → ℝ, 0 < odds (softmax v) y₀ := fun v => by
    rw [hodds]; exact exp_pos _
  -- the log odds are concave
  have hconc : ConcaveOn ℝ Set.univ fun v : Y → ℝ => v y₀ - log (otherMass v y₀) := by
    have hcv := convexOn_log_sum_mul_exp (h := fun y => if y = y₀ then (0 : ℝ) else 1)
      (fun y => by split_ifs <;> norm_num)
      (sum_pos' (fun y _ => by split_ifs <;> norm_num) ⟨y₁, mem_univ _, by simp [hy₁]⟩)
    have hlin : ConcaveOn ℝ Set.univ fun v : Y → ℝ => v y₀ :=
      (LinearMap.proj y₀ : (Y → ℝ) →ₗ[ℝ] ℝ).concaveOn convex_univ
    have h := hlin.sub hcv
    refine h.congr fun v _ => ?_
    simp only [Pi.sub_apply, otherMass_eq]
  have hjensen := hconc.le_map_sum (t := univ) (w := fun i => w.weights i) (p := z)
    (fun i _ => hw0 i) hw1 (fun i _ => Set.mem_univ _)
  have hsum_smul : ∑ i, w.weights i • z i = zb := by
    funext y
    simp [hzb, averageLogits, Finset.sum_apply]
  rw [hsum_smul] at hjensen
  have hprod : ∏ i, odds (softmax (z i)) y₀ ^ w.weights i =
      exp (∑ i, w.weights i * (z i y₀ - log (otherMass (z i) y₀))) := by
    rw [exp_sum]
    refine prod_congr rfl fun i _ => ?_
    rw [hodds, ← exp_mul, mul_comm]
  have h1 : ∏ i, odds (softmax (z i)) y₀ ^ w.weights i ≤ odds (softmax zb) y₀ := by
    rw [hprod, hodds]
    exact exp_le_exp.2 (by simpa [smul_eq_mul] using hjensen)
  -- the worst model of positive weight
  have hset : (univ.filter fun i => w.weights i ≠ 0).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    have : ∑ i, w.weights i = 0 := sum_eq_zero fun i _ => not_not.1 (h (mem_univ i))
    linarith
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image _ (fun i => odds (softmax (z i)) y₀) hset
  have hi₀' : w.weights i₀ ≠ 0 := (mem_filter.1 hi₀).2
  have h2 : odds (softmax (z i₀)) y₀ ≤ ∏ i, odds (softmax (z i)) y₀ ^ w.weights i := by
    calc odds (softmax (z i₀)) y₀ = odds (softmax (z i₀)) y₀ ^ (∑ i, w.weights i) := by
          rw [hw1, rpow_one]
      _ = ∏ i, odds (softmax (z i₀)) y₀ ^ w.weights i := rpow_sum_of_pos (hodds_pos _) _ _
      _ ≤ _ := prod_le_prod₀ (fun i _ => (rpow_pos_of_pos (hodds_pos _) _).le) fun i _ => by
          by_cases hi : w.weights i = 0
          · rw [hi, rpow_zero, rpow_zero]
          · exact rpow_le_rpow (hodds_pos _).le (hmin i (mem_filter.2 ⟨mem_univ i, hi⟩)) (hw0 i)
  have hlt1 : ∀ v : Y → ℝ, softmax v y₀ < 1 := fun v => by
    have h := one_sub_softmax v y₀
    have : 0 < otherMass v y₀ / ∑ y, exp (v y) := div_pos (hS v) (sum_exp_pos' v y₀)
    linarith
  -- the equality case
  set S := fun i => otherMass (z i) y₀ with hSdef
  set q := fun i y => exp (z i y) / S i with hq
  have hq_pos : ∀ i y, 0 < q i y := fun i y => div_pos (exp_pos _) (hS _)
  set G := fun y => ∏ i, q i y ^ w.weights i with hG
  set A := fun y => ∑ i, w.weights i * q i y with hA
  have hGA : ∀ y, G y ≤ A y := fun y =>
    geom_mean_le_arith_mean_weighted univ _ _ (fun i _ => hw0 i) hw1
      (fun i _ => (hq_pos i y).le)
  have hAsum : ∑ y ∈ univ.erase y₀, A y = 1 := by
    have hqsum : ∀ i, ∑ y ∈ univ.erase y₀, q i y = 1 := fun i => by
      simp only [hq, hSdef]
      rw [← sum_div]
      exact div_self (hS _).ne'
    simp only [hA]
    rw [sum_comm]
    simp_rw [← mul_sum, hqsum, mul_one, hw1]
  set P := ∏ i, S i ^ w.weights i with hP
  have hP_pos : 0 < P := prod_pos fun i _ => rpow_pos_of_pos (hS _) _
  have hexp : ∀ y, exp (zb y) = G y * P := fun y => by
    rw [hzb, averageLogits, exp_sum, hG, hP, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← mul_rpow (hq_pos i y).le (hS _).le, mul_comm (w.weights i), exp_mul]
    congr 1
    change exp (z i y) = exp (z i y) / otherMass (z i) y₀ * otherMass (z i) y₀
    rw [div_mul_cancel₀ _ (hS _).ne']
  have hGsum_pos : 0 < ∑ y ∈ univ.erase y₀, G y :=
    sum_pos (fun y _ => prod_pos fun i _ => rpow_pos_of_pos (hq_pos i y) _)
      ⟨y₁, mem_erase.2 ⟨hy₁, mem_univ _⟩⟩
  have hlhs : ∏ i, odds (softmax (z i)) y₀ ^ w.weights i = G y₀ :=
    prod_congr rfl fun i _ => by rw [odds_softmax]
  have hkey : ∏ i, odds (softmax (z i)) y₀ ^ w.weights i =
      odds (softmax zb) y₀ * ∑ y ∈ univ.erase y₀, G y := by
    have hSb : otherMass zb y₀ = (∑ y ∈ univ.erase y₀, G y) * P := by
      rw [otherMass, sum_mul]
      exact sum_congr rfl fun y _ => hexp y
    rw [hlhs, odds_softmax, hSb, hexp y₀]
    field_simp
  refine ⟨h1, ⟨i₀, hi₀', ?_⟩, ?_⟩
  · have h := h2.trans h1
    have ha := hlt1 (z i₀)
    have hb := hlt1 zb
    rw [odds, odds, div_le_div_iff₀ (by linarith) (by linarith)] at h
    nlinarith
  · rw [hkey]
    have hob := hodds_pos zb
    constructor
    · intro h
      have hG1 : ∑ y ∈ univ.erase y₀, G y = 1 :=
        mul_left_cancel₀ hob.ne' (h.trans (mul_one _).symm)
      have heq := (sum_eq_sum_iff_of_le fun y _ => hGA y).1 (hG1.trans hAsum.symm)
      intro i j hi hj y hy
      have hy' : y ∈ univ.erase y₀ := mem_erase.2 ⟨hy, mem_univ y⟩
      have hamgm := (geom_mean_eq_arith_mean_weighted_iff_of_nonneg' univ (fun i => w.weights i)
        (fun i => q i y) (fun i _ => hw0 i) hw1 (fun i _ => (hq_pos i y).le)).1 (heq y hy')
      rw [softmax_div_one_sub, softmax_div_one_sub]
      exact (hamgm i (mem_univ i) hi).trans (hamgm j (mem_univ j) hj).symm
    · intro h
      have hall : ∀ y ∈ univ.erase y₀, G y = A y := fun y hy => by
        have hy0 := ne_of_mem_erase hy
        refine (geom_mean_eq_arith_mean_weighted_iff_of_nonneg' univ (fun i => w.weights i)
          (fun i => q i y) (fun i _ => hw0 i) hw1 (fun i _ => (hq_pos i y).le)).2
            fun j _ hj => ?_
        have e : ∀ i, w.weights i * q i y = w.weights i * q j y := fun i => by
          by_cases hi : w.weights i = 0
          · simp [hi]
          · have := h i j hi hj y hy0
            rw [softmax_div_one_sub, softmax_div_one_sub] at this
            rw [show q i y = q j y from this]
        change q j y = ∑ i, w.weights i * q i y
        rw [sum_congr rfl fun i _ => e i, ← sum_mul, hw1, one_mul]
      rw [sum_congr rfl hall, hAsum, mul_one]

-- The averaged logits of the second example: the right answer has probability
-- `1 / (1 + 2 exp (-(ℓ / 2)))`.
private lemma softmax_average_mistakes (ℓ : ℝ) :
    softmax (fun y => (![0, 0, -ℓ] y + ![0, -ℓ, 0] y) / 2) 0 = 1 / (1 + 2 * exp (-(ℓ / 2))) := by
  rw [softmax, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, add_zero, zero_add, zero_div, exp_zero]
  have e : exp (-ℓ / 2) = exp (-(ℓ / 2)) := by rw [neg_div]
  rw [e]
  have := exp_pos (-(ℓ / 2))
  field_simp
  ring

-- The models of the second example: the right answer has probability `1 / (2 + exp (-ℓ))`.
private lemma softmax_mistake (ℓ : ℝ) : softmax ![0, 0, -ℓ] 0 = 1 / (2 + exp (-ℓ)) := by
  rw [softmax, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, exp_zero]
  ring

/-- **Two models on three answers can each be right with probability less than $1/2$ while the
probability of being right under their equally averaged logits tends to $1$ as a real parameter
$\ell$ tends to infinity.** The softmax of logits $z$ on a finite set of answers is the law
$\pi(y) = e^{z(y)} / \sum_{y'} e^{z(y')}$. Three answers are given, the first one right. The first
model has the logits $(0, 0, -\ell)$ and the second the logits $(0, -\ell, 0)$, for a real $\ell$:
their probabilities on the two wrong answers are interchanged, and differ when $\ell \ne 0$. Their
logits are averaged with the weights $1/2$ and $1/2$, to $(0, -\ell/2, -\ell/2)$. Then:

1. each model is right with probability $1/(2 + e^{-\ell})$;
2. this probability is less than $1/2$;
3. the averaged logits are right with probability $1/(1 + 2 e^{-\ell/2})$;
4. if $\ell \ne 0$, the averaged logits are right more often than each model;
5. as $\ell \to \infty$, the probability that the averaged logits are right tends to $1$.

Source: derived here. A different combination of models, the average of the parameters of fine-tuned
models, is the subject of M. Wortsman and others, *Model Soups: Averaging Weights of Multiple
Fine-Tuned Models Improves Accuracy without Increasing Inference Time*, ICML 2022 (not read;
unverified). -/
theorem different_mistakes_cancel (ℓ : ℝ) :
    softmax ![0, 0, -ℓ] 0 = 1 / (2 + exp (-ℓ)) ∧ softmax ![0, -ℓ, 0] 0 = 1 / (2 + exp (-ℓ)) ∧
    softmax ![0, 0, -ℓ] 0 < 1 / 2 ∧
    softmax (fun y => (![0, 0, -ℓ] y + ![0, -ℓ, 0] y) / 2) 0 = 1 / (1 + 2 * exp (-(ℓ / 2))) ∧
    (ℓ ≠ 0 →
      softmax ![0, 0, -ℓ] 0 < softmax (fun y => (![0, 0, -ℓ] y + ![0, -ℓ, 0] y) / 2) 0) ∧
    Tendsto (fun l : ℝ => softmax (fun y => (![0, 0, -l] y + ![0, -l, 0] y) / 2) 0) atTop
      (𝓝 1) := by
  have h2 : softmax ![0, -ℓ, 0] 0 = 1 / (2 + exp (-ℓ)) := by
    rw [softmax, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, exp_zero]
    ring
  have he := exp_pos (-ℓ)
  refine ⟨softmax_mistake ℓ, h2, ?_, softmax_average_mistakes ℓ, fun hℓ => ?_, ?_⟩
  · rw [softmax_mistake, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · rw [softmax_mistake, softmax_average_mistakes]
    have ha := exp_pos (-(ℓ / 2))
    have hsq : exp (-ℓ) = exp (-(ℓ / 2)) ^ 2 := by
      rw [sq, ← exp_add]; ring_nf
    have hne : exp (-(ℓ / 2)) ≠ 1 := by
      intro h
      have := exp_eq_one_iff (-(ℓ / 2)) |>.1 h
      exact hℓ (by linarith)
    rw [div_lt_div_iff₀ (by linarith) (by linarith), hsq]
    have : 0 < (exp (-(ℓ / 2)) - 1) ^ 2 := by
      have := sub_ne_zero.2 hne
      positivity
    nlinarith
  · have h : Tendsto (fun l : ℝ => exp (-(l / 2))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)
    have hlim : Tendsto (fun l : ℝ => 1 / (1 + 2 * exp (-(l / 2)))) atTop
        (𝓝 (1 / (1 + 2 * 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (h.const_mul 2)) (by norm_num)
    rw [mul_zero, add_zero, div_one] at hlim
    exact hlim.congr fun l => (softmax_average_mistakes l).symm

-- `exp ((log a + log b) / 2) = √(a b)` for positive `a` and `b`.
private lemma exp_half_log_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    exp ((log a + log b) / 2) = √(a * b) := by
  rw [← log_mul ha.ne' hb.ne', sqrt_eq_rpow, rpow_def_of_pos (mul_pos ha hb)]
  congr 1
  ring

-- A law with positive masses is the softmax of their logarithms.
private lemma softmax_log {p : Fin 3 → ℝ} (hp : ∀ y, 0 < p y) (h1 : ∑ y, p y = 1) :
    softmax (fun y => log (p y)) = p := by
  funext y
  rw [softmax]
  simp only [exp_log (hp _)]
  rw [h1, div_one]

-- The averaged logits of the third example: the two right answers together have probability
-- `s / (s + ε)` with `s = 2 √(δ (1 - ε - δ))`.
private lemma softmax_average_two_right {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hεδ : ε + δ < 1) :
    softmax (fun y => (log (![1 - ε - δ, δ, ε] y) + log (![δ, 1 - ε - δ, ε] y)) / 2) 0 +
      softmax (fun y => (log (![1 - ε - δ, δ, ε] y) + log (![δ, 1 - ε - δ, ε] y)) / 2) 1 =
    2 * √(δ * (1 - ε - δ)) / (2 * √(δ * (1 - ε - δ)) + ε) := by
  have ha : 0 < 1 - ε - δ := by linarith
  simp only [softmax, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [exp_half_log_add ha hδ, exp_half_log_add hδ ha, exp_half_log_add hε hε,
    sqrt_mul_self hε.le, mul_comm (1 - ε - δ) δ, ← add_div]
  ring_nf

/-- **For fixed $0 < \varepsilon < 1$ and $0 < \delta < 1 - \varepsilon$, two models on two right
answers and one wrong answer can each be right with probability $1 - \varepsilon$ while their
equally averaged logits are right with probability at most $2\sqrt{\delta}/\varepsilon$, which tends
to $0$ as $\delta \to 0$ from above.** The softmax of logits $z$ on a finite set of answers is the
law $\pi(y) = e^{z(y)} / \sum_{y'} e^{z(y')}$. Three answers are given: the first two are right and
the third is wrong. For $\varepsilon > 0$, $\delta > 0$ and $\varepsilon + \delta < 1$, the first
model has the law $p_1 = (1 - \varepsilon - \delta, \delta, \varepsilon)$ and the second the law
$p_2 = (\delta, 1 - \varepsilon - \delta, \varepsilon)$, with the logits $\log p_1$ and $\log p_2$,
and their logits are averaged with the weights $1/2$ and $1/2$. Let $s = 2 \sqrt{\delta (1 -
\varepsilon - \delta)}$. Then:

1. the softmax of the logits of each model is its law;
2. each model is right with probability $1 - \varepsilon$;
3. the mixture $(p_1 + p_2)/2$ of the two laws is right with probability $1 - \varepsilon$;
4. the averaged logits are right with probability $s / (s + \varepsilon)$;
5. this probability is at most $2 \sqrt{\delta} / \varepsilon$;
6. for the fixed $\varepsilon$, this probability tends to $0$ as $\delta \to 0$ from above.

Source: derived here. A different combination of models, the average of the parameters of fine-tuned
models, is the subject of M. Wortsman and others, *Model Soups: Averaging Weights of Multiple
Fine-Tuned Models Improves Accuracy without Increasing Inference Time*, ICML 2022 (not read;
unverified). -/
theorem two_right_answers {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hεδ : ε + δ < 1) :
    let p₁ : Fin 3 → ℝ := ![1 - ε - δ, δ, ε]
    let p₂ : Fin 3 → ℝ := ![δ, 1 - ε - δ, ε]
    let z : Fin 3 → ℝ := fun y => (log (p₁ y) + log (p₂ y)) / 2
    softmax (fun y => log (p₁ y)) = p₁ ∧ softmax (fun y => log (p₂ y)) = p₂ ∧
    p₁ 0 + p₁ 1 = 1 - ε ∧ p₂ 0 + p₂ 1 = 1 - ε ∧
    (p₁ 0 + p₂ 0) / 2 + (p₁ 1 + p₂ 1) / 2 = 1 - ε ∧
    softmax z 0 + softmax z 1 = 2 * √(δ * (1 - ε - δ)) / (2 * √(δ * (1 - ε - δ)) + ε) ∧
    softmax z 0 + softmax z 1 ≤ 2 * √δ / ε ∧
    Tendsto (fun d : ℝ => softmax (fun y => (log (![1 - ε - d, d, ε] y) +
        log (![d, 1 - ε - d, ε] y)) / 2) 0 + softmax (fun y => (log (![1 - ε - d, d, ε] y) +
        log (![d, 1 - ε - d, ε] y)) / 2) 1) (𝓝[>] 0) (𝓝 0) := by
  intro p₁ p₂ z
  have ha : 0 < 1 - ε - δ := by linarith
  have hp₁ : ∀ y, 0 < p₁ y := fun y => by fin_cases y <;> simp [p₁, ha, hδ, hε]
  have hp₂ : ∀ y, 0 < p₂ y := fun y => by fin_cases y <;> simp [p₂, ha, hδ, hε]
  have hs₁ : ∑ y, p₁ y = 1 := by simp [p₁, Fin.sum_univ_three]
  have hs₂ : ∑ y, p₂ y = 1 := by simp [p₂, Fin.sum_univ_three]
  -- the bound for every admissible `d`
  have hbound : ∀ d : ℝ, 0 < d → ε + d < 1 →
      2 * √(d * (1 - ε - d)) / (2 * √(d * (1 - ε - d)) + ε) ≤ 2 * √d / ε := by
    intro d hd hεd
    have hr : 0 ≤ √(d * (1 - ε - d)) := sqrt_nonneg _
    calc 2 * √(d * (1 - ε - d)) / (2 * √(d * (1 - ε - d)) + ε)
        ≤ 2 * √(d * (1 - ε - d)) / ε :=
          div_le_div_of_nonneg_left (by positivity) hε (by linarith)
      _ ≤ 2 * √d / ε := by
          refine div_le_div_of_nonneg_right ?_ hε.le
          have : √(d * (1 - ε - d)) ≤ √d :=
            sqrt_le_sqrt (by nlinarith)
          linarith
  refine ⟨softmax_log hp₁ hs₁, softmax_log hp₂ hs₂, by simp [p₁], by simp [p₂], ?_,
    softmax_average_two_right hε hδ hεδ, ?_, ?_⟩
  · simp [p₁, p₂]
  · rw [softmax_average_two_right hε hδ hεδ]
    exact hbound δ hδ hεδ
  · have hε1 : 0 < 1 - ε := by linarith
    have hup : Tendsto (fun d : ℝ => 2 * √d / ε) (𝓝[>] 0) (𝓝 0) := by
      have h := ((continuous_sqrt.tendsto 0).const_mul 2).div_const ε
      rw [sqrt_zero, mul_zero, zero_div] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hε1] with d hd
      rw [softmax_average_two_right hε hd.1 (by linarith [hd.2])]
      positivity
    · filter_upwards [Ioo_mem_nhdsGT hε1] with d hd
      rw [softmax_average_two_right hε hd.1 (by linarith [hd.2])]
      exact hbound d hd.1 (by linarith [hd.2])

end Cslib.MachineLearning.AveragedLogits
