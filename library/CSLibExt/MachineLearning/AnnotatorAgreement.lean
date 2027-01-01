/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LanguageModels.AgreementAndAccuracy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# The agreement of two annotators bounds the best accuracy at predicting a fresh annotator

Preference data are labelled by annotators who disagree. Take comparisons $x$ with weights
$m(x) \ge 0$ of sum $1$, and suppose that an annotator prefers the first answer of $x$ with
probability $p(x)$, independently of the other annotators. The label of $x$ then has the law $q_x$
on two labels with $q_x(\mathrm{true}) = p(x)$ and $q_x(\mathrm{false}) = 1 - p(x)$. Two annotators
agree with probability $A = \sum_x m(x) \sum_b q_x(b)^2 = \sum_x m(x) (p(x)^2 + (1 - p(x))^2)$, the
agreement of `AgreementAndAccuracy` for these laws, and the best accuracy of a rule at predicting
the label of a fresh annotator, over all rules, randomized ones included, is
$\mathrm{acc}^* = \sum_x m(x) \max(p(x), 1 - p(x))$, reached by the majority label. These two
numbers bound each other: $1/2 \le A \le \mathrm{acc}^* \le (1 + \sqrt{2A - 1})/2$.

* `labelLaw`, `bestAccuracy`: the law of the label and the best accuracy; the agreement and the
  accuracy of a rule are `agreement` and `accuracy` of `AgreementAndAccuracy`.
* `accuracy_le_bestAccuracy`: no rule beats the best accuracy, and the majority label reaches it.
* `agreement_le_bestAccuracy`: $A \le \mathrm{acc}^*$, from the bound of `agreement_one_question`
  for one question, summed with the weights.
* `agreement_bounds`: $1/2 \le A \le \mathrm{acc}^* \le (1 + \sqrt{2A - 1})/2$.
* `agreement_eq_bestAccuracy_iff`, `bestAccuracy_eq_iff`: the two equality cases, over the
  comparisons of positive weight.

**Reading.** With $70\%$ agreement, the best rule is right at most about $81.6\%$ of the time,
$(1 + \sqrt{0.4})/2$, and at least $70\%$ (tests).

## References

* L. Ouyang et al., *Training language models to follow instructions with human feedback*, NeurIPS,
  2022.
-/

@[expose] public section

namespace Cslib.MachineLearning.AnnotatorAgreement

open Finset Cslib.MachineLearning.LanguageModels.AgreementAndAccuracy
open MathlibExt.InformationTheory.CollisionSeedObstruction

variable {X : Type*} [Fintype X]

/-- **Law of the label of a comparison.** For comparisons $x$ and an annotator who prefers the first
answer of $x$ with probability $p(x)$, the law on the two labels that gives the label true (the
first answer) the probability $p(x)$ and the label false the probability $1 - p(x)$.

Source: introduced here, as notation. -/
noncomputable def labelLaw (p : X → ℝ) (x : X) (b : Bool) : ℝ := if b then p x else 1 - p x

/-- **Best accuracy.** For comparisons $x$ with weights $m(x)$ and annotators who prefer the first
answer with probability $p(x)$, the number $\sum_x m(x) \max(p(x), 1 - p(x))$, the accuracy of the
majority label.

Source: introduced here, as notation. -/
noncomputable def bestAccuracy (m p : X → ℝ) : ℝ := ∑ x, m x * max (p x) (1 - p x)


-- the larger of the two probabilities through the margin
private theorem max_eq_margin (p : ℝ) : max p (1 - p) = (1 + |2 * p - 1|) / 2 := by
  rcases le_total p (1 - p) with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

-- the agreement of one comparison through its margin
private theorem sq_add_sq_eq_margin (p : ℝ) : p ^ 2 + (1 - p) ^ 2 = (1 + (2 * p - 1) ^ 2) / 2 := by
  ring

-- the agreement of two annotators, written out
private theorem agreement_labelLaw (m p : X → ℝ) :
    agreement m (labelLaw p) = ∑ x, m x * (p x ^ 2 + (1 - p x) ^ 2) := by
  simp [agreement, collision, labelLaw]

-- the accuracy of a rule at predicting a fresh annotator, written out
private theorem accuracy_labelLaw (m p : X → ℝ) (f : X → Bool → ℝ) :
    accuracy m f (labelLaw p) = ∑ x, m x * (f x true * p x + f x false * (1 - p x)) := by
  simp [accuracy, labelLaw]

-- with weights of sum one, the best accuracy is `(1 + μ)/2`
private theorem bestAccuracy_eq {m : X → ℝ} (hm1 : ∑ x, m x = 1) (p : X → ℝ) :
    bestAccuracy m p = (1 + ∑ x, m x * |2 * p x - 1|) / 2 := by
  simp only [bestAccuracy, max_eq_margin, mul_div_assoc', mul_add, mul_one, ← sum_div,
    sum_add_distrib, hm1]

-- with weights of sum one, the agreement is `(1 + V)/2`
private theorem agreement_eq {m : X → ℝ} (hm1 : ∑ x, m x = 1) (p : X → ℝ) :
    agreement m (labelLaw p) = (1 + ∑ x, m x * (2 * p x - 1) ^ 2) / 2 := by
  simp only [agreement_labelLaw, sq_add_sq_eq_margin, mul_div_assoc', mul_add, mul_one, ← sum_div,
    sum_add_distrib, hm1]

-- the weighted variance of the absolute margins
private theorem sum_sq_sub {m : X → ℝ} (hm1 : ∑ x, m x = 1) (d : X → ℝ) :
    ∑ x, m x * (|d x| - ∑ y, m y * |d y|) ^ 2 =
      ∑ x, m x * d x ^ 2 - (∑ y, m y * |d y|) ^ 2 := by
  set μ := ∑ y, m y * |d y|
  have h : ∀ x, m x * (|d x| - μ) ^ 2 = m x * d x ^ 2 - 2 * μ * (m x * |d x|) + μ ^ 2 * m x :=
    fun x => by rw [show (|d x| - μ) ^ 2 = |d x| ^ 2 - 2 * μ * |d x| + μ ^ 2 by ring, sq_abs]; ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hm1]
  ring

/-- **For weights $m \ge 0$, no rule, randomized ones included, predicts the label of a fresh
annotator better than the majority label, which reaches the best accuracy.** For comparisons $x$
with weights $m(x) \ge 0$ and annotators who prefer the first answer with probability $p(x)$, every
rule that gives the label $b$ to $x$ with probability $f(x, b) \ge 0$, with
$f(x, \mathrm{true}) + f(x, \mathrm{false}) = 1$, has accuracy
$\sum_x m(x) \sum_b f(x, b)\, q_x(b)$, where $q_x(\mathrm{true}) = p(x)$ and
$q_x(\mathrm{false}) = 1 - p(x)$ is the law of the label of $x$, at most
$\sum_x m(x) \max(p(x), 1 - p(x))$, and the rule that predicts the first answer when $p(x) \ge 1/2$
and the second otherwise reaches it; either label is best at $p(x) = 1/2$.

Source: derived here. -/
theorem accuracy_le_bestAccuracy {m p : X → ℝ} (hm : ∀ x, 0 ≤ m x) :
    (∀ f : X → Bool → ℝ, (∀ x b, 0 ≤ f x b) → (∀ x, f x true + f x false = 1) →
      accuracy m f (labelLaw p) ≤ bestAccuracy m p) ∧
    accuracy m (labelLaw fun x => if 1 / 2 ≤ p x then 1 else 0) (labelLaw p) =
      bestAccuracy m p := by
  constructor
  · intro f hf0 hf1
    rw [accuracy_labelLaw]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hm x)
    have h1 := le_max_left (p x) (1 - p x)
    have h2 := le_max_right (p x) (1 - p x)
    have h3 := hf1 x
    nlinarith [hf0 x true, hf0 x false]
  · rw [accuracy_labelLaw]
    refine sum_congr rfl fun x _ => ?_
    simp only [labelLaw, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring

/-- **For weights $m \ge 0$ and $p(x) \in [0, 1]$, the agreement of two annotators is at most the
best accuracy.** For comparisons $x$ with weights $m(x) \ge 0$ and annotators who prefer the first
answer with probability $p(x) \in [0, 1]$, the agreement $A = \sum_x m(x) \sum_b q_x(b)^2$, where
$q_x(\mathrm{true}) = p(x)$ and $q_x(\mathrm{false}) = 1 - p(x)$ is the law of the label of $x$, is
at most $\sum_x m(x) \max(p(x), 1 - p(x))$. This is the bound $\sum_b q(b)^2 \le \max_b q(b)$ for
one question of the module on agreement and accuracy, applied to the law $q_x$ of each comparison
and summed with the weights.

Source: derived here, from the bound for one question of the agreement and accuracy of language
models. -/
theorem agreement_le_bestAccuracy {m p : X → ℝ} (hm : ∀ x, 0 ≤ m x)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) : agreement m (labelLaw p) ≤ bestAccuracy m p := by
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hm x)
  have h := (agreement_one_question (labelLaw p x)).2.1
    (fun b => by cases b <;> simp [labelLaw, (hp x).1, (hp x).2])
    (by simp [labelLaw])
  have hsup : univ.sup' univ_nonempty (labelLaw p x) = max (p x) (1 - p x) := by
    refine le_antisymm (sup'_le _ _ fun b _ => ?_) (max_le ?_ ?_)
    · cases b
      · exact le_max_right _ _
      · exact le_max_left _ _
    · exact le_sup' (labelLaw p x) (mem_univ true)
    · exact le_sup' (labelLaw p x) (mem_univ false)
  rwa [hsup] at h

/-- **For weights $m(x) \ge 0$ of sum $1$ and annotators who prefer the first answer with
probability $p(x) \in [0, 1]$, independently,
$1/2 \le A \le \mathrm{acc}^* \le (1 + \sqrt{2A - 1})/2$.** For comparisons $x$ of a finite set, the
agreement $A$ of two annotators, which is at least $1/2$ for every such data, and the best accuracy
$\mathrm{acc}^*$ at predicting a fresh annotator, reached by the majority label, satisfy
$A \le \mathrm{acc}^*$, by the previous theorem, and $\mathrm{acc}^* \le (1 + \sqrt{2A - 1})/2$.

Source: derived here. -/
theorem agreement_bounds {m p : X → ℝ} (hm : ∀ x, 0 ≤ m x) (hm1 : ∑ x, m x = 1)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    1 / 2 ≤ agreement m (labelLaw p) ∧ agreement m (labelLaw p) ≤ bestAccuracy m p ∧
      bestAccuracy m p ≤ (1 + √(2 * agreement m (labelLaw p) - 1)) / 2 := by
  refine ⟨?_, agreement_le_bestAccuracy hm hp, ?_⟩
  · rw [agreement_eq hm1]
    have hV : 0 ≤ ∑ x, m x * (2 * p x - 1) ^ 2 :=
      sum_nonneg fun x _ => mul_nonneg (hm x) (sq_nonneg _)
    linarith
  rw [bestAccuracy_eq hm1, agreement_eq hm1]
  · have hμ : 0 ≤ ∑ x, m x * |2 * p x - 1| :=
      sum_nonneg fun x _ => mul_nonneg (hm x) (abs_nonneg _)
    have hcs := sum_sq_sub hm1 (fun x => 2 * p x - 1)
    have hvar : 0 ≤ ∑ x, m x * (|2 * p x - 1| - ∑ y, m y * |2 * p y - 1|) ^ 2 :=
      sum_nonneg fun x _ => mul_nonneg (hm x) (sq_nonneg _)
    have hle : ∑ x, m x * |2 * p x - 1| ≤ √(∑ x, m x * (2 * p x - 1) ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have : 2 * ((1 + ∑ x, m x * (2 * p x - 1) ^ 2) / 2) - 1 = ∑ x, m x * (2 * p x - 1) ^ 2 := by
      ring
    rw [this]
    linarith

/-- **For weights $m \ge 0$ and $p(x) \in [0, 1]$, the agreement equals the best accuracy exactly
when every comparison of positive weight has $p(x) \in \{0, 1/2, 1\}$.** For comparisons $x$ with
weights $m(x) \ge 0$ and annotators who prefer the first answer with probability $p(x) \in [0, 1]$,
$A = \mathrm{acc}^*$ if and only if $p(x)$ is $0$, $1/2$ or $1$ for every $x$ with $m(x) > 0$.

Source: derived here. -/
theorem agreement_eq_bestAccuracy_iff {m p : X → ℝ} (hm : ∀ x, 0 ≤ m x)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    agreement m (labelLaw p) = bestAccuracy m p ↔
      ∀ x, 0 < m x → p x = 0 ∨ p x = 1 / 2 ∨ p x = 1 := by
  -- each term of the best accuracy is at least the term of the agreement
  have hterm : ∀ x, 0 ≤ m x * max (p x) (1 - p x) - m x * (p x ^ 2 + (1 - p x) ^ 2) := fun x => by
    rw [← mul_sub]
    refine mul_nonneg (hm x) ?_
    rw [max_eq_margin, sq_add_sq_eq_margin, ← sq_abs (2 * p x - 1)]
    have hd : |2 * p x - 1| ≤ 1 := abs_le.2 ⟨by linarith [(hp x).1], by linarith [(hp x).2]⟩
    nlinarith [abs_nonneg (2 * p x - 1)]
  have hiff : agreement m (labelLaw p) = bestAccuracy m p ↔
      ∀ x, m x * max (p x) (1 - p x) - m x * (p x ^ 2 + (1 - p x) ^ 2) = 0 := by
    have hsum : agreement m (labelLaw p) = bestAccuracy m p ↔
        ∑ x, (m x * max (p x) (1 - p x) - m x * (p x ^ 2 + (1 - p x) ^ 2)) = 0 := by
      rw [sum_sub_distrib, sub_eq_zero, eq_comm, agreement_labelLaw]
      rfl
    rw [hsum, sum_eq_zero_iff_of_nonneg fun x _ => hterm x]
    simp only [mem_univ, true_implies]
  rw [hiff]
  refine forall_congr' fun x => ?_
  rw [← mul_sub, max_eq_margin, sq_add_sq_eq_margin, ← sq_abs (2 * p x - 1)]
  constructor
  · intro h hmx
    have h' : (1 + |2 * p x - 1|) / 2 - (1 + |2 * p x - 1| ^ 2) / 2 = 0 :=
      (mul_eq_zero.1 h).resolve_left hmx.ne'
    have : |2 * p x - 1| * (1 - |2 * p x - 1|) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h1
    · right; left; rw [abs_eq_zero] at h0; linarith
    · rcases abs_eq (zero_le_one) |>.1 (by linarith : |2 * p x - 1| = 1) with h2 | h2
      · right; right; linarith
      · left; linarith
  · intro h
    rcases (hm x).eq_or_lt with h0 | hmx
    · rw [← h0, zero_mul]
    · rcases h hmx with h1 | h1 | h1 <;> rw [h1] <;> norm_num

/-- **For weights $m \ge 0$ of sum $1$, the best accuracy equals $(1 + \sqrt{2A - 1})/2$ exactly
when all comparisons of positive weight have the same margin $|2p(x) - 1|$.** For comparisons $x$
with weights $m(x) \ge 0$ of sum $1$ and annotators who prefer the first answer with probability
$p(x)$, $\mathrm{acc}^* = (1 + \sqrt{2A - 1})/2$ if and only if there is $c$ with $|2p(x) - 1| = c$
for every comparison $x$ of positive weight: the common margin is over the comparisons of positive
weight only.

Source: derived here. -/
theorem bestAccuracy_eq_iff {m p : X → ℝ} (hm : ∀ x, 0 ≤ m x) (hm1 : ∑ x, m x = 1) :
    bestAccuracy m p = (1 + √(2 * agreement m (labelLaw p) - 1)) / 2 ↔
      ∃ c, ∀ x, 0 < m x → |2 * p x - 1| = c := by
  set d : X → ℝ := fun x => 2 * p x - 1
  set μ := ∑ x, m x * |d x|
  set V := ∑ x, m x * d x ^ 2
  have hμ : 0 ≤ μ := sum_nonneg fun x _ => mul_nonneg (hm x) (abs_nonneg _)
  have hcs := sum_sq_sub hm1 d
  have hvar : ∀ x, 0 ≤ m x * (|d x| - μ) ^ 2 := fun x => mul_nonneg (hm x) (sq_nonneg _)
  have hV : 2 * agreement m (labelLaw p) - 1 = V := by rw [agreement_eq hm1]; ring
  rw [bestAccuracy_eq hm1, hV]
  change (1 + μ) / 2 = (1 + √V) / 2 ↔ _
  constructor
  · intro h
    have hμV : μ = √V := by linarith
    have hsq : μ ^ 2 = V := by
      rw [hμV, Real.sq_sqrt]
      exact sum_nonneg fun x _ => mul_nonneg (hm x) (sq_nonneg _)
    have hzero : ∑ x, m x * (|d x| - μ) ^ 2 = 0 := by rw [hcs]; linarith
    refine ⟨μ, fun x hmx => ?_⟩
    have := (sum_eq_zero_iff_of_nonneg fun x _ => hvar x).1 hzero x (mem_univ x)
    have h2 := (mul_eq_zero.1 this).resolve_left hmx.ne'
    have h3 := (pow_eq_zero_iff two_ne_zero).1 h2
    linarith
  · rintro ⟨c, hc⟩
    have hterm : ∀ x, m x * |d x| = m x * c := fun x => by
      rcases (hm x).eq_or_lt with h0 | hmx
      · rw [← h0, zero_mul, zero_mul]
      · rw [hc x hmx]
    have hμc : μ = c := by simp only [μ, hterm, ← sum_mul, hm1, one_mul]
    have hterm2 : ∀ x, m x * d x ^ 2 = m x * c ^ 2 := fun x => by
      rcases (hm x).eq_or_lt with h0 | hmx
      · rw [← h0, zero_mul, zero_mul]
      · rw [← sq_abs, hc x hmx]
    have hVc : V = c ^ 2 := by simp only [V, hterm2, ← sum_mul, hm1, one_mul]
    rw [hVc, hμc, Real.sqrt_sq (hμc ▸ hμ)]

end Cslib.MachineLearning.AnnotatorAgreement
