/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Asking an expensive judge only when the cheap judges disagree

A cheap judge is right $70\,\%$ of the time, an expensive one $90\,\%$. If the expensive judge is
asked only when some cheap judges disagree, what is lost, and how often is it asked?

**Setting.** A question has a right and a wrong answer. Cheap judges $1, \dots, k$ give verdicts
with a joint law $q$; an expensive judge is right with probability $a$ whatever the cheap verdicts.
The rule keeps the verdict of the cheap judges when they all agree, and asks the expensive judge
otherwise. $R$ and $W$ are the probabilities that the cheap judges are all right and all wrong.

* `ruleVerdict`: the verdict of the rule, from the cheap verdicts and the expensive one.
* `ruleRight`: the probability that the rule is right, a sum over the verdicts of all judges.
* `askRate`: the probability that the cheap judges disagree, so that the expensive judge is asked.
* `allRight` and `allWrong`: the probabilities $R$ and $W$ that the cheap judges are all right and
  all wrong.
* `indepLaw`: the law of independent cheap judges, judge $i$ right with probability $p_i$.
* `ruleRight_eq`: for $k \ge 1$ the rule is right with probability $R + (1 - R - W)a$ and asks the
  expensive judge with probability $1 - R - W$, for any joint law of the cheap verdicts; for
  independent judges $R = \prod_i p_i$ and $W = \prod_i (1 - p_i)$.
* `ruleRight_gt_iff`: for $k \ge 1$ independent cheap judges and probabilities $0 < p_i < 1$ and
  $0 < a < 1$, the rule beats the expensive judge exactly when the sum of the log-odds of the cheap
  judges exceeds its log-odds, and ties exactly at equality.
* `equal_judges_needed`: with $k \ge 1$ independent equal cheap judges right with probability
  $1/2 < p < 1$ and an expensive judge right with probability $0 < a < 1$, the rule is at least as
  good as the expensive judge exactly when
  $k \ge \log\frac{a}{1 - a} \big/ \log\frac{p}{1 - p}$; for $0 \le p \le 1/2 < a \le 1$ no number
  is enough.

**Reading.** A unanimous verdict of $k \ge 1$ independent cheap judges, each right with a
probability strictly between $0$ and $1$, is worth one judge whose log-odds are the sum of theirs.
Three cheap judges at $7/10$ and an expensive judge at $9/10$ give $91/100$, asking the expensive
judge on $63/100$ of the questions; two cheap judges give $217/250 = 0.868$, asking on $21/50$. The
comparison assumes that the expensive judge is as good on the questions where the cheap judges
disagree as elsewhere, while these may be the hard ones: if it is right only $8/10$ of the time
there, three cheap judges give $847/1000 < 9/10$. The cost enters through the share $1 - R - W$ of
the questions on which the expensive judge is asked.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.AskWhenTheyDisagree

open Finset Real
open MathlibExt.Probability.RandomBernoulliMatrices (wWeight)

variable {k : ℕ}

/-- **The verdict of the rule that asks the expensive judge only when the cheap judges disagree.** A
question has a right and a wrong answer. Each of $k$ cheap judges gives a verdict, right or wrong,
and $v = (v_1, \dots, v_k)$ is the tuple of these verdicts; an expensive judge gives a verdict $e$.
The rule keeps the verdict of the cheap judges when they all agree, and otherwise asks the expensive
judge: its verdict is right if all $v_i$ are right, wrong if all $v_i$ are wrong, and $e$ otherwise.
For $k = 0$ the cheap judges agree vacuously and the verdict is right.

Source: introduced here. -/
def ruleVerdict (v : Fin k → Bool) (e : Bool) : Bool :=
  if ∀ i, v i = true then true else if ∀ i, v i = false then false else e

/-- **The weight of the right verdicts of the rule.** A question has a right and a wrong answer.
Each of $k$ cheap judges gives a verdict, right or wrong, and $v = (v_1, \dots, v_k)$ is the tuple
of these verdicts; an expensive judge gives a verdict $e$. The rule keeps the verdict of the cheap
judges when they all agree, and otherwise asks the expensive judge: its verdict is right if all
$v_i$ are right, wrong if all $v_i$ are wrong, and $e$ otherwise. For real weights $q(v)$ of the
tuples of cheap verdicts and a real number $a$, this is the weighted sum
$\sum_v \sum_e q(v)\,w_a(e)\,[\text{the rule is right}]$, where $w_a(e)$ is $a$ for a right $e$ and
$1 - a$ for a wrong one. When $q$ is a law ($q \ge 0$ and $\sum_v q(v) = 1$) and $0 \le a \le 1$, it
is the probability that the rule is right when the expensive judge is right with probability $a$
whatever the cheap verdicts.

Source: introduced here. -/
noncomputable def ruleRight (q : (Fin k → Bool) → ℝ) (a : ℝ) : ℝ :=
  ∑ v, ∑ e : Bool, q v * (if e then a else 1 - a) * (if ruleVerdict v e then 1 else 0)

/-- **The weight of the cases in which the expensive judge is asked.** For $k$ cheap judges with
real weights $q(v)$ of the tuples $v$ of their verdicts, right or wrong, this is the sum of $q(v)$
over the tuples that are neither all right nor all wrong. For a law $q$ it is the probability that
the cheap judges disagree.

Source: introduced here. -/
noncomputable def askRate (q : (Fin k → Bool) → ℝ) : ℝ :=
  ∑ v, q v * (if (∀ i, v i = true) ∨ (∀ i, v i = false) then 0 else 1)

/-- **The weight of the cases in which all cheap judges are right.** For $k$ cheap judges with real
weights $q(v)$ of the tuples $v$ of their verdicts, right or wrong, $R$ is the sum of $q(v)$ over
the tuples in which every verdict is right.

Source: introduced here. -/
noncomputable def allRight (q : (Fin k → Bool) → ℝ) : ℝ :=
  ∑ v, q v * (if ∀ i, v i = true then 1 else 0)

/-- **The weight of the cases in which all cheap judges are wrong.** For $k$ cheap judges with real
weights $q(v)$ of the tuples $v$ of their verdicts, right or wrong, $W$ is the sum of $q(v)$ over
the tuples in which every verdict is wrong.

Source: introduced here. -/
noncomputable def allWrong (q : (Fin k → Bool) → ℝ) : ℝ :=
  ∑ v, q v * (if ∀ i, v i = false then 1 else 0)

/-- **The law of independent cheap judges.** For real numbers $p_1, \dots, p_k$, the tuple $v$ of
verdicts of $k$ cheap judges gets the weight $\prod_i w_i(v_i)$, where $w_i(v_i)$ is $p_i$ for a
right verdict and $1 - p_i$ for a wrong one. For $0 \le p_i \le 1$ this is the law of independent
judges, judge $i$ right with probability $p_i$.

Source: notation for the product weight `RandomBernoulliMatrices.wWeight`. -/
noncomputable abbrev indepLaw (p : Fin k → ℝ) (v : Fin k → Bool) : ℝ :=
  wWeight p v

-- With at least one cheap judge, the verdicts cannot be all right and all wrong.
private theorem not_all_both (hk : 1 ≤ k) (v : Fin k → Bool) :
    ¬ ((∀ i, v i = true) ∧ (∀ i, v i = false)) := by
  rintro ⟨h1, h2⟩
  have := (h1 ⟨0, hk⟩).symm.trans (h2 ⟨0, hk⟩)
  simp at this

-- The rule for one tuple of cheap verdicts.
private theorem rule_term (hk : 1 ≤ k) (q : (Fin k → Bool) → ℝ) (a : ℝ) (v : Fin k → Bool) :
    ∑ e : Bool, q v * (if e then a else 1 - a) * (if ruleVerdict v e then 1 else 0) =
      q v * (if ∀ i, v i = true then 1 else 0) +
        (q v - q v * (if ∀ i, v i = true then 1 else 0) -
          q v * (if ∀ i, v i = false then 1 else 0)) * a := by
  by_cases h1 : ∀ i, v i = true
  · have h2 : ¬ ∀ i, v i = false := fun h2 => not_all_both hk v ⟨h1, h2⟩
    simp only [ruleVerdict, eq_true h1, eq_false h2, Fintype.sum_bool, ↓reduceIte,
      Bool.false_eq_true]
    ring
  · by_cases h2 : ∀ i, v i = false
    · simp only [ruleVerdict, eq_false h1, eq_true h2, Fintype.sum_bool, ↓reduceIte,
        Bool.false_eq_true]
      ring
    · simp only [ruleVerdict, eq_false h1, eq_false h2, Fintype.sum_bool, ↓reduceIte]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring

-- The weights of independent verdicts with all of them equal to `b`.
private theorem sum_indep_all (p : Fin k → ℝ) (b : Bool) :
    ∑ v, indepLaw p v * (if ∀ i, v i = b then 1 else 0) =
      ∏ i, (if b then p i else 1 - p i) := by
  have e : ∀ v : Fin k → Bool, indepLaw p v * (if ∀ i, v i = b then 1 else 0) =
      ∏ i, (if v i = b then (if v i then p i else 1 - p i) else 0) := by
    intro v
    rw [indepLaw, wWeight, prod_ite_zero]
    simp only [mem_univ, true_implies, mul_ite, mul_one, mul_zero]
  rw [sum_congr rfl fun v _ => e v, ← Fintype.prod_sum (fun (i : Fin k) (c : Bool) =>
    if c = b then (if c then p i else 1 - p i) else 0)]
  refine prod_congr rfl fun i _ => ?_
  cases b <;> simp

/-- **For $k \ge 1$ cheap judges with any joint law of verdicts, the rule that asks the expensive
judge only when they disagree is right with probability $R + (1 - R - W)a$ and asks it with
probability $1 - R - W$, where $R$ and $W$ are the probabilities that the cheap judges are all right
and all wrong, and $a$ that of the expensive judge; for independent cheap judges $R = \prod_i p_i$
and $W = \prod_i (1 - p_i)$.**

A question has a right and a wrong answer. Each of $k$ cheap judges gives a verdict, right or wrong,
and $v = (v_1, \dots, v_k)$ is the tuple of these verdicts; an expensive judge gives a verdict $e$.
The rule keeps the verdict of the cheap judges when they all agree, and otherwise asks the expensive
judge: its verdict is right if all $v_i$ are right, wrong if all $v_i$ are wrong, and $e$ otherwise.
Let $q(v)$ be real weights of the tuples of cheap verdicts, $Q = \sum_v q(v)$, $R$ and $W$ the
weights of the tuples in which all cheap verdicts are right and all are wrong, and $a$ a real
number. The weight of the right verdicts of the rule is
$\sum_v \sum_e q(v)\,w_a(e)\,[\text{the rule is right}]$, with $w_a(e)$ equal to $a$ for a right $e$
and $1 - a$ for a wrong one, and the expensive judge is asked on the tuples that are neither all
right nor all wrong. When $q$ is a law and $0 \le a \le 1$, the cheap verdicts may depend on each
other in any way, and the expensive judge is right with probability $a$ whatever the cheap verdicts.
Let $k \ge 1$.

1. The weight of the right verdicts of the rule is $R + (Q - R - W)a$.
2. The weight of the cases in which the expensive judge is asked is $Q - R - W$.
3. The weight of the right verdicts of the rule minus $aQ$ is $(1 - a)R - aW$.
4. For the weights $q(v) = \prod_i w_i(v_i)$ of independent judges, with $w_i(v_i)$ equal to $p_i$
   for a right verdict and $1 - p_i$ for a wrong one and any real $p_i$: $Q = 1$, $R = \prod_i p_i$
   and $W = \prod_i (1 - p_i)$.

For $k = 0$ the cheap judges agree vacuously, the rule is always right, and items 1 to 3 do not hold
in general.

Source: derived here. -/
theorem ruleRight_eq (hk : 1 ≤ k) (q : (Fin k → Bool) → ℝ) (a : ℝ) :
    ruleRight q a = allRight q + (∑ v, q v - allRight q - allWrong q) * a ∧
    askRate q = ∑ v, q v - allRight q - allWrong q ∧
    ruleRight q a - a * ∑ v, q v = (1 - a) * allRight q - a * allWrong q ∧
    (∀ p : Fin k → ℝ, ∑ v, indepLaw p v = 1 ∧ allRight (indepLaw p) = ∏ i, p i ∧
      allWrong (indepLaw p) = ∏ i, (1 - p i)) := by
  have h1 : ruleRight q a = allRight q + (∑ v, q v - allRight q - allWrong q) * a := by
    rw [ruleRight, sum_congr rfl fun v _ => rule_term hk q a v, allRight, allWrong,
      sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_sub_distrib]
  refine ⟨h1, ?_, by rw [h1]; ring, fun p => ⟨?_, ?_, ?_⟩⟩
  · rw [askRate, allRight, allWrong, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases ht : ∀ i, v i = true
    · have hf : ¬ ∀ i, v i = false := fun hf => not_all_both hk v ⟨ht, hf⟩
      simp only [eq_true ht, eq_false hf, true_or, ↓reduceIte]
      ring
    · by_cases hf : ∀ i, v i = false
      · simp only [eq_false ht, eq_true hf, or_true, ↓reduceIte]
        ring
      · simp only [eq_false ht, eq_false hf, or_self, ↓reduceIte]
        ring
  · simp only [indepLaw, wWeight]
    rw [← Fintype.prod_sum (fun (i : Fin k) (c : Bool) => if c then p i else 1 - p i)]
    simp
  · rw [allRight, sum_indep_all p true]
    simp
  · rw [allWrong, sum_indep_all p false]
    simp

/-- **For $k \ge 1$ independent cheap judges right with probabilities $0 < p_i < 1$ and an expensive
judge right with probability $0 < a < 1$, the rule that asks the expensive judge only when the cheap
judges disagree is right more often than the expensive judge alone exactly when the sum of the
log-odds of the cheap judges exceeds the log-odds of the expensive judge, and equally often exactly
when they are equal.**

A question has a right and a wrong answer. Each of $k$ cheap judges gives a verdict, right or wrong,
and $v = (v_1, \dots, v_k)$ is the tuple of these verdicts; an expensive judge gives a verdict $e$.
The rule keeps the verdict of the cheap judges when they all agree, and otherwise asks the expensive
judge: its verdict is right if all $v_i$ are right, wrong if all $v_i$ are wrong, and $e$ otherwise.
The cheap judges are independent, judge $i$ right with probability $p_i$, and the expensive judge is
right with probability $a$ whatever the cheap verdicts. Let $P$ be the probability that the rule is
right.

1. $a < P$ if and only if $\log\frac{a}{1 - a} < \sum_i \log\frac{p_i}{1 - p_i}$.
2. $P = a$ if and only if $\log\frac{a}{1 - a} = \sum_i \log\frac{p_i}{1 - p_i}$.

The condition $k \ge 1$ is needed only for the rule: with no cheap judge the rule is always right.

Source: derived here. -/
theorem ruleRight_gt_iff (hk : 1 ≤ k) {p : Fin k → ℝ} (hp0 : ∀ i, 0 < p i)
    (hp1 : ∀ i, p i < 1) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (a < ruleRight (indepLaw p) a ↔ log (a / (1 - a)) < ∑ i, log (p i / (1 - p i))) ∧
    (ruleRight (indepLaw p) a = a ↔ log (a / (1 - a)) = ∑ i, log (p i / (1 - p i))) := by
  obtain ⟨-, -, h3, h4⟩ := ruleRight_eq hk (indepLaw p) a
  obtain ⟨hsum, hR, hW⟩ := h4 p
  rw [hsum, mul_one, hR, hW] at h3
  have hR0 : 0 < ∏ i, p i := prod_pos fun i _ => hp0 i
  have hW0 : 0 < ∏ i, (1 - p i) := prod_pos fun i _ => by linarith [hp1 i]
  have hX : 0 < a * ∏ i, (1 - p i) := mul_pos ha0 hW0
  have hY : 0 < (1 - a) * ∏ i, p i := mul_pos (by linarith) hR0
  -- the difference of the logarithms is the difference of the log-odds
  have hlog : log ((1 - a) * ∏ i, p i) - log (a * ∏ i, (1 - p i)) =
      ∑ i, log (p i / (1 - p i)) - log (a / (1 - a)) := by
    rw [log_mul (by linarith) hR0.ne', log_mul ha0.ne' hW0.ne',
      log_prod (fun i _ => (hp0 i).ne'), log_prod (fun i _ => by linarith [hp1 i]),
      log_div ha0.ne' (by linarith)]
    have hdiv : ∀ i, log (p i / (1 - p i)) = log (p i) - log (1 - p i) := fun i =>
      log_div (hp0 i).ne' (by linarith [hp1 i])
    simp only [hdiv, sum_sub_distrib]
    ring
  refine ⟨?_, ?_⟩
  · have : a < ruleRight (indepLaw p) a ↔ a * ∏ i, (1 - p i) < (1 - a) * ∏ i, p i := by
      constructor <;> intro h <;> linarith
    rw [this, ← log_lt_log_iff hX hY]
    constructor <;> intro h <;> linarith
  · have : ruleRight (indepLaw p) a = a ↔ a * ∏ i, (1 - p i) = (1 - a) * ∏ i, p i := by
      constructor <;> intro h <;> linarith
    rw [this, ← log_injOn_pos.eq_iff (Set.mem_Ioi.2 hX) (Set.mem_Ioi.2 hY)]
    constructor <;> intro h <;> linarith

/-- **For $k \ge 1$ independent cheap judges all right with probability $p$, with $1/2 < p < 1$, and
an expensive judge right with probability $0 < a < 1$, the rule that asks the expensive judge only
when the cheap judges disagree is right at least as often as the expensive judge alone exactly when
$k \ge \log\frac{a}{1 - a} \big/ \log\frac{p}{1 - p}$; for $0 \le p \le 1/2 < a \le 1$ it is right
less often for every $k \ge 1$.**

A question has a right and a wrong answer. Each of $k$ cheap judges gives a verdict, right or wrong,
and $v = (v_1, \dots, v_k)$ is the tuple of these verdicts; an expensive judge gives a verdict $e$.
The rule keeps the verdict of the cheap judges when they all agree, and otherwise asks the expensive
judge: its verdict is right if all $v_i$ are right, wrong if all $v_i$ are wrong, and $e$ otherwise.
The cheap judges are independent, each right with probability $p$, and the expensive judge is right
with probability $a$ whatever the cheap verdicts. Let $P_k$ be the probability that the rule is
right with $k$ cheap judges.

1. If $1/2 < p < 1$ and $0 < a < 1$, then $a \le P_k$ if and only if
   $\log\frac{a}{1 - a} \big/ \log\frac{p}{1 - p} \le k$.
2. If $0 \le p \le 1/2 < a \le 1$, then $P_k < a$.

Source: derived here. -/
theorem equal_judges_needed (hk : 1 ≤ k) {p a : ℝ} :
    (1 / 2 < p → p < 1 → 0 < a → a < 1 →
      (a ≤ ruleRight (indepLaw fun _ : Fin k => p) a ↔
        log (a / (1 - a)) / log (p / (1 - p)) ≤ k)) ∧
    (0 ≤ p → p ≤ 1 / 2 → 1 / 2 < a → a ≤ 1 → ruleRight (indepLaw fun _ : Fin k => p) a < a) := by
  obtain ⟨-, -, h3, h4⟩ := ruleRight_eq hk (indepLaw fun _ : Fin k => p) a
  obtain ⟨hsum, hR, hW⟩ := h4 (fun _ => p)
  rw [hsum, mul_one, hR, hW, prod_const, prod_const, card_univ, Fintype.card_fin] at h3
  refine ⟨fun hp hp1 ha0 ha1 => ?_, fun hp0 hp ha ha1 => ?_⟩
  · have hpk : 0 < p ^ k := pow_pos (by linarith) k
    have hqk : 0 < (1 - p) ^ k := pow_pos (by linarith) k
    have hX : 0 < a * (1 - p) ^ k := mul_pos ha0 hqk
    have hY : 0 < (1 - a) * p ^ k := mul_pos (by linarith) hpk
    have hL : 0 < log (p / (1 - p)) :=
      log_pos ((one_lt_div (by linarith)).2 (by linarith))
    have hlog : log ((1 - a) * p ^ k) - log (a * (1 - p) ^ k) =
        k * log (p / (1 - p)) - log (a / (1 - a)) := by
      rw [log_mul (by linarith) hpk.ne', log_mul ha0.ne' hqk.ne', log_pow, log_pow,
        log_div (by linarith) (by linarith), log_div ha0.ne' (by linarith)]
      ring
    have : a ≤ ruleRight (indepLaw fun _ : Fin k => p) a ↔ a * (1 - p) ^ k ≤ (1 - a) * p ^ k := by
      constructor <;> intro h <;> linarith
    rw [this, ← log_le_log_iff hX hY, div_le_iff₀ hL]
    constructor <;> intro h <;> linarith
  · have hpq : p ^ k ≤ (1 - p) ^ k := pow_le_pow_left₀ hp0 (by linarith) k
    have hqk : 0 < (1 - p) ^ k := pow_pos (by linarith) k
    have : (1 - a) * p ^ k < a * (1 - p) ^ k := by
      calc (1 - a) * p ^ k ≤ (1 - a) * (1 - p) ^ k :=
            mul_le_mul_of_nonneg_left hpq (by linarith)
        _ < a * (1 - p) ^ k := mul_lt_mul_of_pos_right (by linarith) hqk
    linarith

end MathlibExt.GameTheory.SocialChoice.AskWhenTheyDisagree
