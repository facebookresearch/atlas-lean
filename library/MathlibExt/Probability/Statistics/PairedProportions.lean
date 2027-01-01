/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.Statistics.ExactTests.MultinomialTotals

/-!
# Two proportions on the same questions

Two models are compared on $N$ questions. Should both answer the same questions, which questions
count, and how many are needed to see a difference of one point?

A question drawn at random gives a pair of truth values: model $A$ right or not, model $B$ right or
not, with probabilities $q_{11}, q_{10}, q_{01}, q_{00}$ (the first index for $A$). The accuracies
are $a = q_{11} + q_{10}$ and $b = q_{11} + q_{01}$, and $d = q_{10} + q_{01}$ is the probability
that exactly one of the two models is right, that they differ. The questions are drawn
independently, and the difference of the two shares of right answers estimates $a - b$.

* `scoreGap`: the share of right answers of $A$ minus that of $B$.
* `separateLaw`: the law of one question for $A$ and another one for $B$.
* `scoreGap_mean_variance`: with the same questions the difference has the mean $a - b$ and the
  variance $(d - (a - b)^2)/N$; with separate questions the variance is $2(q_{11} - ab)/N$ more, so
  the same questions are better exactly when the models tend to be right on the same questions.
* `variance_le_disagreement`: $|a - b| \le d$, and with the same questions the variance is at most
  $d/N$, whatever the accuracies.
* `scoreGap_example`: for accuracies $61\%$ and $60\%$ and models that differ on $3\%$ of the
  questions, the variances are $0.0299/N$ and $0.4779/N$: for the same variance, the same questions
  need almost $16$ times fewer answers of each model.
* `multinomialReal_eq_mul_binomial`: the law of the table of counts is the law of the counts of
  questions both right, differing and both wrong, times a binomial factor that alone depends on
  $q_{10}/d$.
* `cond_wins_binomial`: given $m$ questions on which the models differ, the number won by $A$ is
  binomial with $m$ trials and success probability $q_{10}/d$.
* `prob_scoreGap_nonpos_le`: by Chebyshev's inequality, if $a > b$, then
  $N \ge (d - (a - b)^2)/(\delta (a - b)^2)$ questions make the probability that $B$ looks at least
  as good at most $\delta$.

**Reading.** When the two models tend to be right on the same questions ($q_{11} > ab$), as two
versions of one model do, give them the same questions. Then look only at the questions on which
they differ: for $d > 0$, $a > b$ exactly when $q_{10}/d > 1/2$. In the example, Chebyshev's
inequality asks for $5980$ questions given to both models at $\delta = 1/20$, and for $95580$ pairs
of separate questions. Nothing is claimed on repeated looks at the data, on several samples per
question, or on questions that are not independent.

## References

* A. Agresti, *Categorical Data Analysis*, 3rd ed., Wiley (2013), §11.1.1 (not read; unverified).
* Q. McNemar, *Note on the Sampling Error of the Difference Between Correlated Proportions or
  Percentages*, Psychometrika 12 (1947) (not read; unverified).
* Art B. Owen, *Monte Carlo Theory, Methods and Examples*, 2013, chapter 8, §8.6, p. 17, equations
  (8.19)–(8.21) (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.PairedProportions

open Finset MeasureTheory ProbabilityTheory MathlibExt.Probability.FiniteProbability

/-- **Difference of the shares of right answers.** For $N$ questions, each with a pair $(c_A, c_B)$
of truth values, $c_A$ true when the model $A$ answers it right and $c_B$ when the model $B$ does,
the difference of the shares of right answers is $\frac{1}{N} \sum_i ([c_{A,i}] - [c_{B,i}])$, where
$[\cdot]$ is $1$ for true and $0$ for false, and $0$ when $N = 0$.

Source: introduced here. -/
noncomputable def scoreGap (N : ℕ) (ω : Fin N → Bool × Bool) : ℝ :=
  (∑ i, ((if (ω i).1 then 1 else 0) - (if (ω i).2 then 1 else 0))) / N

/-- **Law of separate questions.** Let real weights $q_{11}, q_{10}, q_{01}, q_{00}$ on the pairs of
truth values (the first for the model $A$, $1$ for right) have the accuracies $a = q_{11} + q_{10}$
and $b = q_{11} + q_{01}$. The law of separate questions gives the pair $(c_A, c_B)$ the weight $a$
or $1 - a$ as $c_A$ is true or false, times $b$ or $1 - b$ as $c_B$ is true or false: the law of the
answer of $A$ to one question and of $B$ to another question drawn independently.

Source: introduced here. -/
noncomputable def separateLaw (q : Bool × Bool → ℝ) (c : Bool × Bool) : ℝ :=
  (if c.1 then q (true, true) + q (true, false) else 1 - (q (true, true) + q (true, false))) *
    (if c.2 then q (true, true) + q (false, true) else 1 - (q (true, true) + q (false, true)))

-- The mean and the variance of the average of a function over an i.i.d. sample.
private theorem mean_variance_average {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∑ a, p a = 1)
    (f : α → ℝ) (N : ℕ) :
    expectation (fun ω : Fin N → α => ∏ i, p (ω i)) (fun ω => (∑ i, f (ω i)) / N) =
      N / N * expectation p f ∧
    variance (fun ω : Fin N → α => ∏ i, p (ω i)) (fun ω => (∑ i, f (ω i)) / N) =
      variance p f / N := by
  have hW : ∑ ω : Fin N → α, ∏ i, p (ω i) = 1 := sum_pi_prod_eq_one hp
  have hE : expectation (fun ω : Fin N → α => ∏ i, p (ω i)) (fun ω => (∑ i, f (ω i)) / N) =
      N / N * expectation p f := by
    simp only [div_eq_inv_mul]
    rw [expectation_const_mul, expectation_sum]
    simp only [expectation_pi_eval hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hij : ∀ i j : Fin N, expectation (fun ω : Fin N → α => ∏ k, p (ω k))
      (fun ω => f (ω i) * f (ω j)) =
        expectation p f * expectation p f + if i = j then variance p f else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      rw [expectation_pi_eval hp i fun a => f a * f a, variance_eq_sub hp]
      simp only [sq, ite_true]
      ring
    · rw [expectation_pi_eval_mul_eval hp h f f]
      simp [h]
  refine ⟨hE, ?_⟩
  rw [variance_eq_sub hW, hE]
  have hsq : (fun ω : Fin N → α => ((∑ i, f (ω i)) / N) ^ 2) =
      fun ω => ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, f (ω i) * f (ω j) := by
    funext ω
    rw [div_pow, sq, sum_mul_sum, div_eq_inv_mul]
  rw [hsq, expectation_const_mul, expectation_sum]
  simp_rw [expectation_sum, hij]
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq, mem_univ, ite_true]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
    ring

-- The score gap is the average of the difference of the two indicators.
private theorem scoreGap_eq (N : ℕ) :
    scoreGap N = fun ω => (∑ i, (fun c : Bool × Bool =>
      (if c.1 then (1 : ℝ) else 0) - (if c.2 then 1 else 0)) (ω i)) / N := rfl

-- Mean and second moment of the difference of the indicators for one question.
private theorem expectation_gap (q : Bool × Bool → ℝ) :
    expectation q (fun c : Bool × Bool => (if c.1 then (1 : ℝ) else 0) - (if c.2 then 1 else 0)) =
      q (true, false) - q (false, true) := by
  simp only [expectation, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true]
  ring

private theorem variance_gap (q : Bool × Bool → ℝ) (hq : ∑ c, q c = 1) :
    variance q (fun c : Bool × Bool => (if c.1 then (1 : ℝ) else 0) - (if c.2 then 1 else 0)) =
      q (true, false) + q (false, true) - (q (true, false) - q (false, true)) ^ 2 := by
  rw [variance_eq_sub hq, expectation_gap]
  simp only [expectation, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true]
  ring

-- The law of separate questions is a probability law.
private theorem sum_separateLaw (q : Bool × Bool → ℝ) : ∑ c, separateLaw q c = 1 := by
  simp only [separateLaw, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true]
  ring

/-- **With $N \ge 1$ independent questions given to both models the difference of the shares of
right answers has the variance $(d - (a - b)^2)/N$, and with separate questions $2(q_{11} - ab)/N$
more.** A question gives a pair $c = (c_A, c_B)$ of truth values, $c_A$ true when the model $A$
answers it right and $c_B$ when the model $B$ does, with real weights
$q_{11}, q_{10}, q_{01}, q_{00}$ (the first index for $A$, $1$ for right) that sum to $1$, a
probability law when they are nonnegative.
Let $a = q_{11} + q_{10}$ and $b = q_{11} + q_{01}$ be the accuracies and $d = q_{10} + q_{01}$ the
probability that the two models differ. A sample of $N$ questions has the weight $\prod_i q_{c_i}$,
that of $N$ independent questions, and $G$ is the share of the $N$ questions answered right by $A$
minus the share answered right by $B$ ($G = 0$ when $N = 0$). With separate questions the pairs have
instead the weights of the law of separate questions: $A$ right with probability $a$ and $B$ right
with probability $b$, independently. Means and variances are taken with these weights. Then:

1. for $N \ge 1$, the mean of $G$ is $a - b$;
2. the variance of $G$ is $(d - (a - b)^2)/N$;
3. with separate questions, the variance of $G$ is $(a(1 - a) + b(1 - b))/N$;
4. the variance with separate questions minus that with the same questions is $2(q_{11} - ab)/N$,
   twice the covariance of the two answers divided by $N$.

For $N = 0$ items 2 to 4 hold with both sides $0$, as $x/0 = 0$. So the same questions are better
exactly when $q_{11} > ab$, when the two models tend to be right on the same questions, equally good
when $q_{11} = ab$, and worse when $q_{11} < ab$: for $q_{10} = q_{01} = 1/2$ the variances are
$1/N$ with the same questions and $1/(2N)$ with separate ones.

Source: for nonnegative weights and $N \ge 1$, items 2 to 4 are, for the indicators of right
answers, the known variance of common random numbers: Art B. Owen, *Monte Carlo Theory, Methods and
Examples*, 2013, chapter 8, §8.6, p. 17, equations (8.19)–(8.21) (not read; unverified). Derived
here: item 1, and items 2 to 4 for weights of any sign, with their proofs. -/
theorem scoreGap_mean_variance (q : Bool × Bool → ℝ) (hq : ∑ c, q c = 1) (N : ℕ) :
    (0 < N → expectation (fun ω : Fin N → Bool × Bool => ∏ i, q (ω i)) (scoreGap N) =
      q (true, false) - q (false, true)) ∧
    variance (fun ω : Fin N → Bool × Bool => ∏ i, q (ω i)) (scoreGap N) =
      (q (true, false) + q (false, true) - (q (true, false) - q (false, true)) ^ 2) / N ∧
    variance (fun ω : Fin N → Bool × Bool => ∏ i, separateLaw q (ω i)) (scoreGap N) =
      ((q (true, true) + q (true, false)) * (1 - (q (true, true) + q (true, false))) +
        (q (true, true) + q (false, true)) * (1 - (q (true, true) + q (false, true)))) / N ∧
    variance (fun ω : Fin N → Bool × Bool => ∏ i, separateLaw q (ω i)) (scoreGap N) -
        variance (fun ω : Fin N → Bool × Bool => ∏ i, q (ω i)) (scoreGap N) =
      2 * (q (true, true) - (q (true, true) + q (true, false)) *
        (q (true, true) + q (false, true))) / N := by
  have h1 := mean_variance_average hq (fun c : Bool × Bool =>
    (if c.1 then (1 : ℝ) else 0) - (if c.2 then 1 else 0)) N
  have h2 := mean_variance_average (sum_separateLaw q) (fun c : Bool × Bool =>
    (if c.1 then (1 : ℝ) else 0) - (if c.2 then 1 else 0)) N
  rw [← scoreGap_eq] at h1 h2
  have hs : variance (separateLaw q) (fun c : Bool × Bool =>
      (if c.1 then (1 : ℝ) else 0) - (if c.2 then 1 else 0)) =
        (q (true, true) + q (true, false)) * (1 - (q (true, true) + q (true, false))) +
          (q (true, true) + q (false, true)) * (1 - (q (true, true) + q (false, true))) := by
    rw [variance_gap _ (sum_separateLaw q)]
    simp only [separateLaw, ↓reduceIte, Bool.false_eq_true]
    ring
  refine ⟨fun hN => ?_, ?_, ?_, ?_⟩
  · rw [h1.1, expectation_gap, div_self (by exact_mod_cast hN.ne'), one_mul]
  · rw [h1.2, variance_gap q hq]
  · rw [h2.2, hs]
  · rw [h1.2, h2.2, hs, variance_gap q hq]
    ring

/-- **The accuracies of two models differ by at most the probability $d$ that they differ, and with
the same questions the variance of the difference of the shares of right answers is at most $d/N$,
whatever the accuracies.** A question gives a pair $c = (c_A, c_B)$ of truth values, $c_A$ true when
the model $A$ answers it right and $c_B$ when the model $B$ does, with real weights
$q_{11}, q_{10}, q_{01}, q_{00}$ (the first index for $A$, $1$ for right) that sum to $1$, a
probability law when they are nonnegative. Let $a = q_{11} + q_{10}$ and $b = q_{11} + q_{01}$ be
the accuracies and $d = q_{10} + q_{01}$ the probability that the two models differ. A sample of $N$
questions has the weight $\prod_i q_{c_i}$, that of $N$ independent questions, and $G$ is the share
of the $N$ questions answered right by $A$ minus the share answered right by $B$ ($G = 0$ when
$N = 0$). Let the weights be nonnegative. Then:

1. $|a - b| \le d$;
2. the variance of $G$ is nonnegative;
3. the variance of $G$ is at most $d/N$ ($0$ for $N = 0$).

Source: derived here. -/
theorem variance_le_disagreement (q : Bool × Bool → ℝ) (hq0 : ∀ c, 0 ≤ q c)
    (hq : ∑ c, q c = 1) (N : ℕ) :
    |q (true, false) - q (false, true)| ≤ q (true, false) + q (false, true) ∧
    0 ≤ variance (fun ω : Fin N → Bool × Bool => ∏ i, q (ω i)) (scoreGap N) ∧
    variance (fun ω : Fin N → Bool × Bool => ∏ i, q (ω i)) (scoreGap N) ≤
      (q (true, false) + q (false, true)) / N := by
  have hv := (scoreGap_mean_variance q hq N).2.1
  have hW : ∀ ω : Fin N → Bool × Bool, 0 ≤ ∏ i, q (ω i) := fun ω =>
    prod_nonneg fun i _ => hq0 (ω i)
  refine ⟨abs_le.2 ⟨by linarith [hq0 (true, false)], by linarith [hq0 (false, true)]⟩,
    variance_nonneg hW _, ?_⟩
  rw [hv]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (q (true, false) - q (false, true))])
    (Nat.cast_nonneg N)

/-- **In an example with accuracies $61\%$ and $60\%$ and models that differ on $3\%$ of the
questions, the variance of the difference of the shares of right answers is $0.0299/N$ with the same
questions and $0.4779/N$ with separate questions, almost $16$ times more.** Let one question give
both models right with probability $59/100$, only $A$ right with probability $2/100$, only $B$ right
with probability $1/100$ and both wrong with probability $38/100$, and let $G$ be the share of $N$
independent questions answered right by $A$ minus that answered right by $B$. Then:

1. the variance of $G$ is $299/10000/N$;
2. with separate questions, $A$ right with probability $61/100$ and $B$ right with probability
   $60/100$ independently, the variance of $G$ is $4779/10000/N$;
3. the ratio $4779/299$ of the two lies strictly between $15$ and $16$.

In both designs each model answers $N$ questions, so for the same variance the separate questions
need $4779/299 \approx 15.98$ times more answers of each model, and twice as many distinct questions
again.

Source: derived here. -/
theorem scoreGap_example (N : ℕ) :
    let q : Bool × Bool → ℝ := fun c => if c = (true, true) then 59 / 100
      else if c = (true, false) then 2 / 100 else if c = (false, true) then 1 / 100 else 38 / 100
    variance (fun ω : Fin N → Bool × Bool => ∏ i, q (ω i)) (scoreGap N) = 299 / 10000 / N ∧
      variance (fun ω : Fin N → Bool × Bool => ∏ i, separateLaw q (ω i)) (scoreGap N) =
        4779 / 10000 / N ∧ (15 : ℝ) < 4779 / 299 ∧ (4779 : ℝ) / 299 < 16 := by
  intro q
  have hq : ∑ c, q c = 1 := by
    simp only [q, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  obtain ⟨-, h2, h3, -⟩ := scoreGap_mean_variance q hq N
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · rw [h2]
    norm_num [q]
  · rw [h3]
    norm_num [q]

/-- **The probability of a table of counts is the probability of the counts of questions both right,
differing and both wrong, times a binomial factor that alone depends on $q_{10}/d$.** Let real
weights $q_{11}, q_{10}, q_{01}, q_{00}$ on the pairs of truth values have
$d = q_{10} + q_{01} \ne 0$. For a natural number $N$ and counts $x_{11}, x_{10}, x_{01}, x_{00}$,
let $m = x_{10} + x_{01}$. The multinomial weight of the counts,
$N!/(x_{11}!\,x_{10}!\,x_{01}!\,x_{00}!)$ times $\prod_c q_c^{x_c}$ when the counts sum to $N$ and
$0$ otherwise, equals the multinomial weight of the counts $x_{11}, m, x_{00}$ with the weights
$q_{11}, d, q_{00}$, times $\binom{m}{x_{10}} (q_{10}/d)^{x_{10}} (q_{01}/d)^{x_{01}}$.

Source: derived here. The test that uses only the questions on which the two answers differ is that
of Q. McNemar, *Note on the Sampling Error of the Difference Between Correlated Proportions or
Percentages*, Psychometrika 12 (1947) (not read; unverified). -/
theorem multinomialReal_eq_mul_binomial (q : Bool × Bool → ℝ)
    (hd : q (true, false) + q (false, true) ≠ 0) (N : ℕ) (x : Bool × Bool → ℕ) :
    multinomialReal N q x =
      multinomialReal N ![q (true, true), q (true, false) + q (false, true), q (false, false)]
        ![x (true, true), x (true, false) + x (false, true), x (false, false)] *
      (((x (true, false) + x (false, true)).choose (x (true, false)) : ℝ) *
        (q (true, false) / (q (true, false) + q (false, true))) ^ x (true, false) *
        (q (false, true) / (q (true, false) + q (false, true))) ^ x (false, true)) := by
  set m := x (true, false) + x (false, true) with hm
  set d := q (true, false) + q (false, true) with hdd
  have hsum4 : ∑ c, x c =
      x (true, true) + x (true, false) + (x (false, true) + x (false, false)) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hsum3 : ∑ i, ![x (true, true), m, x (false, false)] i =
      x (true, true) + x (true, false) + (x (false, true) + x (false, false)) := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hm]
    omega
  -- the multinomial coefficient of the table is that of the lumped table times a binomial one
  have hmult : (Nat.multinomial univ x : ℝ) = (Nat.multinomial univ
      ![x (true, true), m, x (false, false)] : ℝ) * (m.choose (x (true, false)) : ℝ) := by
    have h4 := Nat.multinomial_spec (univ : Finset (Bool × Bool)) x
    have h3 := Nat.multinomial_spec (univ : Finset (Fin 3)) ![x (true, true), m, x (false, false)]
    have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (x (true, false))
      (x (false, true)))
    rw [← hm, Nat.add_sub_cancel_left] at hc
    simp only [Fintype.prod_prod_type, Fintype.prod_bool, Fintype.sum_prod_type,
      Fintype.sum_bool] at h4
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h3
    have e : x (true, true) + x (true, false) + (x (false, true) + x (false, false)) =
        x (true, true) + m + x (false, false) := by rw [hm]; ring
    rw [e, ← h3, ← hc] at h4
    have hpos : 0 < (x (true, true)).factorial * (x (true, false)).factorial *
        (x (false, true)).factorial * (x (false, false)).factorial := by positivity
    have : Nat.multinomial univ x = Nat.multinomial univ ![x (true, true), m, x (false, false)] *
        m.choose (x (true, false)) := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      linarith [h4]
    exact_mod_cast this
  unfold multinomialReal
  rw [hsum4, hsum3]
  split_ifs with h
  · rw [hmult]
    simp only [Fintype.prod_prod_type, Fintype.prod_bool, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [div_pow, div_pow, hm, pow_add]
    field_simp
  · simp

/-- **Given the number of questions on which two models differ, the number won by the first is
binomial with success probability $q_{10}/(q_{10} + q_{01})$.** On a probability space, let
$X_1, X_2, \dots$ be independent measurable random pairs of truth values, the first for the model
$A$ and the second for the model $B$, each pair equal to $c$ with probability $q_c$. Among the first
$N$ pairs, let $C_{10}$ count the questions answered right by $A$ alone and $C_{01}$ those answered
right by $B$ alone. If the event $C_{10} + C_{01} = m$ has positive probability, then given it,
$C_{10} = j$ has the probability
$\binom{m}{j} (q_{10}/(q_{10} + q_{01}))^{j} (q_{01}/(q_{10} + q_{01}))^{m - j}$ for every natural
number $j$.

Source: it is the conditional binomial law of the count of one cell given the total of two cells,
behind the test of Q. McNemar, *Note on the Sampling Error of the Difference Between Correlated
Proportions or Percentages*, Psychometrika 12 (1947) (not read; unverified): A. Agresti,
*Categorical Data Analysis*, 3rd ed., Wiley (2013), §11.1.1 (not read; unverified). -/
theorem cond_wins_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Bool × Bool} {q : Bool × Bool → ℝ} (hXm : ∀ k, Measurable (X k))
    (hind : iIndepFun X P) (hX : ∀ k c, P.real {ω | X k ω = c} = q c) {N m : ℕ}
    (hm : P {ω | #{k ∈ range N | X k ω = (true, false)} +
      #{k ∈ range N | X k ω = (false, true)} = m} ≠ 0) (j : ℕ) :
    (P[|{ω | #{k ∈ range N | X k ω = (true, false)} +
      #{k ∈ range N | X k ω = (false, true)} = m}]).real
        {ω | #{k ∈ range N | X k ω = (true, false)} = j} =
      (m.choose j : ℝ) * (q (true, false) / (q (true, false) + q (false, true))) ^ j *
        (q (false, true) / (q (true, false) + q (false, true))) ^ (m - j) :=
  MathlibExt.Probability.Statistics.ExactTests.cond_measureReal_counts_eq_binomial hXm hind hX
    (by decide) hm j

/-- **By Chebyshev's inequality, if the model $A$ is more accurate than $B$, then
$N \ge (d - (a - b)^2)/(\delta (a - b)^2)$ questions given to both make the probability that $B$
looks at least as good at most $\delta$.** A question gives a pair $c = (c_A, c_B)$ of truth values,
$c_A$ true when the model $A$ answers it right and $c_B$ when the model $B$ does, with real weights
$q_{11}, q_{10}, q_{01}, q_{00}$ (the first index for $A$, $1$ for right) that sum to $1$, a
probability law when they are nonnegative. Let $a = q_{11} + q_{10}$ and $b = q_{11} + q_{01}$ be
the accuracies and $d = q_{10} + q_{01}$ the probability that the two models differ. A sample of $N$
questions has the weight $\prod_i q_{c_i}$, that of $N$ independent questions, and $G$ is the share
of the $N$ questions answered right by $A$ minus the share answered right by $B$ ($G = 0$ when
$N = 0$). Let the weights be nonnegative with $a > b$, let $N \ge 1$ and $\delta > 0$, and let
$N \ge (d - (a - b)^2)/(\delta (a - b)^2)$. Then the probability that $G \le 0$ is at most $\delta$.

This number of questions is not claimed to be the smallest one; for $a = b$ nothing is claimed.

Source: derived here. -/
theorem prob_scoreGap_nonpos_le (q : Bool × Bool → ℝ) (hq0 : ∀ c, 0 ≤ q c)
    (hq : ∑ c, q c = 1) (hab : q (false, true) < q (true, false)) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ)
    (hNδ : (q (true, false) + q (false, true) - (q (true, false) - q (false, true)) ^ 2) /
      (δ * (q (true, false) - q (false, true)) ^ 2) ≤ N) :
    prob (fun ω : Fin N → Bool × Bool => ∏ i, q (ω i)) {ω | scoreGap N ω ≤ 0} ≤ δ := by
  obtain ⟨hE, hV, -, -⟩ := scoreGap_mean_variance q hq N
  set μ := q (true, false) - q (false, true) with hμ
  set W : (Fin N → Bool × Bool) → ℝ := fun ω => ∏ i, q (ω i) with hWdef
  have hμ0 : 0 < μ := sub_pos.2 hab
  have hW : ∀ ω, 0 ≤ W ω := fun ω => prod_nonneg fun i _ => hq0 (ω i)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- Chebyshev: on the event, the square distance to the mean is at least the square mean
  have hcheb : prob W {ω | scoreGap N ω ≤ 0} ≤ variance W (scoreGap N) / μ ^ 2 := by
    rw [MathlibExt.Probability.FiniteProbability.variance, hE hN, prob, div_eq_mul_inv,
      expectation, sum_mul]
    calc ∑ ω ∈ {ω | scoreGap N ω ≤ 0}, W ω
        ≤ ∑ ω ∈ {ω | scoreGap N ω ≤ 0}, W ω * (scoreGap N ω - μ) ^ 2 * (μ ^ 2)⁻¹ := by
          refine sum_le_sum fun ω hω => ?_
          have h0 : scoreGap N ω ≤ 0 := (mem_filter.1 hω).2
          have : 1 ≤ (scoreGap N ω - μ) ^ 2 * (μ ^ 2)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
            nlinarith
          calc W ω = W ω * 1 := (mul_one _).symm
            _ ≤ W ω * ((scoreGap N ω - μ) ^ 2 * (μ ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left this (hW ω)
            _ = _ := by ring
      _ ≤ ∑ ω, W ω * (scoreGap N ω - μ) ^ 2 * (μ ^ 2)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ =>
            mul_nonneg (mul_nonneg (hW ω) (sq_nonneg _)) (inv_nonneg.2 (sq_nonneg _))
  refine hcheb.trans ?_
  rw [hV, div_div, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hNδ
  nlinarith

end MathlibExt.Probability.Statistics.PairedProportions
