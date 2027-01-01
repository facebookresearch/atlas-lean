/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import MathlibExt.Probability.MonteCarloRate
import MathlibExt.Probability.Statistics.Measurement.AffineLaws

/-!
# Guessing among the options of a question

A question has $k$ options, one of them right. A model knows the answer with probability $p$ and
otherwise picks one of the $k$ options uniformly at random. How much does a test of such
questions say about $p$, compared with open questions?

The model is right with probability $a = p + (1 - p)/k$. The statement on one question models the
knowledge of the model and its guess as two independent random variables. The statement on $n$
questions only uses whether each answer is right: these indicators are independent random
variables with values in $\{0, 1\}$, each equal to $1$ with probability $a$, and they are all
that the scores depend on.

The comparison is with open questions: for every integer $m \ge 1$, the share of right answers to
$m$ independent questions, each right with probability $p$, has variance $p(1 - p)/m$. For
$0 < p < 1$, $k \ge 2$ and $n \ge 1$, the corrected estimate from $n$ questions with $k$ options has
the variance $p(1 - p)/m$ with $m = np/(p + 1/(k - 1))$. This real number $m$ is an effective number
of questions, defined by matching the variance: the $n$ questions are worth $m$ open questions in
the sense of the variance. When $m$ is not an integer, it is not the size of an actual set of
independent questions, and equal variances do not mean equal laws.

* `rightProb`: the expression $p + (1 - p)/k$, the probability of a right answer when $k \ge 1$
  and $0 \le p \le 1$.
* `integral_score_of_guess`: one question, with the knowledge of the model independent of its
  guess. The model is right with probability $a = p + (1 - p)/k$, and for $k \ge 2$,
  $p = (ka - 1)/(k - 1)$. If a right answer scores $1$ and a wrong one $-\lambda$, the mean score
  is $p + (1 - p)(1 - \lambda(k - 1))/k$; for $k \ge 2$ and $\lambda = 1/(k - 1)$ it is $p$.
* `corrected_estimate`: $n \ge 1$ independent questions. The share $S/n$ of right answers has mean
  $a$ and variance $a(1 - a)/n$; for $k \ge 2$ the corrected estimate $(kS/n - 1)/(k - 1)$ has
  mean $p$ and variance $(k/(k - 1))^2 a(1 - a)/n = (1 - p)(p + 1/(k - 1))/n$.
* `guessing_cost`: for $k \ge 2$, real $n > 0$ and real $p$, let $V = (1 - p)(p + 1/(k - 1))/n$. It
  is $1 + 1/((k - 1)p)$ times $p(1 - p)/n$ when $p \ne 0$, and it is $p(1 - p)/m$ with $m = np/(p +
  1/(k - 1))$ when $p > 0$; moreover $m < n$ when $p \ge 0$. For every natural number $k$ and all
  real $p_1$ and $p_2$, the difference of the two expressions $p_i + (1 - p_i)/k$ is $(1 -
  1/k)(p_1 - p_2)$; these expressions are probabilities of a right answer when $k \ge 1$ and $p_1,
  p_2 \in [0, 1]$.
* `integral_penalty_score`: for $k \ge 2$ and $1 \le r \le k$, with the penalty $1/(k - 1)$ for a
  wrong answer, a uniform guess among $r$ of the $k$ options, the right one among them, has mean
  score $(k - r)/(r(k - 1))$: on average $0$ for a blind guess ($r = k$), and positive as soon as
  one option is excluded.

**Reading.** For $0 < p < 1$, scores on questions with options need the correction, and more
questions: with $4$ options and $p = 1/2$, $n$ such questions are worth $3n/5$ open ones, in the
sense of the variance. With the penalty $1/(k - 1)$ a blind guess neither helps nor harms on
average. At $p = 0$ the share of right answers to any number of open questions has variance $0$,
while the corrected estimate has variance $1/((k - 1)n)$, so no positive $m$ matches; at $p = 1$
both variances are $0$.

Not claimed: guesses that are not uniform, dependence between questions, partial knowledge other
than the exclusion of options, and models that abstain.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability.Statistics.GuessingAmongOptions

/-- **Probability of a right answer.** For all $k \in \mathbb N$ and $p \in \mathbb R$, the
algebraic expression $p + (1 - p)/k$, where the quotient is read as $0$ when $k = 0$. When
$k \ge 1$ and $0 \le p \le 1$, it is the probability that a model that knows the answer with
probability $p$, and otherwise picks one of $k$ options uniformly at random, gives the right
answer. Source: introduced here. -/
noncomputable def rightProb (k : ℕ) (p : ℝ) : ℝ := p + (1 - p) / k

-- A uniform variable on `Fin k`, `k ≠ 0`, makes the measure a probability measure.
private theorem isProbabilityMeasure_of_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {k : ℕ} (hk : k ≠ 0) {G : Ω → Fin k} (hG : Measurable G)
    (hunif : ∀ j, P.real {ω | G ω = j} = 1 / k) : IsProbabilityMeasure P := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hfin : ∀ j, P {ω | G ω = j} = ENNReal.ofReal (1 / k) := by
    intro j
    have h := hunif j
    have hne : P {ω | G ω = j} ≠ ⊤ := by
      intro htop
      rw [measureReal_def, htop, ENNReal.toReal_top] at h
      have : (0 : ℝ) < 1 / k := by positivity
      linarith
    rw [← h, measureReal_def, ENNReal.ofReal_toReal hne]
  have huniv : P Set.univ = ∑ j, P {ω | G ω = j} := by
    have h := sum_measure_preimage_singleton (μ := P) (Finset.univ : Finset (Fin k))
      (fun j _ ↦ hG (measurableSet_singleton j))
    rw [Finset.coe_univ, Set.preimage_univ] at h
    exact h.symm
  constructor
  rw [huniv, Finset.sum_congr rfl fun j _ ↦ hfin j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    mul_one_div_cancel hk'.ne', ENNReal.ofReal_one]

-- The mean of a score that is `1` on a measurable event and `-pen` off it.
private theorem integral_ite_one_neg {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (Q : Ω → Prop) [DecidablePred Q] (hQ : MeasurableSet {ω | Q ω})
    (pen : ℝ) :
    ∫ ω, (if Q ω then (1 : ℝ) else -pen) ∂P = P.real {ω | Q ω} - pen * (1 - P.real {ω | Q ω}) := by
  have h : (fun ω ↦ if Q ω then (1 : ℝ) else -pen) =
      fun ω ↦ {ω | Q ω}.indicator (fun _ ↦ 1 + pen) ω + -pen := by
    funext ω
    by_cases hω : Q ω
    · simp [hω]
    · simp [hω]
  rw [h, integral_add ((integrable_const _).indicator hQ) (integrable_const _),
    integral_indicator_const _ hQ, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul]
  ring

/-- **If the knowledge of a model and its uniform guess among $k$ options are independent, the model
is right with probability $a = p + (1 - p)/k$, so that $p = (ka - 1)/(k - 1)$ for $k \ge 2$, and
with score $1$ for a right answer and $-\lambda$ for a wrong one its mean score is
$p + (1 - p)(1 - \lambda(k - 1))/k$, which is $p$ for $k \ge 2$ and $\lambda = 1/(k - 1)$.** Let
$(\Omega, P)$ be a measure space, $k \in \mathbb N$, $K$ a measurable random variable with values in
$\{\mathrm{true}, \mathrm{false}\}$ (the model knows the answer when $K$ is true) and $G$ a
measurable random variable with values in $\{0, \dots, k - 1\}$ (the option picked when it does not
know), independent of $K$, with $P(K = \mathrm{true}) = p$ and $P(G = j) = 1/k$ for every $j$. Let
$c \in \{0, \dots, k - 1\}$ be the right option, so that the model is right when $K$ is true or
$G = c$, and let $\lambda \in \mathbb R$. Then:

1. $P(K = \mathrm{true} \text{ or } G = c) = p + (1 - p)/k$;
2. if $k \ge 2$, then $p = (k(p + (1 - p)/k) - 1)/(k - 1)$;
3. the mean of the score, $1$ if the model is right and $-\lambda$ otherwise, is
   $p + (1 - p)(1 - \lambda(k - 1))/k$;
4. if $k \ge 2$ and $\lambda = 1/(k - 1)$, this mean score is $p$.

Source: derived here. -/
theorem integral_score_of_guess {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {k : ℕ}
    {K : Ω → Bool} {G : Ω → Fin k} (hK : Measurable K) (hG : Measurable G) (hKG : IndepFun K G P)
    {p : ℝ} (hp : P.real {ω | K ω = true} = p) (hunif : ∀ j, P.real {ω | G ω = j} = 1 / k)
    (c : Fin k) (pen : ℝ) :
    P.real {ω | K ω = true ∨ G ω = c} = rightProb k p ∧
    (2 ≤ k → p = (k * rightProb k p - 1) / (k - 1)) ∧
    ∫ ω, (if K ω = true ∨ G ω = c then (1 : ℝ) else -pen) ∂P =
      p + (1 - p) * (1 - pen * (k - 1)) / k ∧
    (2 ≤ k → ∫ ω, (if K ω = true ∨ G ω = c then (1 : ℝ) else -(1 / (k - 1))) ∂P = p) := by
  have hk0 : k ≠ 0 := fun h ↦ (h ▸ c).elim0
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_of_uniform hk0 hG hunif
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  -- The probability of a right answer.
  have hright : P.real {ω | K ω = true ∨ G ω = c} = rightProb k p := by
    have hset : {ω | K ω = true ∨ G ω = c} =
        {ω | K ω = true} ∪ ({ω | K ω = false} ∩ {ω | G ω = c}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
      cases K ω <;> simp
    have hdisj : Disjoint {ω | K ω = true} ({ω | K ω = false} ∩ {ω | G ω = c}) := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff] at h1 h2
      rw [h1] at h2
      exact Bool.noConfusion h2.1
    have hmK : ∀ b : Bool, MeasurableSet {ω | K ω = b} := fun b ↦ hK (measurableSet_singleton b)
    have hmG : MeasurableSet {ω | G ω = c} := hG (measurableSet_singleton c)
    have hind : P.real ({ω | K ω = false} ∩ {ω | G ω = c}) =
        P.real {ω | K ω = false} * P.real {ω | G ω = c} := by
      rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
      exact congrArg ENNReal.toReal (hKG.measure_inter_preimage_eq_mul {false} {c}
        (measurableSet_singleton _) (measurableSet_singleton _))
    have hfalse : P.real {ω | K ω = false} = 1 - p := by
      have hc : {ω | K ω = false} = {ω | K ω = true}ᶜ := by
        ext ω
        simp
      rw [hc, probReal_compl_eq_one_sub (hmK true), hp]
    rw [hset, measureReal_union hdisj ((hmK false).inter hmG), hp, hind, hfalse, hunif c,
      rightProb]
    ring
  have hmeas : MeasurableSet {ω | K ω = true ∨ G ω = c} :=
    (hK (measurableSet_singleton true)).union (hG (measurableSet_singleton c))
  have hscore : ∀ q : ℝ, ∫ ω, (if K ω = true ∨ G ω = c then (1 : ℝ) else -q) ∂P =
      p + (1 - p) * (1 - q * (k - 1)) / k := by
    intro q
    rw [integral_ite_one_neg (fun ω ↦ K ω = true ∨ G ω = c) hmeas q, hright, rightProb]
    field_simp
    ring
  refine ⟨hright, fun h2 ↦ ?_, hscore pen, fun h2 ↦ ?_⟩
  · have hk1 : (0 : ℝ) < k - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast h2
      linarith
    rw [rightProb]
    field_simp
    ring
  · have hk1 : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast h2
      linarith
    rw [hscore, div_mul_cancel₀ _ hk1]
    ring

/-- **For $n \ge 1$ independent answers that are right with probability $a$, the share $S/n$ of
right answers has mean $a$ and variance $a(1 - a)/n$, and if $a = p + (1 - p)/k$ with $k \ge 2$,
the corrected estimate $(kS/n - 1)/(k - 1)$ has mean $p$ and variance
$(k/(k - 1))^2 a(1 - a)/n = (1 - p)(p + 1/(k - 1))/n$.** Let $(\Omega, P)$ be a measure space,
$n \ge 1$, and $X_0, \dots, X_{n-1}$ independent measurable random variables with values in
$\{0, 1\}$ with $P(X_i = 1) = a$ for every $i$, and let $S = X_0 + \dots + X_{n-1}$. Then:

1. $\mathbb E[S/n] = a$ and $\mathrm{Var}(S/n) = a(1 - a)/n$;
2. for every $k \ge 2$ and $p \in \mathbb R$ with $a = p + (1 - p)/k$,
   $\mathbb E[(kS/n - 1)/(k - 1)] = p$,
   $\mathrm{Var}((kS/n - 1)/(k - 1)) = (k/(k - 1))^2 a(1 - a)/n$ and
   $\mathrm{Var}((kS/n - 1)/(k - 1)) = (1 - p)(p + 1/(k - 1))/n$.

Source: derived here. -/
theorem corrected_estimate {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {n : ℕ}
    (hn : n ≠ 0) {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hval : ∀ i ω, X i ω = 0 ∨ X i ω = 1) {a : ℝ} (ha : ∀ i, P.real {ω | X i ω = 1} = a) :
    (∫ ω, (∑ i, X i ω) / n ∂P = a ∧
      variance (fun ω ↦ (∑ i, X i ω) / n) P = a * (1 - a) / n) ∧
    ∀ (k : ℕ) (p : ℝ), 2 ≤ k → a = rightProb k p →
      ∫ ω, (k * ((∑ i, X i ω) / n) - 1) / (k - 1) ∂P = p ∧
      variance (fun ω ↦ (k * ((∑ i, X i ω) / n) - 1) / (k - 1)) P =
        (k / (k - 1)) ^ 2 * (a * (1 - a)) / n ∧
      variance (fun ω ↦ (k * ((∑ i, X i ω) / n) - 1) / (k - 1)) P =
        (1 - p) * (p + 1 / (k - 1)) / n := by
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  -- Each answer is the indicator of its event.
  have hind1 : ∀ i, X i = {ω | X i ω = 1}.indicator (fun _ ↦ (1 : ℝ)) := by
    intro i
    funext ω
    rcases hval i ω with h | h <;> simp [h]
  have hmeas : ∀ i, MeasurableSet {ω | X i ω = 1} := fun i ↦
    hX i (measurableSet_singleton 1)
  have hint : ∀ i, Integrable (X i) P := fun i ↦ by
    rw [hind1 i]
    exact (integrable_const _).indicator (hmeas i)
  have hmean : ∀ i, ∫ ω, X i ω ∂P = a := by
    intro i
    rw [hind1 i, integral_indicator_const _ (hmeas i), smul_eq_mul, mul_one, ha]
  have hLp : ∀ i, MemLp (X i) 2 P := fun i ↦ by
    rw [hind1 i]
    exact (memLp_const 1).indicator (hmeas i).nullMeasurableSet
  have hvar : ∀ i, variance (X i) P = a * (1 - a) := by
    intro i
    have hsq : X i ^ 2 = X i := by
      funext ω
      rcases hval i ω with h | h <;> simp [h]
    rw [variance_eq_sub (hLp i), hsq]
    change ∫ ω, X i ω ∂P - (∫ ω, X i ω ∂P) ^ 2 = _
    rw [hmean i]
    ring
  -- The share of right answers.
  have hS : ∫ ω, (∑ i, X i ω) / n ∂P = a := by
    have h := MathlibExt.Probability.integral_sample_mean hint hmean
    rw [Fintype.card_fin] at h
    exact h
  have hV : variance (fun ω ↦ (∑ i, X i ω) / n) P = a * (1 - a) / n := by
    have h := MathlibExt.Probability.variance_sample_mean hLp hind hvar
    rw [Fintype.card_fin] at h
    exact h
  refine ⟨⟨hS, hV⟩, fun k p hk hap ↦ ?_⟩
  have hk1 : (0 : ℝ) < k - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk0 : (0 : ℝ) < k := by linarith
  set Y : Ω → ℝ := fun ω ↦ (∑ i, X i ω) / n with hY
  have hYm : AEStronglyMeasurable Y P :=
    ((Finset.measurable_sum _ fun i _ ↦ hX i).div_const _).aestronglyMeasurable
  have hYint : Integrable Y P :=
    (integrable_finsetSum _ fun i _ ↦ hint i).div_const _
  have hform : (fun ω ↦ (k * Y ω - 1) / (k - 1)) =
      fun ω ↦ (k / (k - 1)) * Y ω + -(1 / (k - 1)) := by
    funext ω
    field_simp
    ring
  have hvarY : variance (fun ω ↦ (k * Y ω - 1) / (k - 1)) P =
      (k / (k - 1)) ^ 2 * (a * (1 - a)) / n := by
    rw [hform, variance_const_mul_add_const hYm, hV]
    ring
  have hmeanY : ∫ ω, (k * Y ω - 1) / (k - 1) ∂P = p := by
    rw [hform, integral_const_mul_add_const hYint, hS, hap, rightProb]
    field_simp
    ring
  refine ⟨hmeanY, hvarY, ?_⟩
  rw [hvarY, hap, rightProb]
  field_simp
  ring

/-- **For $k \ge 2$ and $n > 0$, the number $V = (1 - p)(p + 1/(k - 1))/n$ is $1 + 1/((k - 1)p)$
times $p(1 - p)/n$ when $p \ne 0$, it is $p(1 - p)/m$ with $m = np/(p + 1/(k - 1))$ when $p > 0$,
and $m < n$ when $p \ge 0$; for every natural number $k$ and all real $p_1$ and $p_2$, the
difference of the two expressions $p_i + (1 - p_i)/k$ is $(1 - 1/k)(p_1 - p_2)$, and
$0 < 1 - 1/k < 1$ when $k \ge 2$.** Let $k \in \mathbb N$ and $n, p \in \mathbb R$. Let $k \ge 2$,
$0 \le p \le 1$ and $n \ge 1$ an integer. For $n$ independent right-answer indicators, each with
probability $p + (1 - p)/k$, $V$ is the variance of the corrected estimate, and $p(1 - p)/n$ is the
variance of the share of right answers to $n$ independent open questions, each right with
probability $p$. Then:

1. if $k \ge 2$, $n > 0$ and $p \ne 0$, then
   $(1 - p)(p + 1/(k - 1))/n = (1 + 1/((k - 1)p)) \cdot p(1 - p)/n$;
2. if $k \ge 2$, $n > 0$ and $p > 0$, then, with $m = np/(p + 1/(k - 1))$,
   $p(1 - p)/m = (1 - p)(p + 1/(k - 1))/n$;
3. if $k \ge 2$, $n > 0$ and $p \ge 0$, then $np/(p + 1/(k - 1)) < n$;
4. for all $p_1, p_2 \in \mathbb R$,
   $(p_1 + (1 - p_1)/k) - (p_2 + (1 - p_2)/k) = (1 - 1/k)(p_1 - p_2)$;
5. if $k \ge 2$, then $0 < 1 - 1/k < 1$.

For $0 < p < 1$ and an integer $n \ge 1$, the number $m$ of item 2 is an effective number of open
questions: with the independent indicators above, the $n$ questions with $k$ options are worth $m$
open questions in the sense of the variance. When $m$ is not an integer, it is not the size of an
actual set of independent questions, and equal variances do not mean equal laws. When $k \ge 1$ and
$p_1, p_2 \in [0, 1]$, the two expressions of item 4 are probabilities of a right answer; for
$k \ge 2$ they are in the same order as $p_1$ and $p_2$, with a smaller gap when $p_1 \ne p_2$.

Source: derived here. -/
theorem guessing_cost (k : ℕ) (n p : ℝ) :
    (2 ≤ k → 0 < n → p ≠ 0 →
      (1 - p) * (p + 1 / (k - 1)) / n = (1 + 1 / ((k - 1) * p)) * (p * (1 - p) / n)) ∧
    (2 ≤ k → 0 < n → 0 < p →
      p * (1 - p) / (n * p / (p + 1 / (k - 1))) = (1 - p) * (p + 1 / (k - 1)) / n) ∧
    (2 ≤ k → 0 < n → 0 ≤ p → n * p / (p + 1 / (k - 1)) < n) ∧
    (∀ p₁ p₂ : ℝ, rightProb k p₁ - rightProb k p₂ = (1 - 1 / k) * (p₁ - p₂)) ∧
    (2 ≤ k → 0 < 1 - 1 / (k : ℝ) ∧ 1 - 1 / (k : ℝ) < 1) := by
  have hk1 : 2 ≤ k → (0 : ℝ) < k - 1 := fun hk ↦ by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  refine ⟨fun hk hn hp ↦ ?_, fun hk hn hp ↦ ?_, fun hk hn hp ↦ ?_, fun p₁ p₂ ↦ ?_, fun hk ↦ ?_⟩
  · have := hk1 hk
    field_simp
  · have := hk1 hk
    have hq : 0 < p * (k - 1) + 1 := by positivity
    field_simp
  · have := hk1 hk
    have hq : 0 < p + 1 / (k - 1) := by positivity
    rw [div_lt_iff₀ hq]
    have : 0 < n * (1 / (k - 1)) := by positivity
    nlinarith
  · simp only [rightProb]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have : (0 : ℝ) < k := by exact_mod_cast hkpos
      field_simp
      ring
  · have := hk1 hk
    have hk0 : (0 : ℝ) < k := by linarith
    constructor
    · rw [sub_pos, div_lt_one hk0]
      linarith
    · have : 0 < 1 / (k : ℝ) := by positivity
      linarith

/-- **A uniform guess among $r$ options, one of them right, with score $1$ for a right answer
and $-\lambda$ for a wrong one, has mean score $(1 - \lambda(r - 1))/r$; with $\lambda = 1/(k - 1)$
for $k \ge 2$ and $r \le k$ this is $(k - r)/(r(k - 1))$, which is $0$ if and only if $r = k$ and
positive if $r < k$.** Let $(\Omega, P)$ be a measure space, $r \in \mathbb N$, $G$ a measurable
random variable with values in $\{0, \dots, r - 1\}$ with $P(G = j) = 1/r$ for every $j$,
$c \in \{0, \dots, r - 1\}$ the right option and $\lambda \in \mathbb R$, and let the score be $1$
if $G = c$ and $-\lambda$ otherwise. Then:

1. the mean score is $(1 - \lambda(r - 1))/r$;
2. for every $k \ge 2$ with $r \le k$ and $\lambda = 1/(k - 1)$, the mean score is
   $(k - r)/(r(k - 1))$; it is $0$ if and only if $r = k$, and it is positive if $r < k$.

Source: derived here. -/
theorem integral_penalty_score {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {r : ℕ}
    {G : Ω → Fin r} (hG : Measurable G) (hunif : ∀ j, P.real {ω | G ω = j} = 1 / r) (c : Fin r)
    (pen : ℝ) :
    ∫ ω, (if G ω = c then (1 : ℝ) else -pen) ∂P = (1 - pen * (r - 1)) / r ∧
    ∀ k : ℕ, 2 ≤ k → r ≤ k →
      ∫ ω, (if G ω = c then (1 : ℝ) else -(1 / (k - 1))) ∂P = (k - r) / (r * (k - 1)) ∧
      (∫ ω, (if G ω = c then (1 : ℝ) else -(1 / (k - 1))) ∂P = 0 ↔ r = k) ∧
      (r < k → 0 < ∫ ω, (if G ω = c then (1 : ℝ) else -(1 / (k - 1))) ∂P) := by
  have hr : r ≠ 0 := fun h ↦ (h ▸ c).elim0
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_of_uniform hr hG hunif
  have hr0 : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hscore : ∀ q : ℝ, ∫ ω, (if G ω = c then (1 : ℝ) else -q) ∂P = (1 - q * (r - 1)) / r := by
    intro q
    rw [integral_ite_one_neg (fun ω ↦ G ω = c) (hG (measurableSet_singleton c)) q, hunif c]
    field_simp
  refine ⟨hscore pen, fun k hk hrk ↦ ?_⟩
  have hk1 : (0 : ℝ) < k - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hval : ∫ ω, (if G ω = c then (1 : ℝ) else -(1 / (k - 1))) ∂P = (k - r) / (r * (k - 1)) := by
    rw [hscore]
    field_simp
    ring
  refine ⟨hval, ?_, fun hlt ↦ ?_⟩
  · rw [hval, div_eq_zero_iff, sub_eq_zero]
    constructor
    · rintro (h | h)
      · exact_mod_cast h.symm
      · exfalso
        have : (0 : ℝ) < r * (k - 1) := by positivity
        linarith
    · intro h
      left
      rw [h]
  · rw [hval]
    have : (r : ℝ) < k := by exact_mod_cast hlt
    apply div_pos (by linarith)
    positivity

end MathlibExt.Probability.Statistics.GuessingAmongOptions
