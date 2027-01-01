/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.ExactTests.BinomialTest

/-!
# A set of problems tested twice

A model fails some problems of a fixed set, is changed, and is tested again; some of the failed
problems are now solved. Did the change help? Here $N$ fixed problems have unequal difficulties: the
model solves the problem $x$ with probability $p(x)$ in the first test and $q(x)$ in the second,
every answer independently of all others. A problem is gained when it fails the first test and is
solved in the second, and lost in the other case. Nothing changed means $q = p$, with independent
answers.

* `outcomeLaw`, `twoTestsLaw`: the law of the two answers to one problem, and of all answers.
* `gainCount`, `lossCount`: the numbers $G$ of gained and $L$ of lost problems.
* `integral_gainShare_lossShare`: for weights $w$, the mean shares of gained and lost problems are
  $\sum_x w(x)(1 - p(x))q(x)$ and $\sum_x w(x)p(x)(1 - q(x))$.
* `nothing_changed`: for $q = p$ and weights of total $1$, both mean shares are $m(1 - m) - V$, with
  $m$ the mean and $V$ the variance of the success probability $p$ under the weights; among the
  problems failed first, the ratio of means of the problems solved second is $m - V/(1 - m)$ for
  $m \ne 1$,
  at most $m$ and positive exactly when some problem of positive weight has $0 < p < 1$ (for
  $w \ge 0$ and $m < 1$); among those solved first it is $m + V/m$ for $m \ne 0$.
* `gains_given_changes`: if no problem became easier, $q \le p$, then given $D = d$ the probability
  of at least $k$ gains is at most $\mathbb P(\mathrm{Bin}(d, 1/2) \ge k)$, with equality when
  $q = p$.
* `isValidPValue_gains`: if $q \le p$, the p-value $\mathbb P(\mathrm{Bin}(D, 1/2) \ge G)$ at the
  observed numbers is valid: a test that rejects when it is at most $a$, for $0 \le a \le 1$, has
  level at most $a$.
* `gains_given_changes_counterexample`: for two problems with $p = (1, 0)$ and $q = (0, 1/2)$ the
  mean falls, $\sum_x q(x) = 1/2 < 1 = \sum_x p(x)$, yet given $D = 2$ there is always at least one
  gain, against $\mathbb P(\mathrm{Bin}(2, 1/2) \ge 1) = 3/4$.

**Reading.** Take $100$ problems, $50$ with $p = 9/10$ and $50$ with $p = 3/10$, each of weight
$1/100$, so $m = 3/5$ and $V = 9/100$, and suppose that nothing changed, $q = p$ with independent
answers. In the mean, $100(1 - m) = 40$ problems fail the first test, and the ratio of means
$m - V/(1 - m) = 3/8$ of them, $15$, are solved in the second; $100(m(1 - m) - V) = 15$ problems are
gained and $15$ lost in the mean. So here $15$ gains among $40$ failed problems are what the
unchanged model gives in the mean: this number alone does not show a change, and the lost problems
must be counted too. The mean number of gains is positive even when nothing changed, as soon as some
problem has $0 < p < 1$. If no problem became easier, $q \le p$ with independent answers, the test
that compares the gains with the changes has level at most $a$: with $14$ gained and $6$ lost
problems its p-value is $\mathbb P(\mathrm{Bin}(20, 1/2) \ge 14) = 60460/2^{20} \approx 0.058$. When
only the mean did not increase, $\sum_x q(x) \le \sum_x p(x)$, the inequality given $D = d$ can
fail, as in the example with two problems, so this argument does not cover that case.

**Not claimed:** whether the level of the test can exceed $a$ when only the mean did not increase;
that the test finds small improvements; dependent answers; several changes tested at once.

## References

* Casella–Berger, equation (7.3.1) in expectation form (not read; unverified).
* Q. McNemar, *Note on the sampling error of the difference between correlated proportions or
  percentages*, Psychometrika 12 (1947), 153–157 (not read; unverified).
* E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer (2005), §4.6
  (not read; unverified).
* A. Agresti, *Categorical Data Analysis*, 3rd ed., Wiley (2013), §11.1.1 (McNemar's test:
  conditional on the number of discordant pairs, a discordant count is binomial) (not read;
  unverified).
* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, 3rd ed., Wiley,
  1968 (binomial tails) (not read; unverified).
* E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer (2005), Lemma
  3.3.1 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.Statistics.ExactTests
open MathlibExt.Probability.Statistics.MultipleTesting
open scoped unitInterval

namespace MathlibExt.Probability.Statistics.TestedTwice

/-- **Law of the two answers to one problem.** For $a, b \in [0, 1]$, the law on pairs $(c_1, c_2)$
of truth values in which $c_1$ is true with probability $a$, $c_2$ is true with probability $b$, and
the two are independent: the first and the second answer to a problem solved with probability $a$ in
the first test and $b$ in the second, true meaning solved.

Source: introduced here. -/
noncomputable def outcomeLaw (a b : I) : Measure (Bool × Bool) :=
  (bernoulliMeasure true false a).prod (bernoulliMeasure true false b)

/-- **Law of $N$ problems tested twice.** For $N \ge 0$ and $p, q$ from $\{0, \dots, N - 1\}$ to
$[0, 1]$, the product over the problems $x$ of the laws of the two answers with probabilities $p(x)$
and $q(x)$: every answer is independent of all others, the problem $x$ is solved in the first test
with probability $p(x)$ and in the second with probability $q(x)$.

Source: introduced here. -/
noncomputable def twoTestsLaw {N : ℕ} (p q : Fin N → I) : Measure (Fin N → Bool × Bool) :=
  Measure.pi fun x ↦ outcomeLaw (p x) (q x)

/-- **Number of gained problems.** For the answers of $N$ problems in two tests, the number of
problems that fail the first test and are solved in the second.

Source: introduced here. -/
def gainCount {N : ℕ} (ω : Fin N → Bool × Bool) : ℕ := #{x | ω x = (false, true)}

/-- **Number of lost problems.** For the answers of $N$ problems in two tests, the number of
problems that are solved in the first test and fail the second.

Source: introduced here. -/
def lossCount {N : ℕ} (ω : Fin N → Bool × Bool) : ℕ := #{x | ω x = (true, false)}

/-- **The law of the two answers to one problem is a probability measure.** For probabilities
$a, b \in [0, 1]$ of a right answer in the first and in the second test, the joint law of the two
answers has total mass $1$.

Source: introduced here. -/
instance isProbabilityMeasure_outcomeLaw (a b : I) : IsProbabilityMeasure (outcomeLaw a b) := by
  unfold outcomeLaw; infer_instance

/-- **The law of the two tests is a probability measure.** For $N \ge 0$ problems and
probabilities $p_i, q_i \in [0, 1]$ of a right answer to problem $i$ in the first and in the second
test, the joint law of all the answers, independent over the problems, has total mass $1$.

Source: introduced here. -/
instance isProbabilityMeasure_twoTestsLaw {N : ℕ} (p q : Fin N → I) :
    IsProbabilityMeasure (twoTestsLaw p q) := by
  unfold twoTestsLaw; infer_instance

/-! ### Masses of single outcomes -/

-- The mass of one outcome of one problem.
private noncomputable def outcomeMass (a b : I) (o : Bool × Bool) : ℝ :=
  (if o.1 then (a : ℝ) else 1 - a) * (if o.2 then (b : ℝ) else 1 - b)

-- The probability of one value of a Bernoulli law.
private theorem bernoulli_real_singleton (a : I) (c : Bool) :
    (bernoulliMeasure true false a).real {c} = if c then (a : ℝ) else 1 - a := by
  cases c
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp)
      (by simp)]
    simp
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp)
      (by simp)]
    simp

-- The probability of one outcome of one problem.
private theorem outcomeLaw_real_singleton (a b : I) (o : Bool × Bool) :
    (outcomeLaw a b).real {o} = outcomeMass a b o := by
  rw [outcomeLaw, ← Set.singleton_prod_singleton (a := o.1) (b := o.2),
    measureReal_prod_prod, bernoulli_real_singleton, bernoulli_real_singleton]
  rfl

-- The probability of one configuration of outcomes is the product of the masses.
private theorem twoTestsLaw_real_singleton {N : ℕ} (p q : Fin N → I) (ω : Fin N → Bool × Bool) :
    (twoTestsLaw p q).real {ω} = ∏ x, outcomeMass (p x) (q x) (ω x) := by
  rw [twoTestsLaw, ← Set.univ_pi_singleton, measureReal_def, Measure.pi_pi,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [← measureReal_def, outcomeLaw_real_singleton]

-- The probability of a set as a finite sum of products.
private theorem twoTestsLaw_real_eq_sum {N : ℕ} (p q : Fin N → I) (A : Set (Fin N → Bool × Bool))
    [DecidablePred (· ∈ A)] :
    (twoTestsLaw p q).real A = ∑ ω, if ω ∈ A then ∏ x, outcomeMass (p x) (q x) (ω x) else 0 := by
  classical
  have h := sum_measureReal_singleton (μ := twoTestsLaw p q) (Finset.univ.filter (· ∈ A))
  rw [Finset.coe_filter_univ, Set.ofPred_mem_eq] at h
  rw [← h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs <;> simp [twoTestsLaw_real_singleton]

/-! ### Mean shares of gained and lost problems -/

-- The probability that the problem `x` has the outcome `o`.
private theorem twoTestsLaw_real_eval {N : ℕ} (p q : Fin N → I) (x : Fin N) (o : Bool × Bool) :
    (twoTestsLaw p q).real {ω | ω x = o} = outcomeMass (p x) (q x) o := by
  have h := (measurePreserving_eval (fun x ↦ outcomeLaw (p x) (q x)) x).measure_preimage
    (s := {o}) (measurableSet_singleton o).nullMeasurableSet
  rw [← outcomeLaw_real_singleton, measureReal_def, measureReal_def, ← h]
  rfl

-- The mean of a weighted share of problems with the outcome `o`.
private theorem integral_share {N : ℕ} (p q : Fin N → I) (w : Fin N → ℝ) (o : Bool × Bool) :
    ∫ ω, ∑ x, w x * (if ω x = o then 1 else 0) ∂twoTestsLaw p q =
      ∑ x, w x * outcomeMass (p x) (q x) o := by
  rw [integral_finsetSum _ fun x _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_const_mul, ← twoTestsLaw_real_eval]
  congr 1
  have : (fun ω : Fin N → Bool × Bool ↦ if ω x = o then (1 : ℝ) else 0) =
      Set.indicator {ω | ω x = o} 1 := by
    ext ω; simp [Set.indicator]
  rw [this, integral_indicator_one MeasurableSet.of_discrete]

/-- **For $N$ problems tested twice with independent answers and real weights $w$, the means of the
weighted shares of gained and lost problems are $\sum_x w(x)(1 - p(x))q(x)$ and
$\sum_x w(x)p(x)(1 - q(x))$.** Let $N \ge 0$, and for each of $N$ fixed problems $x$ let
$p(x), q(x) \in [0, 1]$ be the probabilities that the model solves $x$ in the first and in the
second test. Under the law of the two tests every answer is independent of all others: the problem
$x$ is solved in the first test with probability $p(x)$ and in the second with probability $q(x)$. A
problem is gained when it fails the first test and is solved in the second, and lost in the other
case; $G$ and $L$ are the numbers of gained and lost problems, and $D = G + L$ the number of changed
ones. For real weights $w(x)$, the weighted share of gained problems is
$\sum_x w(x) [x \text{ gained}]$ and that of lost problems $\sum_x w(x) [x \text{ lost}]$, where
$[\cdot]$ is $1$ when true and $0$ otherwise. Then their means are

1. $\sum_x w(x)\,(1 - p(x))\,q(x)$ for the gained problems;
2. $\sum_x w(x)\,p(x)\,(1 - q(x))$ for the lost problems.

Source: derived here. -/
theorem integral_gainShare_lossShare {N : ℕ} (p q : Fin N → I) (w : Fin N → ℝ) :
    ∫ ω, ∑ x, w x * (if ω x = (false, true) then 1 else 0) ∂twoTestsLaw p q =
        ∑ x, w x * ((1 - p x) * q x) ∧
      ∫ ω, ∑ x, w x * (if ω x = (true, false) then 1 else 0) ∂twoTestsLaw p q =
        ∑ x, w x * (p x * (1 - q x)) := by
  rw [integral_share, integral_share]
  simp [outcomeMass]

/-- **For $N$ problems tested twice with $q = p$ and independent answers, and real weights $w$ of
total $1$, both mean weighted shares of gained and lost problems are $m(1 - m) - V$, with $m =
\sum_x w(x)p(x)$ and $V = \sum_x w(x)(p(x) - m)^2$; the ratio $\sum_x w(x)(1 - p(x))p(x) / \sum_x
w(x)(1 - p(x))$ is $m - V/(1 - m)$ for $m \ne 1$, at most $m$ and positive if and only if some
problem of positive weight has $0 < p < 1$ (for $w \ge 0$ and $m < 1$), and $\sum_x w(x)p(x)^2 /
\sum_x w(x)p(x) = m + V/m$ for $m \ne 0$.** Let $N \ge 0$ and $p$ from $\{0, \dots, N - 1\}$ to $[0,
1]$, and suppose that nothing changed: under the law of the two tests every answer is independent of
all others and the problem $x$ is solved with probability $p(x)$ in each test. A problem is gained
when it fails the first test and is solved in the second, and lost in the other case. Let $w(x)$ be
real weights with $\sum_x w(x) = 1$, $m = \sum_x w(x)p(x)$ the mean and $V = \sum_x w(x)(p(x) -
m)^2$ the variance of the success probability under the weights. Then:

1. the mean of the weighted share $\sum_x w(x)[x \text{ gained}]$ of gained problems is
   $m(1 - m) - V$;
2. the mean of the weighted share of lost problems is $m(1 - m) - V$;
3. if $m \ne 1$, $\sum_x w(x)(1 - p(x))p(x) \big/ \sum_x w(x)(1 - p(x)) = m - V/(1 - m)$: the ratio
   of the mean share of problems failed first and solved second to the mean share of problems failed
   first;
4. if $w \ge 0$ and $m < 1$, then $m - V/(1 - m) \le m$, and $m - V/(1 - m) > 0$ if and only if some
   problem $x$ has $w(x) > 0$ and $0 < p(x) < 1$;
5. if $m \ne 0$, $\sum_x w(x)p(x)^2 \big/ \sum_x w(x)p(x) = m + V/m$: the ratio of the mean share of
   problems solved in both tests to the mean share solved first.

Source: derived here. For $w \ge 0$, the identity $\sum_x w(x)p(x)^2 = V + m^2$ behind items 1, 2
and 5 also follows from the decomposition of the mean squared error into variance and squared bias,
for a problem drawn with the weights $w$, the estimate $p$ and the target $0$: G. Casella and R. L.
Berger, *Statistical Inference*, 2nd ed., Duxbury, 2002, equation (7.3.1) in expectation form (not
read; unverified). -/
theorem nothing_changed {N : ℕ} (p : Fin N → I) (w : Fin N → ℝ) (hw1 : ∑ x, w x = 1) :
    let m := ∑ x, w x * p x
    let V := ∑ x, w x * (p x - m) ^ 2
    (∫ ω, ∑ x, w x * (if ω x = (false, true) then 1 else 0) ∂twoTestsLaw p p =
        m * (1 - m) - V) ∧
    (∫ ω, ∑ x, w x * (if ω x = (true, false) then 1 else 0) ∂twoTestsLaw p p =
        m * (1 - m) - V) ∧
    (m ≠ 1 → (∑ x, w x * ((1 - p x) * p x)) / (∑ x, w x * (1 - p x)) = m - V / (1 - m)) ∧
    ((∀ x, 0 ≤ w x) → m < 1 → m - V / (1 - m) ≤ m ∧
      (0 < m - V / (1 - m) ↔ ∃ x, 0 < w x ∧ 0 < (p x : ℝ) ∧ (p x : ℝ) < 1)) ∧
    (m ≠ 0 → (∑ x, w x * (p x * p x)) / (∑ x, w x * p x) = m + V / m) := by
  intro m V
  -- the second moment is the variance plus the squared mean
  have hV : V = ∑ x, w x * (p x * p x) - m ^ 2 := by
    have : V = ∑ x, w x * (p x * p x) - 2 * m * ∑ x, w x * p x + m ^ 2 * ∑ x, w x := by
      simp only [V, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [this, hw1]; ring
  have h1 : ∑ x, w x * ((1 - p x) * p x) = m * (1 - m) - V := by
    rw [hV]
    have : ∑ x, w x * ((1 - p x) * p x) = ∑ x, w x * p x - ∑ x, w x * (p x * p x) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [this]; ring
  have h2 : ∑ x, w x * (1 - p x) = 1 - m := by
    have : ∑ x, w x * (1 - p x) = ∑ x, w x - ∑ x, w x * p x := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [this, hw1]
  have hgl := integral_gainShare_lossShare p p w
  refine ⟨hgl.1.trans h1, hgl.2.trans ?_, fun hm ↦ ?_, fun hw hm ↦ ?_, fun hm ↦ ?_⟩
  · rw [← h1]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  · have : 1 - m ≠ 0 := sub_ne_zero.2 (Ne.symm hm)
    rw [h1, h2]; field_simp
  · have h1m : 0 < 1 - m := by linarith
    have hV0 : 0 ≤ V := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw x) (sq_nonneg _)
    have hrate : m - V / (1 - m) = (∑ x, w x * ((1 - p x) * p x)) / (1 - m) := by
      rw [h1]; field_simp
    refine ⟨by linarith [div_nonneg hV0 h1m.le], ?_⟩
    rw [hrate, div_pos_iff_of_pos_right h1m]
    have hterm : ∀ x, 0 ≤ w x * ((1 - p x) * p x) := fun x ↦
      mul_nonneg (hw x) (mul_nonneg (by linarith [(p x).2.2]) (p x).2.1)
    constructor
    · intro h
      by_contra hne
      push Not at hne
      have : ∀ x ∈ Finset.univ, w x * ((1 - p x) * p x) = 0 := by
        intro x _
        rcases (hw x).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul]
        rcases (p x).2.1.eq_or_lt with hp0 | hp0
        · rw [← hp0]; ring
        have hp1 : (p x : ℝ) = 1 := le_antisymm (p x).2.2 (hne x h0 hp0)
        rw [hp1]; ring
      rw [Finset.sum_eq_zero this] at h
      exact lt_irrefl 0 h
    · rintro ⟨x, hwx, hp0, hp1⟩
      exact lt_of_lt_of_le (mul_pos hwx (mul_pos (by linarith) hp0))
        (Finset.single_le_sum (fun y _ ↦ hterm y) (Finset.mem_univ x))
  · have hsq : ∑ x, w x * (p x * p x) = V + m ^ 2 := by rw [hV]; ring
    change (∑ x, w x * (p x * p x)) / m = m + V / m
    rw [hsq]; field_simp; ring

/-! ### Gains given the number of changes, by induction over the problems -/

-- The weight of a configuration of outcomes.
private noncomputable def weight {N : ℕ} (p q : Fin N → I) (ω : Fin N → Bool × Bool) : ℝ :=
  ∏ x, outcomeMass (p x) (q x) (ω x)

-- The total weight of the configurations with `d` changes and at least `k` gains.
private noncomputable def tailSum {N : ℕ} (p q : Fin N → I) (d k : ℕ) : ℝ :=
  ∑ ω, if gainCount ω + lossCount ω = d ∧ k ≤ gainCount ω then weight p q ω else 0

-- The mass of an outcome is nonnegative.
private theorem outcomeMass_nonneg (a b : I) (o : Bool × Bool) : 0 ≤ outcomeMass a b o := by
  unfold outcomeMass
  have := a.2.1; have := a.2.2; have := b.2.1; have := b.2.2
  apply mul_nonneg <;> split_ifs <;> linarith

-- The weight of a configuration is nonnegative.
private theorem weight_nonneg {N : ℕ} (p q : Fin N → I) (ω : Fin N → Bool × Bool) :
    0 ≤ weight p q ω :=
  Finset.prod_nonneg fun _ _ ↦ outcomeMass_nonneg _ _ _

-- The tail sums decrease in `k`.
private theorem tailSum_succ_le {N : ℕ} (p q : Fin N → I) (d k : ℕ) :
    tailSum p q d (k + 1) ≤ tailSum p q d k := by
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases h : gainCount ω + lossCount ω = d ∧ k + 1 ≤ gainCount ω
  · have h' : gainCount ω + lossCount ω = d ∧ k ≤ gainCount ω := ⟨h.1, by omega⟩
    simp only [h, h', le_refl]
  · simp only [h, ite_false]; split_ifs
    · exact weight_nonneg p q ω
    · exact le_rfl

-- Counts and weight of a configuration with one more problem in front.
private theorem gainCount_cons {N : ℕ} (o : Bool × Bool) (ω : Fin N → Bool × Bool) :
    gainCount (Fin.cons o ω : Fin (N + 1) → Bool × Bool) =
      (if o = (false, true) then 1 else 0) + gainCount ω := by
  unfold gainCount
  rw [Fin.card_filter_univ_succ']
  simp

-- The number of losses with one more problem in front.
private theorem lossCount_cons {N : ℕ} (o : Bool × Bool) (ω : Fin N → Bool × Bool) :
    lossCount (Fin.cons o ω : Fin (N + 1) → Bool × Bool) =
      (if o = (true, false) then 1 else 0) + lossCount ω := by
  unfold lossCount
  rw [Fin.card_filter_univ_succ']
  simp

-- The weight with one more problem in front.
private theorem weight_cons {N : ℕ} (p q : Fin (N + 1) → I) (o : Bool × Bool)
    (ω : Fin N → Bool × Bool) :
    weight p q (Fin.cons o ω) = outcomeMass (p 0) (q 0) o *
      weight (fun x ↦ p x.succ) (fun x ↦ q x.succ) ω := by
  unfold weight
  rw [Fin.prod_univ_succ]
  simp

-- The tail sums split over the outcome of the first problem.
private theorem tailSum_split {N : ℕ} (p q : Fin (N + 1) → I) (d k : ℕ) :
    tailSum p q d k = ∑ o : Bool × Bool, outcomeMass (p 0) (q 0) o *
      ∑ ω : Fin N → Bool × Bool,
        if (if o = (false, true) then 1 else 0) + gainCount ω +
            ((if o = (true, false) then 1 else 0) + lossCount ω) = d ∧
          k ≤ (if o = (false, true) then 1 else 0) + gainCount ω
        then weight (fun x ↦ p x.succ) (fun x ↦ q x.succ) ω else 0 := by
  unfold tailSum
  rw [← (Fin.consEquiv fun _ : Fin (N + 1) ↦ Bool × Bool).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Fin.consEquiv_apply, gainCount_cons, lossCount_cons, weight_cons, mul_ite, mul_zero]

-- A tail sum with shifted counts.
private theorem tailSum_shift {N : ℕ} (p q : Fin N → I) (a b d k : ℕ) :
    (∑ ω : Fin N → Bool × Bool, if a + gainCount ω + (b + lossCount ω) = d ∧
        k ≤ a + gainCount ω then weight p q ω else 0) =
      if a + b ≤ d then tailSum p q (d - (a + b)) (k - a) else 0 := by
  split_ifs with h
  · unfold tailSum
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    refine if_congr ?_ rfl rfl
    omega
  · refine Finset.sum_eq_zero fun ω _ ↦ ?_
    simp only [show ¬(a + gainCount ω + (b + lossCount ω) = d ∧ k ≤ a + gainCount ω) by omega,
      ite_false]

-- The recursion of the tail sums over the first problem.
private theorem tailSum_succ {N : ℕ} (p q : Fin (N + 1) → I) (d k : ℕ) :
    tailSum p q d k =
      (outcomeMass (p 0) (q 0) (true, true) + outcomeMass (p 0) (q 0) (false, false)) *
          tailSum (fun x ↦ p x.succ) (fun x ↦ q x.succ) d k +
        (if d = 0 then 0 else
          outcomeMass (p 0) (q 0) (false, true) *
              tailSum (fun x ↦ p x.succ) (fun x ↦ q x.succ) (d - 1) (k - 1) +
            outcomeMass (p 0) (q 0) (true, false) *
              tailSum (fun x ↦ p x.succ) (fun x ↦ q x.succ) (d - 1) k) := by
  rw [tailSum_split, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  simp only [Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, and_false, false_and,
    and_self, ite_true, ite_false, tailSum_shift]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp
    ring
  · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simp
    ring

-- The fair binomial tails: `B(d + 1, k + 1) = (B(d, k) + B(d, k + 1)) / 2`.
private theorem binomTail_half_succ (d k : ℕ) :
    binomTail (d + 1) (k + 1) (1 / 2) =
      (binomTail d k (1 / 2) + binomTail d (k + 1) (1 / 2)) / 2 := by
  rw [binomTail_succ_trials]
  have hmass : (d.choose k : ℝ) * (1 / 2) ^ k * (1 - 1 / 2) ^ (d - k) =
      binomTail d k (1 / 2) - binomTail d (k + 1) (1 / 2) := by
    rcases le_or_gt k d with hkd | hkd
    · rw [binomTail_eq_mass_add_of_le hkd]; ring
    · rw [binomTail_of_lt hkd, binomTail_of_lt (by omega), Nat.choose_eq_zero_of_lt hkd]
      simp
  rw [hmass]
  ring

-- With no problem the only configuration has no change.
private theorem tailSum_zero (p q : Fin 0 → I) (d k : ℕ) :
    tailSum p q d k = if d = 0 ∧ k = 0 then 1 else 0 := by
  unfold tailSum
  rw [Fintype.sum_unique]
  simp [gainCount, lossCount, weight, eq_comm]

-- The gains given the changes, as tail sums: no problem became easier.
private theorem tailSum_le (N : ℕ) (p q : Fin N → I) (hqp : ∀ x, (q x : ℝ) ≤ p x) (d k : ℕ) :
    tailSum p q d k ≤ binomTail d k (1 / 2) * tailSum p q d 0 := by
  induction N generalizing d k with
  | zero =>
    rw [tailSum_zero, tailSum_zero]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp [binomTail_zero]
      · simp [hk.ne', binomTail_of_lt hk]
    · simp [hd.ne']
  | succ N ih =>
    set p' : Fin N → I := fun x ↦ p x.succ
    set q' : Fin N → I := fun x ↦ q x.succ
    have ih' := ih p' q' (fun x ↦ hqp x.succ)
    set sg := outcomeMass (p 0) (q 0) (true, true) + outcomeMass (p 0) (q 0) (false, false)
    set gm := outcomeMass (p 0) (q 0) (false, true)
    set lm := outcomeMass (p 0) (q 0) (true, false)
    have hsg : 0 ≤ sg := add_nonneg (outcomeMass_nonneg _ _ _) (outcomeMass_nonneg _ _ _)
    have hgm : 0 ≤ gm := outcomeMass_nonneg _ _ _
    have hgl : gm ≤ lm := by
      simp only [gm, lm, outcomeMass, ite_false, ite_true, Bool.false_eq_true]
      have := hqp 0
      nlinarith
    rw [tailSum_succ p q d k, tailSum_succ p q d 0]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      simp only [ite_true, add_zero]
      have := ih' 0 k
      nlinarith
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, Nat.zero_sub]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp [binomTail_zero]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have h1 := ih' (d' + 1) (k' + 1)
      have h2 := ih' d' k'
      have h3 := ih' d' (k' + 1)
      have hmono := tailSum_succ_le p' q' d' k'
      have hT0 : 0 ≤ tailSum p' q' d' (k' + 1) :=
        Finset.sum_nonneg fun ω _ ↦ by split_ifs; exacts [weight_nonneg _ _ _, le_rfl]
      have hpair : gm * tailSum p' q' d' k' + lm * tailSum p' q' d' (k' + 1) ≤
          (gm + lm) / 2 * (tailSum p' q' d' k' + tailSum p' q' d' (k' + 1)) := by
        nlinarith
      have hB := binomTail_half_succ d' k'
      have hgl0 : 0 ≤ (gm + lm) / 2 := by linarith
      calc sg * tailSum p' q' (d' + 1) (k' + 1) +
            (gm * tailSum p' q' d' k' + lm * tailSum p' q' d' (k' + 1))
          ≤ sg * (binomTail (d' + 1) (k' + 1) (1 / 2) * tailSum p' q' (d' + 1) 0) +
            (gm + lm) / 2 * (binomTail d' k' (1 / 2) * tailSum p' q' d' 0 +
              binomTail d' (k' + 1) (1 / 2) * tailSum p' q' d' 0) := by
            gcongr
            exact hpair.trans (mul_le_mul_of_nonneg_left (add_le_add h2 h3) hgl0)
        _ = binomTail (d' + 1) (k' + 1) (1 / 2) * (sg * tailSum p' q' (d' + 1) 0 +
            (gm * tailSum p' q' d' 0 + lm * tailSum p' q' d' 0)) := by
            rw [hB]; ring

-- The gains given the changes, as tail sums: nothing changed.
private theorem tailSum_eq (N : ℕ) (p : Fin N → I) (d k : ℕ) :
    tailSum p p d k = binomTail d k (1 / 2) * tailSum p p d 0 := by
  induction N generalizing d k with
  | zero =>
    rw [tailSum_zero, tailSum_zero]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp [binomTail_zero]
      · simp [hk.ne', binomTail_of_lt hk]
    · simp [hd.ne']
  | succ N ih =>
    set p' : Fin N → I := fun x ↦ p x.succ
    have ih' := ih p'
    have hgl : outcomeMass (p 0) (p 0) (false, true) = outcomeMass (p 0) (p 0) (true, false) := by
      simp only [outcomeMass, ite_false, ite_true, Bool.false_eq_true]; ring
    rw [tailSum_succ p p d k, tailSum_succ p p d 0, hgl]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      simp only [ite_true, add_zero]
      rw [ih' 0 k]; ring
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, Nat.zero_sub]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp [binomTail_zero]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [ih' (d' + 1) (k' + 1), ih' d' k', ih' d' (k' + 1), binomTail_half_succ d' k']
      ring

-- The probability of `d` changes and at least `k` gains as a tail sum.
private theorem real_tail_eq_tailSum {N : ℕ} (p q : Fin N → I) (d k : ℕ) :
    (twoTestsLaw p q).real {ω | gainCount ω + lossCount ω = d ∧ k ≤ gainCount ω} =
      tailSum p q d k := by
  classical
  rw [twoTestsLaw_real_eq_sum]
  rfl

-- The probability of `d` changes as a tail sum.
private theorem real_changes_eq_tailSum {N : ℕ} (p q : Fin N → I) (d : ℕ) :
    (twoTestsLaw p q).real {ω | gainCount ω + lossCount ω = d} = tailSum p q d 0 := by
  classical
  rw [twoTestsLaw_real_eq_sum]
  unfold tailSum
  refine Finset.sum_congr rfl fun ω _ ↦ if_congr ?_ rfl rfl
  simp

/-- **For $N$ problems tested twice with independent answers, if $q(x) \le p(x)$ for every problem
then, given $d$ changed problems, the probability of at least $k$ gains is at most
$\mathbb P(\mathrm{Bin}(d, 1/2) \ge k)$, as
$\mathbb P(D = d, G \ge k) \le \mathbb P(\mathrm{Bin}(d, 1/2) \ge k)\,\mathbb P(D = d)$, with
equality when $q = p$.** Let $N \ge 0$, and for each of $N$ fixed problems $x$ let
$p(x), q(x) \in [0, 1]$ be the probabilities that the model solves $x$ in the first and in the
second test. Under the law of the two tests every answer is independent of all others: the problem
$x$ is solved in the first test with probability $p(x)$ and in the second with probability $q(x)$. A
problem is gained when it fails the first test and is solved in the second, and lost in the other
case; $G$ and $L$ are the numbers of gained and lost problems, and $D = G + L$ the number of changed
ones. For natural numbers $d$ and $k$, let $B(d, k) = \sum_{j = k}^{d} \binom{d}{j} 2^{-d}$ be the
probability that a binomial variable with $d$ trials of success probability $1/2$ is at least $k$.
Then:

1. if $q(x) \le p(x)$ for every problem $x$ (no problem became easier), then
   $\mathbb P(D = d,\ G \ge k) \le B(d, k)\, \mathbb P(D = d)$;
2. if $q = p$, then $\mathbb P(D = d,\ G \ge k) = B(d, k)\, \mathbb P(D = d)$.

When $\mathbb P(D = d) > 0$, item 1 says that the conditional probability of at least $k$ gains
given $d$ changes is at most $B(d, k)$, and item 2 that given $D = d$ the number of gains has the
binomial law with $d$ trials of success probability $1/2$.

Source: derived here, except for problems with the same probabilities, $p(x) = p$ and $q(x) = q$ for
every $x$, whose answers are $N$ independent draws of the four outcomes of a problem. For $q = p$
and $0 < p < 1$, item 2 also follows from the conditional binomial law of the number of gains given
the number of changes: A. Agresti, *Categorical Data Analysis*, 3rd ed., Wiley (2013), §11.1.1
(McNemar's test: conditional on the number of discordant pairs, a discordant count is binomial) (not
read; unverified). For $q \le p$ and $(1 - p)q + p(1 - q) > 0$, item 1 also follows from the same
law, with the parameter $(1 - p)q/((1 - p)q + p(1 - q)) \le 1/2$, and the monotonicity of the
binomial upper tail in its parameter: W. Feller, *An Introduction to Probability Theory and Its
Applications*, vol. I, 3rd ed., Wiley, 1968 (binomial tails) (not read; unverified). -/
theorem gains_given_changes {N : ℕ} (p q : Fin N → I) (d k : ℕ) :
    ((∀ x, (q x : ℝ) ≤ p x) →
      (twoTestsLaw p q).real {ω | gainCount ω + lossCount ω = d ∧ k ≤ gainCount ω} ≤
        binomTail d k (1 / 2) * (twoTestsLaw p q).real {ω | gainCount ω + lossCount ω = d}) ∧
    (q = p →
      (twoTestsLaw p q).real {ω | gainCount ω + lossCount ω = d ∧ k ≤ gainCount ω} =
        binomTail d k (1 / 2) * (twoTestsLaw p q).real {ω | gainCount ω + lossCount ω = d}) := by
  rw [real_tail_eq_tailSum, real_changes_eq_tailSum]
  refine ⟨fun hqp ↦ tailSum_le N p q hqp d k, fun hqp ↦ ?_⟩
  subst hqp
  exact tailSum_eq N q d k

/-- **For $N$ problems tested twice with independent answers and $q(x) \le p(x)$ for every problem,
the p-value $\mathbb P(\mathrm{Bin}(D, 1/2) \ge G)$ at the observed numbers $G$ of gains and $D$ of
changes is valid: it is at most $t$ with probability at most $t$, for every $t \in [0, 1]$.** Let
$N \ge 0$, and for each of $N$ fixed problems $x$ let $p(x), q(x) \in [0, 1]$ be the probabilities
that the model solves $x$ in the first and in the second test. Under the law of the two tests every
answer is independent of all others: the problem $x$ is solved in the first test with probability
$p(x)$ and in the second with probability $q(x)$. A problem is gained when it fails the first test
and is solved in the second, and lost in the other case; $G$ and $L$ are the numbers of gained and
lost problems, and $D = G + L$ the number of changed ones. For natural numbers $d$ and $k$, let
$B(d, k) = \sum_{j = k}^{d} \binom{d}{j} 2^{-d}$ be the probability that a binomial variable with
$d$ trials of success probability $1/2$ is at least $k$, and let the p-value be $B(D, G)$. If
$q(x) \le p(x)$ for every problem $x$, then $\mathbb P(B(D, G) \le t) \le t$ for every
$t \in [0, 1]$: the test that rejects when $B(D, G) \le a$ has level at most $a$.

Source: derived here. For $q = p$ the statement also follows from McNemar's test with a random
number of discordant pairs, applied with the conditional binomial law of the gains given the
changes: Q. McNemar, *Note on the sampling error of the difference between correlated proportions or
percentages*, Psychometrika 12 (1947), 153–157 (not read; unverified); E. L. Lehmann and J. P.
Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer (2005), §4.6 (not read; unverified).
When $p$ and $q$ are the same for all problems, it also follows from the conditional binomial law of
the number of gains given the number of changes, A. Agresti, *Categorical Data Analysis*, 3rd ed.,
Wiley (2013), §11.1.1 (McNemar's test: conditional on the number of discordant pairs, a discordant
count is binomial) (not read; unverified), and the exact binomial test of a composite one-sided
null, applied given each number of changes: E. L. Lehmann and J. P. Romano, *Testing Statistical
Hypotheses*, 3rd ed., Springer (2005), Lemma 3.3.1 (not read; unverified). -/
theorem isValidPValue_gains {N : ℕ} (p q : Fin N → I) (hqp : ∀ x, (q x : ℝ) ≤ p x) :
    IsValidPValue (twoTestsLaw p q)
      (fun ω ↦ binomTail (gainCount ω + lossCount ω) (gainCount ω) (1 / 2)) := by
  set μ := twoTestsLaw p q
  set S : (Fin N → Bool × Bool) → ℕ := fun ω ↦ gainCount ω + lossCount ω with hS
  refine isValidPValue_of_forall_cond_of_ne_zero (S := S)
    (q := fun d ω ↦ binomTail d (gainCount ω) (1 / 2)) (measurable_of_countable _)
    (ae_of_all μ fun _ ↦ rfl) fun d hd ↦ ?_
  intro t ht
  -- the levels of the tail at most `t` form an upper set
  have hanti : Antitone fun j ↦ binomTail d j (1 / 2) :=
    antitone_nat_of_succ_le fun j ↦ binomTail_succ_le d j (by norm_num) (by norm_num)
  have hA : IsUpperSet {j : ℕ | binomTail d j (1 / 2) ≤ t} := fun _ _ hab h ↦ (hanti hab).trans h
  have hSd : MeasurableSet (S ⁻¹' {d}) := measurableSet_preimage (measurable_of_countable _)
    (measurableSet_singleton d)
  rcases hA.eq_empty_or_Ici with hE | ⟨k, hk⟩
  · have : {ω : Fin N → Bool × Bool | binomTail d (gainCount ω) (1 / 2) ≤ t} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have : gainCount ω ∈ {j : ℕ | binomTail d j (1 / 2) ≤ t} := h
      rw [hE] at this
      exact this
    rw [this, measure_empty]
    exact zero_le
  · have hkt : binomTail d k (1 / 2) ≤ t := by
      have : k ∈ {j : ℕ | binomTail d j (1 / 2) ≤ t} := by rw [hk]; exact Set.mem_Ici.2 le_rfl
      exact this
    have hset : {ω : Fin N → Bool × Bool | binomTail d (gainCount ω) (1 / 2) ≤ t} =
        {ω | k ≤ gainCount ω} := by
      ext ω
      have : (gainCount ω ∈ {j : ℕ | binomTail d j (1 / 2) ≤ t}) ↔ gainCount ω ∈ Set.Ici k := by
        rw [hk]
      simpa using this
    rw [hset, cond_apply hSd]
    have hinter : S ⁻¹' {d} ∩ {ω | k ≤ gainCount ω} =
        {ω | gainCount ω + lossCount ω = d ∧ k ≤ gainCount ω} := by
      ext ω; simp [hS]
    have hSeq : S ⁻¹' {d} = {ω | gainCount ω + lossCount ω = d} := by
      ext ω; simp [hS]
    rw [hinter]
    have hbound := (gains_given_changes p q d k).1 hqp
    rw [← hSeq] at hbound
    have hSpos : μ (S ⁻¹' {d}) ≠ 0 := hd
    have hSfin : μ (S ⁻¹' {d}) ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff hSpos hSfin, ← ofReal_measureReal,
      ← ofReal_measureReal, ← ENNReal.ofReal_mul ht.1]
    exact ENNReal.ofReal_le_ofReal (hbound.trans (mul_le_mul_of_nonneg_right hkt
      measureReal_nonneg))

/-! ### When only the mean did not increase -/

-- The probability of a box of outcomes.
private theorem twoTestsLaw_real_pi {N : ℕ} (p q : Fin N → I) (C : Fin N → Set (Bool × Bool)) :
    (twoTestsLaw p q).real (Set.univ.pi C) = ∏ x, (outcomeLaw (p x) (q x)).real (C x) := by
  rw [twoTestsLaw, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

-- The probability that one problem changes.
private theorem outcomeLaw_real_change (a b : I) :
    (outcomeLaw a b).real {(false, true), (true, false)} = (1 - a) * b + a * (1 - b) := by
  have h := sum_measureReal_singleton (μ := outcomeLaw a b)
    ({(false, true), (true, false)} : Finset (Bool × Bool))
  rw [Finset.coe_insert, Finset.coe_singleton] at h
  rw [← h, Finset.sum_pair (by decide), outcomeLaw_real_singleton, outcomeLaw_real_singleton]
  simp [outcomeMass]

-- The number of changes equals the number of problems exactly when every problem changes.
private theorem setOf_changes_eq_pi (N : ℕ) :
    {ω : Fin N → Bool × Bool | gainCount ω + lossCount ω = N} =
      Set.univ.pi fun _ ↦ {(false, true), (true, false)} := by
  ext ω
  have hdisj : Disjoint (Finset.univ.filter fun x ↦ ω x = (false, true))
      (Finset.univ.filter fun x ↦ ω x = (true, false)) :=
    Finset.disjoint_filter.2 fun x _ h1 h2 ↦ by rw [h1] at h2; simp at h2
  have hcount : gainCount ω + lossCount ω =
      #{x | ω x = (false, true) ∨ ω x = (true, false)} := by
    rw [Finset.filter_or, Finset.card_union_of_disjoint hdisj]; rfl
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_insert_iff,
    Set.mem_singleton_iff, true_imp_iff, hcount]
  constructor
  · intro h x
    have := (Finset.card_filter_eq_iff (s := Finset.univ)).1 (by rw [h, Finset.card_univ,
      Fintype.card_fin])
    exact this x (Finset.mem_univ x)
  · intro h
    rw [Finset.filter_true_of_mem fun x _ ↦ h x, Finset.card_univ, Fintype.card_fin]

/-- **For two problems tested twice with independent answers, $p = (1, 0)$ and $q = (0, 1/2)$, the
sum of the success probabilities falls from $1$ to $1/2$, yet $\mathbb P(D = 2) = 1/2$ and
$\mathbb P(D = 2, G \ge 1) = 1/2$, more than
$\mathbb P(\mathrm{Bin}(2, 1/2) \ge 1)\,\mathbb P(D = 2) = 3/8$.** Take two problems and the law of
the two tests in which every answer is independent of all others: the first problem is solved in the
first test with probability $p(0) = 1$ and in the second with probability $q(0) = 0$, the second
problem with probabilities $p(1) = 0$ and $q(1) = 1/2$. Let $G$ be the number of problems that fail
the first test and are solved in the second, $L$ the number of problems solved first that fail the
second, $D = G + L$, and $B(2, 1) = 3/4$ the probability that a binomial variable with two trials of
success probability $1/2$ is at least $1$. Then:

1. $q(0) + q(1) < p(0) + p(1)$;
2. $\mathbb P(D = 2) = 1/2$;
3. $\mathbb P(D = 2,\ G \ge 1) = 1/2$;
4. $B(2, 1) = 3/4$;
5. $\mathbb P(D = 2,\ G \ge 1) \le B(2, 1)\,\mathbb P(D = 2)$ is false.

So given two changes there is at least one gain with probability $1$, although the mean success
probability falls.

Source: derived here. -/
theorem gains_given_changes_counterexample :
    let p : Fin 2 → I := ![1, 0]
    let q : Fin 2 → I := ![0, ⟨1 / 2, by norm_num, by norm_num⟩]
    ∑ x, (q x : ℝ) < ∑ x, (p x : ℝ) ∧
    (twoTestsLaw p q).real {ω | gainCount ω + lossCount ω = 2} = 1 / 2 ∧
    (twoTestsLaw p q).real {ω | gainCount ω + lossCount ω = 2 ∧ 1 ≤ gainCount ω} = 1 / 2 ∧
    binomTail 2 1 (1 / 2) = 3 / 4 ∧
    ¬ (twoTestsLaw p q).real {ω | gainCount ω + lossCount ω = 2 ∧ 1 ≤ gainCount ω} ≤
      binomTail 2 1 (1 / 2) * (twoTestsLaw p q).real {ω | gainCount ω + lossCount ω = 2} := by
  intro p q
  have hD : (twoTestsLaw p q).real {ω | gainCount ω + lossCount ω = 2} = 1 / 2 := by
    rw [setOf_changes_eq_pi, twoTestsLaw_real_pi, Fin.prod_univ_two, outcomeLaw_real_change,
      outcomeLaw_real_change]
    simp [p, q]
  -- the box in which the first problem is lost and the second gained
  set B : Set (Fin 2 → Bool × Bool) :=
    Set.univ.pi ![({(true, false)} : Set (Bool × Bool)), {(false, true)}] with hB
  have hBreal : (twoTestsLaw p q).real B = 1 / 2 := by
    rw [hB, twoTestsLaw_real_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, outcomeLaw_real_singleton]
    simp [outcomeMass, p, q]
  have hBsub : B ⊆ {ω | gainCount ω + lossCount ω = 2 ∧ 1 ≤ gainCount ω} := by
    intro ω hω
    simp only [hB, Set.mem_pi, Set.mem_univ, true_imp_iff, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_singleton_iff] at hω
    have hg : gainCount ω = 1 := by
      rw [gainCount, Fin.card_filter_univ_succ', Fin.card_filter_univ_succ']
      simp [hω.1, hω.2]
    have hl : lossCount ω = 1 := by
      rw [lossCount, Fin.card_filter_univ_succ', Fin.card_filter_univ_succ']
      simp [hω.1, hω.2]
    change gainCount ω + lossCount ω = 2 ∧ 1 ≤ gainCount ω
    rw [hg, hl]
    exact ⟨rfl, le_rfl⟩
  have hsub : {ω : Fin 2 → Bool × Bool | gainCount ω + lossCount ω = 2 ∧ 1 ≤ gainCount ω} ⊆
      {ω | gainCount ω + lossCount ω = 2} := fun ω h ↦ h.1
  have hG : (twoTestsLaw p q).real
      {ω | gainCount ω + lossCount ω = 2 ∧ 1 ≤ gainCount ω} = 1 / 2 :=
    le_antisymm (hD ▸ measureReal_mono hsub) (hBreal ▸ measureReal_mono hBsub)
  have hbin : binomTail 2 1 (1 / 2) = 3 / 4 := by
    simp [binomTail, Finset.sum_Icc_succ_top]
    norm_num
  refine ⟨by simp [p, q]; norm_num, hD, hG, hbin, ?_⟩
  rw [hG, hD, hbin]
  norm_num

end MathlibExt.Probability.Statistics.TestedTwice
