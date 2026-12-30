/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Measure.UnitIntervalMoments
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Trying a new arm

One option pays $\lambda$ in every round, for sure. A new option succeeds with an unknown
probability $p$, about which only a prior law is known. There are $n$ rounds left. Is it worth
trying the new option, although its mean success probability may be lower than $\lambda$?

The setting: $p$ has a law $\rho$ on $[0, 1]$ with moments $m_j = E p^j$, so $m_0 = 1$; a play of
the new option pays $1$ for a success and $0$ for a failure. The trying rule plays the new option
until its first failure and then the known option until the round $n$; it is compared with playing
the known option in all $n$ rounds, which brings $n\lambda$. The theorems about the process assume
only that the first $k$ plays of the new option all succeed with probability $m_k$, together with
the probability $m_1$ of a success at the second play for two rounds. These hypotheses hold when $p$
has the law $\rho$ and, given $p$, the plays succeed independently with probability $p$ (not
formalized; the tests prove them for such a process).

* `triedReward v n x`: the reward of the trying rule in $n$ rounds, for the outcomes $x$ of the
  successive plays of the new option, when the known option pays $v = \lambda$.
* `breakEven ρ n`: the break-even value $\lambda_n = \sum_{j=1}^{n} m_j / \sum_{j=0}^{n-1} m_j$,
  with $\lambda_0 = 0$.
* `twoRoundReward v c d x`: the reward of a rule for two rounds that plays first the option $c$ and
  then the option $d(o)$ after the observation $o$ of the first round, when the known option pays
  $v = \lambda$.
* `trying_reward`: when the first $k$ plays all succeed with probability $m_k$ for $k \le n$, the
  trying rule brings on average $n\lambda + \sum_{j=1}^{n} (m_j - \lambda m_{j-1})$, for every real
  $\lambda$.
* `trying_break_even`: under the same hypothesis and for $n \ge 1$, the trying rule is at least as
  good on average as the known option exactly when $\lambda \le \lambda_n$, and strictly better
  exactly when $\lambda < \lambda_n$.
* `break_even_grows`: for every prior law, $\lambda_1 = E p$, $\lambda_n$ does not decrease with
  $n$, $\lambda_2 > \lambda_1$ exactly when $p$ is not almost surely constant, and $\lambda_n = c$
  for $n \ge 1$ when $p = c$ almost surely.
* `break_even_limit`: for every prior law, with $M = E[1/(1 - p)] \in [0, \infty]$: if $M$ is
  finite, then $p < 1$ almost surely and $\lambda_n \to 1 - 1/M$; if $M$ is infinite, then
  $\lambda_n \to 1$; and $M$ is infinite when $p = 1$ with positive probability.
* `break_even_uniform`: for the uniform prior law, $m_j = 1/(j + 1)$ and
  $\lambda_n = 1 - n/((n + 1) H_n)$ for $n \ge 1$, with $H_n$ the harmonic number: $1/2$, $5/9$ and
  $13/22$ for $n = 1, 2, 3$.
* `two_rounds`: when the first play succeeds with probability $m_1$, the first two plays with
  probability $m_2$ and the second play with probability $m_1$, some rule for two rounds is strictly
  better on average than the known option exactly when $\lambda < \lambda_2$.

**Reading.** The same option can be worth trying early and not at the end: what counts is not only
the mean success probability $E p$ but how uncertain $p$ is, and how many rounds can profit from a
good surprise. With one round left only $E p$ counts, since $\lambda_1 = E p$. An uncertain option
with the same mean as the known one, that is $E p = \lambda$ with $p$ not almost surely constant, is
strictly worth trying as soon as two rounds are left, since then
$\lambda_n \ge \lambda_2 > \lambda_1 = \lambda$. With $p = 0$ or $p = 1$, with probability $1/2$
each, and $n \ge 1$ rounds left, the trying rule is worth it exactly for $\lambda \le n/(n + 1)$,
and with the uniform prior law for $\lambda \le 1/2$, $5/9$ and $13/22$ with one, two and three
rounds left, about $0.69$ with $10$ and $0.81$ with $100$ (the last two not formalized). With two
rounds left the threshold $\lambda_2$ of the trying rule is also that of the best rule: some rule
beats the known option exactly when $\lambda < \lambda_2$. With more rounds better rules can exist:
under the uniform prior law with plays conditionally independent Bernoulli($p$) given $p$ the best
rule beats the known option up to about $0.698$ with $10$ rounds and $0.868$ with $100$ rounds,
computed by backward induction over the counts of successes and failures (not formalized). Not
claimed: the best rule for more than two rounds, several new options, rewards other than $0$ and
$1$, discounting.

## References

* R. N. Bradt, S. M. Johnson and S. Karlin, *On Sequential Designs for Maximizing the Sum of n
  Observations*, Ann. Math. Statist. 27 (1956), 1060–1074 (not read; unverified).
* N. L. Johnson, S. Kotz and N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2, 2nd
  ed., Wiley (1995), ch. 25, §2 (moments of the beta distribution) (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.TryingANewArm

open MeasureTheory Finset Filter unitInterval
open scoped Topology ENNReal

/-- **The reward of trying a new option until its first failure.** For a real number $\lambda$, a
number $n$ of rounds and outcomes $x_0, x_1, \dots \in \{0, 1\}$ of the successive plays of a new
option, counted from $0$ ($1$ for a success, $0$ for a failure), the trying rule plays the new
option in the round $t$, counted from $0$, when its first $t$ plays all succeeded, which brings
$x_t$, and otherwise plays a known option, which brings $\lambda$. Its reward in $n$ rounds is
$\sum_{t < n} r_t$, with $r_t = x_t$ if $x_0 = \dots = x_{t-1} = 1$ and $r_t = \lambda$ otherwise.

Source: introduced here. -/
noncomputable def triedReward (v : ℝ) (n : ℕ) (x : ℕ → Bool) : ℝ :=
  ∑ t ∈ range n, if ∀ s < t, x s = true then (if x t then 1 else 0) else v

/-- **The break-even value.** For a finite measure $\rho$ on $[0, 1]$, with moments
$m_j = \int q^j \, d\rho(q)$, and a natural number $n$, the break-even value is
$\lambda_n = \sum_{j=1}^{n} m_j / \sum_{j=0}^{n-1} m_j$, a quotient by $0$ being read as $0$; so
$\lambda_0 = 0$.

Source: introduced here. -/
noncomputable def breakEven (ρ : Measure I) [IsFiniteMeasure ρ] (n : ℕ) : ℝ :=
  (∑ j ∈ range n, unitIntervalMoment ρ (j + 1) 0) / ∑ j ∈ range n, unitIntervalMoment ρ j 0

/-- **The reward of a rule for two rounds.** A rule for two rounds chooses the option of the first
round, the new one or a known one, and the option of the second round as a function of what the
first round showed: the outcome $b \in \{0, 1\}$ of the new option if it was played, nothing if the
known option was played. The known option brings a real number $\lambda$. With the outcomes
$x_0, x_1 \in \{0, 1\}$ of the first two plays of the new option, the reward is $x_0$ plus, in the
second round, $x_1$ if the rule plays the new option after the outcome $x_0$ and $\lambda$
otherwise, when the new option is played first; it is $\lambda$ plus, in the second round, $x_0$ if
the rule then plays the new option and $\lambda$ otherwise, when the known option is played first.

Source: introduced here. -/
noncomputable def twoRoundReward (v : ℝ) (first : Bool) (second : Option Bool → Bool)
    (x : ℕ → Bool) : ℝ :=
  if first then
    (if x 0 then 1 else 0) + (if second (some (x 0)) then (if x 1 then 1 else 0) else v)
  else v + (if second none then (if x 0 then 1 else 0) else v)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {ρ : Measure I} [IsProbabilityMeasure ρ]

-- The moments of the prior as integrals of powers.
private theorem moment_eq (ρ : Measure I) [IsFiniteMeasure ρ] (j : ℕ) :
    unitIntervalMoment ρ j 0 = ∫ q, (q : ℝ) ^ j ∂ρ := by
  simp [unitIntervalMoment]

private theorem moment_zero (ρ : Measure I) [IsProbabilityMeasure ρ] :
    unitIntervalMoment ρ 0 0 = 1 := by
  simp [unitIntervalMoment]

private theorem moment_nonneg (ρ : Measure I) [IsFiniteMeasure ρ] (j : ℕ) :
    0 ≤ unitIntervalMoment ρ j 0 :=
  unitIntervalMoment_nonneg ρ j 0

private theorem moment_le_one (ρ : Measure I) [IsProbabilityMeasure ρ] (j : ℕ) :
    unitIntervalMoment ρ j 0 ≤ 1 := by
  have h := unitIntervalMoment_le_mass ρ j 0
  rwa [probReal_univ] at h

private theorem moment_succ_le (ρ : Measure I) [IsFiniteMeasure ρ] (j : ℕ) :
    unitIntervalMoment ρ (j + 1) 0 ≤ unitIntervalMoment ρ j 0 := by
  have h := unitIntervalMoment_rec ρ j 0
  have h0 := unitIntervalMoment_nonneg ρ j 1
  linarith

-- The pointwise inequality behind the comparison of ratios of moments.
private theorem pow_cross_nonpos {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) {j n : ℕ} (hjn : j ≤ n) :
    (q - r) * (q ^ j * r ^ n - r ^ j * q ^ n) ≤ 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjn
  have h : q ^ j * r ^ (j + d) - r ^ j * q ^ (j + d) = (q * r) ^ j * (r ^ d - q ^ d) := by ring
  rw [h, mul_left_comm]
  refine mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (mul_nonneg hq hr) j) ?_
  rcases le_total q r with hqr | hqr
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [pow_le_pow_left₀ hq hqr d])
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [pow_le_pow_left₀ hr hqr d])

-- The ratios of consecutive moments do not decrease: `m (j + 1) m n ≤ m j m (n + 1)`.
private theorem moment_cross (ρ : Measure I) [IsProbabilityMeasure ρ] {j n : ℕ} (hjn : j ≤ n) :
    unitIntervalMoment ρ (j + 1) 0 * unitIntervalMoment ρ n 0 ≤
      unitIntervalMoment ρ j 0 * unitIntervalMoment ρ (n + 1) 0 := by
  have hint : ∀ k, Integrable (fun q : I => (q : ℝ) ^ k) ρ := fun k => by
    simpa using integrable_unitInterval_mixedPow ρ k 0
  set F : I × I → ℝ := fun z => (z.1 : ℝ) ^ (j + 1) * (z.2 : ℝ) ^ n -
    (z.1 : ℝ) ^ j * (z.2 : ℝ) ^ (n + 1) with hF
  have hFi : Integrable F (ρ.prod ρ) :=
    ((hint (j + 1)).mul_prod (hint n)).sub ((hint j).mul_prod (hint (n + 1)))
  have hval : ∫ z, F z ∂(ρ.prod ρ) = unitIntervalMoment ρ (j + 1) 0 * unitIntervalMoment ρ n 0 -
      unitIntervalMoment ρ j 0 * unitIntervalMoment ρ (n + 1) 0 := by
    rw [hF, integral_sub ((hint (j + 1)).mul_prod (hint n)) ((hint j).mul_prod (hint (n + 1))),
      integral_prod_mul (fun q : I => (q : ℝ) ^ (j + 1)) (fun q : I => (q : ℝ) ^ n),
      integral_prod_mul (fun q : I => (q : ℝ) ^ j) (fun q : I => (q : ℝ) ^ (n + 1)),
      moment_eq, moment_eq, moment_eq, moment_eq]
  have hswap : ∫ z, F z.swap ∂(ρ.prod ρ) = ∫ z, F z ∂(ρ.prod ρ) := integral_prod_swap F
  have hsum : ∫ z, (F z + F z.swap) ∂(ρ.prod ρ) ≤ 0 := by
    refine integral_nonpos fun z => ?_
    have h := pow_cross_nonpos (z.1.2.1) (z.2.2.1) hjn
    have key : F z + F z.swap = ((z.1 : ℝ) - z.2) *
        ((z.1 : ℝ) ^ j * (z.2 : ℝ) ^ n - (z.2 : ℝ) ^ j * (z.1 : ℝ) ^ n) := by
      simp only [hF, Prod.fst_swap, Prod.snd_swap]
      ring
    change F z + F z.swap ≤ 0
    rw [key]
    exact h
  have hFs : Integrable (fun z => F z.swap) (ρ.prod ρ) := hFi.swap
  rw [integral_add hFi hFs, hswap, hval] at hsum
  linarith

-- The events that the first `k` plays of the new option all succeed.
private theorem measurableSet_run (hX : ∀ t, Measurable (X t)) (k : ℕ) :
    MeasurableSet {ω | ∀ t < k, X t ω = true} := by
  have : {ω | ∀ t < k, X t ω = true} = ⋂ t, ⋂ (_ : t < k), X t ⁻¹' {true} := by ext; simp
  rw [this]
  exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
    hX t (measurableSet_singleton true)

-- The hypothesis on runs at `k = 0` makes the measure a probability measure.
private theorem isProbabilityMeasure_of_run
    (h0 : P.real {ω | ∀ t < 0, X t ω = true} = unitIntervalMoment ρ 0 0) :
    IsProbabilityMeasure P := by
  have hu : {ω | ∀ t < 0, X t ω = true} = Set.univ := by ext; simp
  rw [hu, moment_zero, measureReal_def, ENNReal.toReal_eq_one_iff] at h0
  exact ⟨h0⟩

-- The reward of one round of the trying rule, written with indicators of runs.
private theorem round_eq (x : ℕ → Bool) (v : ℝ) (t : ℕ) :
    (if ∀ s < t, x s = true then (if x t then 1 else 0) else v) =
      ({y : ℕ → Bool | ∀ s < t + 1, y s = true}.indicator 1 x : ℝ) + v -
        v * ({y : ℕ → Bool | ∀ s < t, y s = true}.indicator 1 x : ℝ) := by
  have key : (∀ s < t + 1, x s = true) ↔ (∀ s < t, x s = true) ∧ x t = true := by
    constructor
    · intro h
      exact ⟨fun s hs => h s (Nat.lt_succ_of_lt hs), h t (Nat.lt_succ_self t)⟩
    · rintro ⟨h, hx⟩ s hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | hs
      · exact h s hs
      · exact hs ▸ hx
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  split_ifs with h1 h2 h3 h3 h2 <;> simp_all

/-- **When the first $k$ plays of a new option all succeed with probability $m_k = E p^k$ for every
$k \le n$, trying it until its first failure and then playing a known option that pays $\lambda$
brings on average $n\lambda + \sum_{j=1}^{n} (m_j - \lambda m_{j-1})$ in $n$ rounds, for every real
$\lambda$.** Let $P$ be a measure on a measurable space $\Omega$ and let $X_0, X_1, \dots$ be
measurable functions from $\Omega$ to $\{0, 1\}$, where $X_t$ is the outcome of the play $t$ of the
new option, counted from $0$ ($1$ for a success, $0$ for a failure). Let $\rho$ be a probability
measure on $[0, 1]$, the prior law of the success probability $p$ of the new option, with moments
$m_j = \int q^j \, d\rho(q)$, so that $m_0 = 1$. Assume that for every $k \le n$ the first $k$ plays
all succeed with probability $m_k$: $P(X_0 = \dots = X_{k-1} = 1) = m_k$, which for $k = 0$ says
$P(\Omega) = 1$. The trying rule plays the new option until its first failure and then the known
option, which pays $\lambda$ in every round, until the round $n$; in $n$ rounds it brings
$R_n = \sum_{t < n} r_t$, with $r_t = X_t$ if $X_0 = \dots = X_{t-1} = 1$ and $r_t = \lambda$
otherwise. Then

$$\int R_n \, dP = n\lambda + \sum_{j=1}^{n} (m_j - \lambda m_{j-1}).$$

Source: derived here. Background: R. N. Bradt, S. M. Johnson and S. Karlin, *On Sequential Designs
for Maximizing the Sum of n Observations*, Ann. Math. Statist. 27 (1956), 1060–1074 (not read;
unverified). -/
theorem trying_reward (hX : ∀ t, Measurable (X t)) {n : ℕ}
    (hrun : ∀ k ≤ n, P.real {ω | ∀ t < k, X t ω = true} = unitIntervalMoment ρ k 0) (v : ℝ) :
    ∫ ω, triedReward v n (fun t => X t ω) ∂P =
      n * v + ∑ j ∈ range n, (unitIntervalMoment ρ (j + 1) 0 - v * unitIntervalMoment ρ j 0) := by
  have hP := isProbabilityMeasure_of_run (hrun 0 (Nat.zero_le n))
  set A : ℕ → Set Ω := fun k => {ω | ∀ t < k, X t ω = true} with hA
  have hAm : ∀ k, MeasurableSet (A k) := measurableSet_run hX
  have hpt : ∀ ω, triedReward v n (fun t => X t ω) =
      ∑ t ∈ range n, ((A (t + 1)).indicator 1 ω + v - v * (A t).indicator 1 ω) := by
    intro ω
    refine sum_congr rfl fun t _ => ?_
    rw [round_eq]
    rfl
  have hint : ∀ k, Integrable ((A k).indicator (1 : Ω → ℝ)) P :=
    fun k => (integrable_const (1 : ℝ)).indicator (hAm k)
  simp_rw [hpt]
  rw [integral_finsetSum (range n)
    (f := fun t ω => (A (t + 1)).indicator 1 ω + v - v * (A t).indicator 1 ω)
    fun t _ => (((hint (t + 1)).add (integrable_const v)).sub ((hint t).const_mul v))]
  have hterm : ∀ t ∈ range n, ∫ ω, ((A (t + 1)).indicator 1 ω + v - v * (A t).indicator 1 ω) ∂P =
      unitIntervalMoment ρ (t + 1) 0 - v * unitIntervalMoment ρ t 0 + v := by
    intro t ht
    have ht' : t < n := mem_range.1 ht
    have i1 : Integrable (fun ω => (A (t + 1)).indicator (1 : Ω → ℝ) ω + v) P :=
      (hint (t + 1)).add (integrable_const v)
    have i2 : Integrable (fun ω => v * (A t).indicator (1 : Ω → ℝ) ω) P := (hint t).const_mul v
    rw [integral_sub i1 i2, integral_add (hint (t + 1)) (integrable_const v), integral_const_mul,
      integral_indicator_one (hAm (t + 1)), integral_indicator_one (hAm t), integral_const,
      probReal_univ, smul_eq_mul, one_mul, hrun (t + 1) ht', hrun t ht'.le]
    ring
  rw [sum_congr rfl hterm, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring

/-- **When the first $k$ plays of a new option all succeed with probability $m_k = E p^k$ for every
$k \le n$ and $n \ge 1$, trying it until its first failure is at least as good on average as playing
a known option that pays $\lambda$ in all $n$ rounds exactly when
$\lambda \le \lambda_n = \sum_{j=1}^{n} m_j / \sum_{j=0}^{n-1} m_j$, and strictly better exactly
when $\lambda < \lambda_n$.** Let $P$ be a measure on a measurable space $\Omega$ and let
$X_0, X_1, \dots$ be measurable functions from $\Omega$ to $\{0, 1\}$, where $X_t$ is the outcome of
the play $t$ of the new option, counted from $0$ ($1$ for a success, $0$ for a failure). Let $\rho$
be a probability measure on $[0, 1]$, the prior law of the success probability $p$ of the new
option, with moments $m_j = \int q^j \, d\rho(q)$, so that $m_0 = 1$. Assume that for every
$k \le n$ the first $k$ plays all succeed with probability $m_k$:
$P(X_0 = \dots = X_{k-1} = 1) = m_k$, which for $k = 0$ says $P(\Omega) = 1$. The trying rule plays
the new option until its first failure and then the known option, which pays $\lambda$ in every
round, until the round $n$; in $n$ rounds it brings $R_n = \sum_{t < n} r_t$, with $r_t = X_t$ if
$X_0 = \dots = X_{t-1} = 1$ and $r_t = \lambda$ otherwise. For $n \ge 1$ let
$\lambda_n = \sum_{j=1}^{n} m_j / \sum_{j=0}^{n-1} m_j$, the break-even value. Let $n \ge 1$. Then
for every real $\lambda$:

1. $n\lambda \le \int R_n \, dP$ if and only if $\lambda \le \lambda_n$;
2. $n\lambda < \int R_n \, dP$ if and only if $\lambda < \lambda_n$.

Source: derived here. Background: R. N. Bradt, S. M. Johnson and S. Karlin, *On Sequential Designs
for Maximizing the Sum of n Observations*, Ann. Math. Statist. 27 (1956), 1060–1074 (not read;
unverified). -/
theorem trying_break_even (hX : ∀ t, Measurable (X t)) {n : ℕ} (hn : 1 ≤ n)
    (hrun : ∀ k ≤ n, P.real {ω | ∀ t < k, X t ω = true} = unitIntervalMoment ρ k 0) (v : ℝ) :
    (n * v ≤ ∫ ω, triedReward v n (fun t => X t ω) ∂P ↔ v ≤ breakEven ρ n) ∧
    (n * v < ∫ ω, triedReward v n (fun t => X t ω) ∂P ↔ v < breakEven ρ n) := by
  rw [trying_reward hX hrun v]
  have hD : 0 < ∑ j ∈ range n, unitIntervalMoment ρ j 0 := by
    have h0 : unitIntervalMoment ρ 0 0 ≤ ∑ j ∈ range n, unitIntervalMoment ρ j 0 :=
      single_le_sum (fun j _ => moment_nonneg ρ j) (mem_range.2 hn)
    rw [moment_zero] at h0
    linarith
  have hG : ∑ j ∈ range n, (unitIntervalMoment ρ (j + 1) 0 - v * unitIntervalMoment ρ j 0) =
      (∑ j ∈ range n, unitIntervalMoment ρ (j + 1) 0) -
        v * ∑ j ∈ range n, unitIntervalMoment ρ j 0 := by
    rw [sum_sub_distrib, mul_sum]
  rw [hG, breakEven, le_div_iff₀ hD, lt_div_iff₀ hD]
  constructor <;> constructor <;> intro h <;> linarith

/-- **For every prior law of a success probability $p$ on $[0, 1]$, the break-even value of one
round is the mean of $p$, the break-even values do not decrease with the number of rounds, the
break-even value of two rounds exceeds that of one round exactly when $p$ is not almost surely
constant, and when $p = c$ almost surely the break-even value of $n \ge 1$ rounds is $c$.** Let
$\rho$ be a probability measure on $[0, 1]$, the law of $p$, with moments
$m_j = \int q^j \, d\rho(q)$, and let $\lambda_n = \sum_{j=1}^{n} m_j / \sum_{j=0}^{n-1} m_j$ for
every natural number $n$, a quotient by $0$ being read as $0$. Then:

1. $\lambda_1 = \int q \, d\rho(q)$;
2. $\lambda_n \le \lambda_{n+1}$ for every $n$;
3. $\lambda_1 < \lambda_2$ if and only if there is no real $c$ with $q = c$ for $\rho$-almost every
   $q$;
4. if $q = c$ for $\rho$-almost every $q$, then $\lambda_n = c$ for every $n \ge 1$.

Source: derived here. Background: R. N. Bradt, S. M. Johnson and S. Karlin, *On Sequential Designs
for Maximizing the Sum of n Observations*, Ann. Math. Statist. 27 (1956), 1060–1074 (not read;
unverified). -/
theorem break_even_grows (ρ : Measure I) [IsProbabilityMeasure ρ] :
    breakEven ρ 1 = ∫ q, (q : ℝ) ∂ρ ∧ Monotone (breakEven ρ) ∧
    (breakEven ρ 1 < breakEven ρ 2 ↔ ¬ ∃ c : ℝ, ∀ᵐ q : I ∂ρ, (q : ℝ) = c) ∧
    ∀ c : ℝ, (∀ᵐ q : I ∂ρ, (q : ℝ) = c) → ∀ n, 1 ≤ n → breakEven ρ n = c := by
  have hD : ∀ n, 1 ≤ n → 1 ≤ ∑ j ∈ range n, unitIntervalMoment ρ j 0 := by
    intro n hn
    have h0 : unitIntervalMoment ρ 0 0 ≤ ∑ j ∈ range n, unitIntervalMoment ρ j 0 :=
      single_le_sum (fun j _ => moment_nonneg ρ j) (mem_range.2 hn)
    rwa [moment_zero] at h0
  have hi : ∀ k, Integrable (fun q : I => (q : ℝ) ^ k) ρ := fun k => by
    simpa using integrable_unitInterval_mixedPow ρ k 0
  have h1' : breakEven ρ 1 = unitIntervalMoment ρ 1 0 := by
    simp [breakEven, moment_zero]
  have h1 : breakEven ρ 1 = ∫ q, (q : ℝ) ∂ρ := by
    rw [h1', moment_eq]
    simp only [pow_one]
  have h2 : breakEven ρ 2 = (unitIntervalMoment ρ 1 0 + unitIntervalMoment ρ 2 0) /
      (1 + unitIntervalMoment ρ 1 0) := by
    simp [breakEven, sum_range_succ, moment_zero]
  set m1 := unitIntervalMoment ρ 1 0 with hm1
  -- The variance of the success probability.
  have hvar : unitIntervalMoment ρ 2 0 - m1 ^ 2 = ∫ q, ((q : ℝ) - m1) ^ 2 ∂ρ := by
    have hexp : ∀ q : I, ((q : ℝ) - m1) ^ 2 = (q : ℝ) ^ 2 - 2 * m1 * (q : ℝ) ^ 1 + m1 ^ 2 :=
      fun q => by ring
    simp_rw [hexp]
    have a1 : Integrable (fun q : I => (q : ℝ) ^ 2 - 2 * m1 * (q : ℝ) ^ 1) ρ :=
      (hi 2).sub ((hi 1).const_mul _)
    rw [integral_add a1 (integrable_const _), integral_sub (hi 2) ((hi 1).const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, ← moment_eq, ← moment_eq]
    ring
  have hvi : Integrable (fun q : I => ((q : ℝ) - m1) ^ 2) ρ := by
    refine Integrable.of_bound (C := 4) (by fun_prop) (ae_of_all _ fun q => ?_)
    have hq0 := q.2.1
    have hq1 := q.2.2
    have hm0 := moment_nonneg ρ 1
    have hm1' := moment_le_one ρ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hconst : ∀ c : ℝ, (∀ᵐ q : I ∂ρ, (q : ℝ) = c) → ∀ j, unitIntervalMoment ρ j 0 = c ^ j := by
    intro c hc j
    rw [moment_eq, integral_congr_ae (g := fun _ => c ^ j) (hc.mono fun q hq => by
      change (q : ℝ) ^ j = c ^ j
      rw [hq]), integral_const, probReal_univ, one_smul]
  refine ⟨h1, ?_, ?_, ?_⟩
  · refine monotone_nat_of_le_succ fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [h1']
      simp only [breakEven, range_zero, sum_empty, div_zero]
      exact moment_nonneg ρ 1
    · have hDn := hD n hn
      have hm := moment_nonneg ρ n
      rw [breakEven, breakEven, sum_range_succ, sum_range_succ,
        div_le_div_iff₀ (by linarith) (by linarith)]
      have hcross : (∑ j ∈ range n, unitIntervalMoment ρ (j + 1) 0) * unitIntervalMoment ρ n 0 ≤
          (∑ j ∈ range n, unitIntervalMoment ρ j 0) * unitIntervalMoment ρ (n + 1) 0 := by
        rw [sum_mul, sum_mul]
        exact sum_le_sum fun j hj => moment_cross ρ (mem_range.1 hj).le
      nlinarith
  · have hpos : 0 < 1 + m1 := by linarith [moment_nonneg ρ 1]
    rw [h1', h2, lt_div_iff₀ hpos]
    have hiff : m1 * (1 + m1) < m1 + unitIntervalMoment ρ 2 0 ↔
        0 < ∫ q, ((q : ℝ) - m1) ^ 2 ∂ρ := by
      constructor <;> intro h <;> nlinarith
    rw [hiff]
    constructor
    · rintro hlt ⟨c, hc⟩
      have hm : m1 = c := by rw [hm1, hconst c hc 1, pow_one]
      have hc' : ∀ᵐ q : I ∂ρ, ((q : ℝ) - m1) ^ 2 = 0 := by
        filter_upwards [hc] with q hq
        rw [hq, hm, sub_self, zero_pow two_ne_zero]
      rw [integral_congr_ae hc', integral_zero] at hlt
      exact lt_irrefl 0 hlt
    · intro hnot
      by_contra hle
      have h0 : ∫ q, ((q : ℝ) - m1) ^ 2 ∂ρ = 0 :=
        le_antisymm (not_lt.1 hle) (integral_nonneg fun q => sq_nonneg _)
      rw [integral_eq_zero_iff_of_nonneg (fun q => sq_nonneg _) hvi] at h0
      refine hnot ⟨m1, h0.mono fun q hq => ?_⟩
      have hq' : ((q : ℝ) - m1) ^ 2 = 0 := hq
      have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 hq'
      linarith
  · intro c hc n hn
    have hm := hconst c hc
    have hDn := hD n hn
    rw [breakEven, div_eq_iff (by linarith)]
    simp only [hm, pow_succ, ← sum_mul]
    ring

/-- **For every prior law of a success probability $p$ on $[0, 1]$, with
$M = E[1/(1 - p)] \in [0, \infty]$ and $1/0 = \infty$: if $M$ is finite, then $p < 1$ almost surely
and the break-even values tend to $1 - 1/M$; if $M$ is infinite, they tend to $1$ and exceed every
$\lambda < 1$ from some number of rounds on; and $M$ is infinite when $p = 1$ with positive
probability.** Let $\rho$ be a probability measure on $[0, 1]$, with moments
$m_j = \int q^j \, d\rho(q)$, let $\lambda_n = \sum_{j=1}^{n} m_j / \sum_{j=0}^{n-1} m_j$ for every
natural number $n$, a quotient by $0$ being read as $0$, and let
$M = \int (1 - q)^{-1} \, d\rho(q) \in [0, \infty]$, where $(1 - q)^{-1} = \infty$ for $q = 1$.
Then:

1. if $M < \infty$, then $\rho(\{1\}) = 0$ and $\lambda_n \to 1 - 1/M$ as $n \to \infty$;
2. if $M = \infty$, then $\lambda_n \to 1$ as $n \to \infty$, and for every real $\lambda < 1$ there
   is $N$ with $\lambda < \lambda_n$ for every $n \ge N$;
3. if $\rho(\{1\}) > 0$, then $M = \infty$.

Source: derived here. Background: R. N. Bradt, S. M. Johnson and S. Karlin, *On Sequential Designs
for Maximizing the Sum of n Observations*, Ann. Math. Statist. 27 (1956), 1060–1074 (not read;
unverified). -/
theorem break_even_limit (ρ : Measure I) [IsProbabilityMeasure ρ] :
    (∫⁻ q, (ENNReal.ofReal (1 - (q : ℝ)))⁻¹ ∂ρ ≠ ∞ →
      ρ {(1 : I)} = 0 ∧ Tendsto (breakEven ρ) atTop
        (𝓝 (1 - 1 / (∫⁻ q, (ENNReal.ofReal (1 - (q : ℝ)))⁻¹ ∂ρ).toReal))) ∧
    (∫⁻ q, (ENNReal.ofReal (1 - (q : ℝ)))⁻¹ ∂ρ = ∞ →
      Tendsto (breakEven ρ) atTop (𝓝 1) ∧ ∀ v < 1, ∀ᶠ n in atTop, v < breakEven ρ n) ∧
    (ρ {(1 : I)} ≠ 0 → ∫⁻ q, (ENNReal.ofReal (1 - (q : ℝ)))⁻¹ ∂ρ = ∞) := by
  have hi : ∀ k, Integrable (fun q : I => (q : ℝ) ^ k) ρ := fun k => by
    simpa using integrable_unitInterval_mixedPow ρ k 0
  set F : I → ℝ≥0∞ := fun q => (ENNReal.ofReal (1 - (q : ℝ)))⁻¹ with hF
  set M := ∫⁻ q, F q ∂ρ with hM
  set D : ℕ → ℝ := fun n => ∑ j ∈ range n, unitIntervalMoment ρ j 0 with hD
  have hD1 : ∀ n, 1 ≤ n → 1 ≤ D n := by
    intro n hn
    have h0 : unitIntervalMoment ρ 0 0 ≤ ∑ j ∈ range n, unitIntervalMoment ρ j 0 :=
      single_le_sum (fun j _ => moment_nonneg ρ j) (mem_range.2 hn)
    rw [moment_zero] at h0
    exact h0
  have hD0 : ∀ n, 0 ≤ D n := fun n => sum_nonneg fun j _ => moment_nonneg ρ j
  have hDint : ∀ n, D n = ∫ q, ∑ j ∈ range n, (q : ℝ) ^ j ∂ρ := by
    intro n
    simp only [hD, moment_eq]
    rw [integral_finsetSum _ fun j _ => hi j]
  -- The partial sums of the geometric series increase to `1 / (1 - q)`, infinite at `q = 1`.
  have hgeom : ∀ q : I, Tendsto (fun n => ENNReal.ofReal (∑ j ∈ range n, (q : ℝ) ^ j)) atTop
      (𝓝 (F q)) := by
    intro q
    rcases lt_or_eq_of_le q.2.2 with hq | hq
    · have hs := (hasSum_geometric_of_lt_one q.2.1 hq).tendsto_sum_nat
      have := (ENNReal.tendsto_ofReal hs)
      rwa [ENNReal.ofReal_inv_of_pos (by linarith)] at this
    · have hF1 : F q = ⊤ := by simp [hF, hq]
      rw [hF1]
      simp only [hq, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, ENNReal.ofReal_natCast]
      exact ENNReal.tendsto_nat_nhds_top
  have hlim : Tendsto (fun n => ENNReal.ofReal (D n)) atTop (𝓝 M) := by
    have h := lintegral_tendsto_of_tendsto_of_monotone (μ := ρ)
      (f := fun n q => ENNReal.ofReal (∑ j ∈ range n, (q : ℝ) ^ j)) (F := F)
      (fun n => (by fun_prop : Measurable fun q : I =>
        ENNReal.ofReal (∑ j ∈ range n, (q : ℝ) ^ j)).aemeasurable)
      (ae_of_all _ fun q a b hab => ENNReal.ofReal_le_ofReal
        (sum_le_sum_of_subset_of_nonneg (range_mono hab) fun j _ _ => pow_nonneg q.2.1 j))
      (ae_of_all _ hgeom)
    refine h.congr fun n => ?_
    rw [hDint, ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun j _ => hi j)
      (ae_of_all _ fun q => sum_nonneg fun j _ => pow_nonneg q.2.1 j)]
  -- The break-even value from the partial sums of the moments.
  have hbreak : ∀ n, breakEven ρ n = (D (n + 1) - 1) / D n := by
    intro n
    simp only [breakEven, hD]
    rw [sum_range_succ' (fun j => unitIntervalMoment ρ j 0), moment_zero]
    ring_nf
  have hstep : ∀ n, D (n + 1) = D n + unitIntervalMoment ρ n 0 := fun n => by
    simp only [hD, sum_range_succ]
  have htop : ρ {(1 : I)} ≠ 0 → M = ∞ := by
    intro h1
    have hle := setLIntegral_le_lintegral (μ := ρ) {(1 : I)} F
    rw [lintegral_singleton] at hle
    have hF1 : F 1 = ⊤ := by simp [hF]
    rw [hF1, ENNReal.top_mul h1] at hle
    exact top_le_iff.1 hle
  refine ⟨fun hM' => ?_, fun hM' => ?_, htop⟩
  · have h1 : ρ {(1 : I)} = 0 := by
      by_contra h
      exact hM' (htop h)
    have hDlim : Tendsto D atTop (𝓝 M.toReal) := by
      have := (ENNReal.tendsto_toReal hM').comp hlim
      refine this.congr fun n => ?_
      simp [ENNReal.toReal_ofReal (hD0 n)]
    have hL : 1 ≤ M.toReal :=
      ge_of_tendsto hDlim (eventually_atTop.2 ⟨1, fun n hn => hD1 n hn⟩)
    have hDlim1 : Tendsto (fun n => D (n + 1)) atTop (𝓝 M.toReal) :=
      hDlim.comp (tendsto_add_atTop_nat 1)
    have h := (hDlim1.sub_const 1).div hDlim (by linarith : M.toReal ≠ 0)
    refine ⟨h1, ?_⟩
    have heq : (M.toReal - 1) / M.toReal = 1 - 1 / M.toReal := by
      field_simp
    rw [← heq]
    exact h.congr fun n => (hbreak n).symm
  · have hDtop : Tendsto D atTop atTop := by
      rw [hM'] at hlim
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [(ENNReal.tendsto_nhds_top_iff_nnreal.1 hlim) b.toNNReal] with n hn
      have : ENNReal.ofReal b < ENNReal.ofReal (D n) := hn
      exact ((ENNReal.ofReal_lt_ofReal_iff'.1 this).1).le
    have hsmall : Tendsto (fun n => (1 - unitIntervalMoment ρ n 0) / D n) atTop (𝓝 0) := by
      refine squeeze_zero' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
        (eventually_atTop.2 ⟨1, fun n hn => ?_⟩) (tendsto_inv_atTop_zero.comp hDtop)
      · exact div_nonneg (by linarith [moment_le_one ρ n]) (hD0 n)
      · have := hD1 n hn
        rw [Function.comp_apply, ← one_div]
        exact div_le_div_of_nonneg_right (by linarith [moment_nonneg ρ n]) (hD0 n)
    have hconv : Tendsto (breakEven ρ) atTop (𝓝 1) := by
      have h := hsmall.const_sub 1
      rw [sub_zero] at h
      refine h.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
      have := hD1 n hn
      rw [hbreak, hstep]
      field_simp
      ring
    exact ⟨hconv, fun v hv => (tendsto_order.1 hconv).1 v hv⟩

/-- **For the uniform prior law on $[0, 1]$, the moments are $m_j = 1/(j + 1)$ and the break-even
value of $n \ge 1$ rounds is $1 - n/((n + 1) H_n)$, with $H_n = 1 + 1/2 + \dots + 1/n$, so it is
$1/2$, $5/9$ and $13/22$ for one, two and three rounds.** Let $\rho$ be the uniform law on $[0, 1]$,
with moments $m_j = \int q^j \, d\rho(q)$, let
$\lambda_n = \sum_{j=1}^{n} m_j / \sum_{j=0}^{n-1} m_j$ and let $H_n = \sum_{k=1}^{n} 1/k$ be the
harmonic numbers. Then:

1. $m_j = 1/(j + 1)$ for every natural number $j$;
2. $\lambda_n = 1 - n/((n + 1) H_n)$ for every $n \ge 1$;
3. $\lambda_1 = 1/2$, $\lambda_2 = 5/9$ and $\lambda_3 = 13/22$.

Source: derived here, except that the moments $1/(j + 1)$ of item 1, those of the beta law with both
parameters $1$, are a case of the moments of the beta law: N. L. Johnson, S. Kotz and N.
Balakrishnan, *Continuous Univariate Distributions*, vol. 2, 2nd ed., Wiley (1995), ch. 25, §2
(moments of the beta distribution) (not read; unverified). Background: R. N. Bradt, S. M. Johnson
and S. Karlin, *On Sequential Designs for Maximizing the Sum of n Observations*, Ann. Math. Statist.
27 (1956), 1060–1074 (not read; unverified). -/
theorem break_even_uniform :
    (∀ j : ℕ, unitIntervalMoment (volume : Measure I) j 0 = 1 / (j + 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      breakEven (volume : Measure I) n = 1 - n / ((n + 1) * (harmonic n : ℝ))) ∧
    breakEven (volume : Measure I) 1 = 1 / 2 ∧ breakEven (volume : Measure I) 2 = 5 / 9 ∧
    breakEven (volume : Measure I) 3 = 13 / 22 := by
  have hm : ∀ j : ℕ, unitIntervalMoment (volume : Measure I) j 0 = 1 / (j + 1) := by
    intro j
    rw [moment_eq, unitInterval.measurePreserving_coe.integral_comp
      unitInterval.measurableEmbedding_coe (fun x : ℝ => x ^ j)]
    change ∫ x in Set.Icc (0 : ℝ) 1, x ^ j = 1 / (j + 1)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp
  have hH : ∀ n : ℕ, (harmonic n : ℝ) = ∑ j ∈ range n, 1 / ((j : ℝ) + 1) := by
    intro n
    simp [harmonic]
  have hformula : ∀ n : ℕ, 1 ≤ n →
      breakEven (volume : Measure I) n = 1 - n / ((n + 1) * (harmonic n : ℝ)) := by
    intro n hn
    have hpos : 0 < (harmonic n : ℝ) := by
      rw [hH]
      exact sum_pos (fun j _ => by positivity) (nonempty_range_iff.2 (by omega))
    have hS : ∑ j ∈ range n, unitIntervalMoment (volume : Measure I) (j + 1) 0 =
        (harmonic n : ℝ) + 1 / ((n : ℝ) + 1) - 1 := by
      have h := sum_range_succ' (fun j => 1 / ((j : ℝ) + 1)) n
      rw [sum_range_succ] at h
      simp only [hm, Nat.cast_add, Nat.cast_one, hH]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, div_one] at h
      linarith
    have hD : ∑ j ∈ range n, unitIntervalMoment (volume : Measure I) j 0 = (harmonic n : ℝ) := by
      simp only [hm, hH]
    rw [breakEven, hS, hD]
    field_simp
    ring
  have h1 : (harmonic 1 : ℝ) = 1 := by simp [harmonic]
  have h2 : (harmonic 2 : ℝ) = 3 / 2 := by simp [harmonic, sum_range_succ]; norm_num
  have h3 : (harmonic 3 : ℝ) = 11 / 6 := by simp [harmonic, sum_range_succ]; norm_num
  refine ⟨hm, hformula, ?_, ?_, ?_⟩
  · rw [hformula 1 le_rfl, h1]; norm_num
  · rw [hformula 2 (by norm_num), h2]; norm_num
  · rw [hformula 3 (by norm_num), h3]; norm_num

/-- **When the first play of a new option succeeds with probability $m_1 = E p$, its first two plays
with probability $m_2 = E p^2$ and its second play with probability $m_1$, some rule for two rounds
does strictly better on average than playing a known option that pays $\lambda$ twice exactly when
$\lambda < \lambda_2 = (m_1 + m_2)/(1 + m_1)$.** Let $P$ be a measure on a measurable space $\Omega$
and let $X_0, X_1, \dots$ be measurable functions from $\Omega$ to $\{0, 1\}$, where $X_t$ is the
outcome of the play $t$ of the new option, counted from $0$ ($1$ for a success, $0$ for a failure).
Let $\rho$ be a probability measure on $[0, 1]$, the prior law of the success probability $p$ of the
new option, with moments $m_j = \int q^j \, d\rho(q)$, so that $m_0 = 1$. Assume that
$P(\Omega) = 1$, $P(X_0 = 1) = m_1$, $P(X_0 = X_1 = 1) = m_2$ and $P(X_1 = 1) = m_1$. A rule for two
rounds chooses the option of the first round, the new one or the known one, which pays $\lambda$,
and the option of the second round as a function of what the first round showed: the outcome of the
new option if it was played, nothing otherwise. Its reward is the sum of what it brings in the two
rounds, where the $k$-th play of the new option, counted from $0$, brings $X_k$. Let
$\lambda_2 = (m_1 + m_2)/(1 + m_1)$. Then for every real $\lambda$, some rule for two rounds has a
mean reward larger than $2\lambda$ if and only if $\lambda < \lambda_2$.

Source: derived here. Background: R. N. Bradt, S. M. Johnson and S. Karlin, *On Sequential Designs
for Maximizing the Sum of n Observations*, Ann. Math. Statist. 27 (1956), 1060–1074 (not read;
unverified). -/
theorem two_rounds (hX : ∀ t, Measurable (X t))
    (hrun : ∀ k ≤ 2, P.real {ω | ∀ t < k, X t ω = true} = unitIntervalMoment ρ k 0)
    (hsecond : P.real {ω | X 1 ω = true} = unitIntervalMoment ρ 1 0) (v : ℝ) :
    (∃ (first : Bool) (second : Option Bool → Bool),
      2 * v < ∫ ω, twoRoundReward v first second (fun t => X t ω) ∂P) ↔
      v < breakEven ρ 2 := by
  have hP := isProbabilityMeasure_of_run (hrun 0 (by norm_num))
  set m1 := unitIntervalMoment ρ 1 0 with hm1
  set m2 := unitIntervalMoment ρ 2 0 with hm2
  set E0 : Set Ω := {ω | X 0 ω = true} with hE0
  set E1 : Set Ω := {ω | X 1 ω = true} with hE1
  set E01 : Set Ω := {ω | X 0 ω = true ∧ X 1 ω = true} with hE01
  have mE0 : MeasurableSet E0 := hX 0 (measurableSet_singleton true)
  have mE1 : MeasurableSet E1 := hX 1 (measurableSet_singleton true)
  have mE01 : MeasurableSet E01 := mE0.inter mE1
  have pE0 : P.real E0 = m1 := by
    have h := hrun 1 (by norm_num)
    have he : {ω | ∀ t < 1, X t ω = true} = E0 := by
      ext ω
      simp [hE0]
    rwa [he] at h
  have pE01 : P.real E01 = m2 := by
    have h := hrun 2 le_rfl
    have he : {ω | ∀ t < 2, X t ω = true} = E01 := by
      ext ω
      simp only [Set.mem_ofPred_eq, hE01]
      constructor
      · intro h'
        exact ⟨h' 0 (by norm_num), h' 1 (by norm_num)⟩
      · rintro ⟨h0, h1⟩ t ht
        interval_cases t
        · exact h0
        · exact h1
    rwa [he] at h
  set g0 := E0.indicator (1 : Ω → ℝ) with hg0
  set g1 := E1.indicator (1 : Ω → ℝ) with hg1
  set g01 := E01.indicator (1 : Ω → ℝ) with hg01
  have i0 : Integrable g0 P := (integrable_const (1 : ℝ)).indicator mE0
  have i1 : Integrable g1 P := (integrable_const (1 : ℝ)).indicator mE1
  have i01 : Integrable g01 P := (integrable_const (1 : ℝ)).indicator mE01
  -- The mean of a function of the first two outcomes.
  have hfun : ∀ f : Bool → Bool → ℝ, ∫ ω, f (X 0 ω) (X 1 ω) ∂P =
      (f true true - f true false - f false true + f false false) * m2 +
        (f true false - f false false) * m1 + (f false true - f false false) * m1 +
          f false false := by
    intro f
    have hpt : ∀ ω, f (X 0 ω) (X 1 ω) =
        (f true true - f true false - f false true + f false false) * g01 ω +
          (f true false - f false false) * g0 ω + (f false true - f false false) * g1 ω +
            f false false := by
      intro ω
      simp only [hg0, hg1, hg01, hE0, hE1, hE01, Set.indicator_apply, Set.mem_ofPred_eq,
        Pi.one_apply]
      cases X 0 ω <;> cases X 1 ω <;> norm_num
      ring
    simp_rw [hpt]
    have j1 : Integrable (fun ω => (f true true - f true false - f false true + f false false) *
        g01 ω) P := i01.const_mul _
    have j2 : Integrable (fun ω => (f true false - f false false) * g0 ω) P := i0.const_mul _
    have j3 : Integrable (fun ω => (f false true - f false false) * g1 ω) P := i1.const_mul _
    have j12 : Integrable (fun ω => (f true true - f true false - f false true + f false false) *
        g01 ω + (f true false - f false false) * g0 ω) P := j1.add j2
    have j123 : Integrable (fun ω => (f true true - f true false - f false true + f false false) *
        g01 ω + (f true false - f false false) * g0 ω + (f false true - f false false) * g1 ω) P :=
      j12.add j3
    rw [integral_add j123 (integrable_const _), integral_add j12 j3,
      integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, hg0, hg1, hg01, integral_indicator_one mE0,
      integral_indicator_one mE1, integral_indicator_one mE01, pE0, pE01, hsecond]
  have hm1p := moment_nonneg ρ 1
  have hm1l := moment_le_one ρ 1
  have hm2l : m2 ≤ m1 := moment_succ_le ρ 1
  have hsq : m1 * m1 ≤ m2 := by
    have h := moment_cross ρ (j := 0) (n := 1) zero_le_one
    rwa [moment_zero, one_mul] at h
  have hb2 : breakEven ρ 2 = (m1 + m2) / (1 + m1) := by
    simp [breakEven, sum_range_succ, moment_zero, hm1, hm2]
  have hpos : 0 < 1 + m1 := by linarith
  rw [hb2, lt_div_iff₀ hpos]
  constructor
  · rintro ⟨first, second, hlt⟩
    by_contra hle
    push Not at hle
    have hvm : m1 ≤ v := by nlinarith
    have hprod : 0 ≤ (v - m1) * (2 - m1) := mul_nonneg (by linarith) (by linarith)
    set F : Bool → Bool → ℝ := fun a b =>
      twoRoundReward v first second (fun t => if t = 0 then a else b) with hF'
    have hE : ∫ ω, twoRoundReward v first second (fun t => X t ω) ∂P =
        ∫ ω, F (X 0 ω) (X 1 ω) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω => by simp [hF', twoRoundReward])
    rw [hE, hfun F] at hlt
    simp only [hF'] at hlt
    rcases first
    · cases hN : second none <;> simp [twoRoundReward, hN] at hlt <;> nlinarith
    · cases hT : second (some true) <;> cases hF : second (some false) <;>
        simp [twoRoundReward, hT, hF] at hlt <;> nlinarith
  · intro hv
    refine ⟨true, fun o => o.getD false, ?_⟩
    set F : Bool → Bool → ℝ := fun a b =>
      twoRoundReward v true (fun o => o.getD false) (fun t => if t = 0 then a else b) with hF'
    have hE : ∫ ω, twoRoundReward v true (fun o => o.getD false) (fun t => X t ω) ∂P =
        ∫ ω, F (X 0 ω) (X 1 ω) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω => by simp [hF', twoRoundReward])
    rw [hE, hfun F]
    simp [hF', twoRoundReward]
    nlinarith

end Cslib.MachineLearning.Bandit.TryingANewArm
