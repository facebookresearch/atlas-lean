/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Count
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.NumberTheory.BalLogarithmicIntegralSum

/-! # An exploration bonus that is too small costs a power of the horizon

UCB1 plays each arm once and then, after $t$ rounds, an arm of largest index: the mean of its
rewards plus the bonus $\sqrt{2 \log t/N}$, where $N$ is its number of plays so far. The constant
$2$ is large in practice, and one is tempted to lower it. This module shows what happens if it is
too small.

Take two arms. The first always pays $c > 0$. The rewards of the second are independent, and each
is $0$ with probability at least $1 - p$, for some $p \le 1$. The index rule with constant $a$
plays each arm once and then, after $t \ge 2$ rounds, an arm maximizing
$\bar x + \sqrt{a \log t/N}$, with ties broken in any way; for $a \le 0$ the bonus is $0$ and the
rule is greedy. The $k$-th play of an arm gives the $k$-th entry of its sequence of rewards, and
the first $n$ rounds are the rounds $0, \dots, n - 1$.

* `IsBonusRun`: the runs of this rule on given sequences of rewards, for any number of arms.
* `count_le_of_zeros`: if the first $m \ge 1$ rewards of the second arm are $0$ and
  $a \log n \le c^2 m$, the second arm is played at most $m$ times in the first $n$ rounds.
* `lintegral_count_ge`: this happens with probability at least $(1 - p)^m$, and the first arm is
  played at least $(n - m)(1 - p)^m$ times on average.
* `lintegral_count_ge_rpow`: for $a \ge 0$, with $\beta = a \log(1/(1 - p))/c^2$, the first arm
  is played at least $(n - a \log n/c^2 - 1)(1 - p) n^{-\beta}$ times on average, and at least
  $\frac{1 - p}{2} n^{1 - \beta}$ times for every large $n$; when $p < 1$ and $\beta < 1$, for
  every real $a$, more than any multiple of $\log n$.

**Reading.** When the second arm pays $1$ with probability $p > c$ and $0$ otherwise, it is the
better arm, and the regret of the first $n$ rounds is $p - c$ times the expected number of plays of
the first arm. A few failures at the start are enough: after $m$ rewards $0$ the index of the
second arm is at most $\sqrt{a \log n/m} \le c$, below that of the first arm, and the bonus grows
too slowly to try it again. For $c = 1/2$ and $p$ above $1/2$ the condition $\beta < 1$ reads
$a < 1/(4 \log(1/(1 - p)))$, which tends to $1/(4 \log 2) \approx 0.36$ as $p$ decreases to $1/2$:
every constant $a < 1/(4 \log 2)$ has, on some problem, a regret at least of the order of a
positive power of $n$; for $a \le 0$ it is of the order of $n$, already after one reward $0$. Other
values of $c$ cover the constants up to the maximum of $c^2/\log(1/(1 - c))$, about $0.41$ at
$c \approx 0.72$ (not formalized). With $a = 2$ the rule is UCB1, whose expected number of plays of
an arm of smaller mean is at most of the order of $\log n$ on every problem with rewards in
$[0, 1]$. Nothing is claimed for the constants between about $0.41$ and $2$, nor that a small
constant is bad on a given problem or for a short horizon.

The averages are lower Lebesgue integrals of the numbers of plays, for every run; they are
expectations whenever these numbers are measurable, as for a rule that breaks ties in a fixed
order.

## References

* J.-Y. Audibert, R. Munos and Cs. Szepesvári, *Exploration–exploitation tradeoff using variance
  estimates in multi-armed bandits*, Theoretical Computer Science 410(19) (2009), 1876–1902 (not
  read; unverified)
-/

@[expose] public section

open Real Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Cslib.MachineLearning.Bandit.SmallBonus

variable {K : ℕ}

/-- **Runs of the index rule with bonus $\sqrt{a \log t/N}$ on sequences of rewards.** Let $K$ be
a number of arms, $a$ a real number, and for each arm $j$ let $x_{j,0}, x_{j,1}, \dots$ be real
numbers: the $k$-th play of arm $j$, counted from $0$, gives the reward $x_{j,k}$. An arm sequence
$A_0, A_1, \dots$, which plays arm $A_t$ in round $t$, is a run of the index rule with constant $a$
when:

1. its first $K$ rounds play each arm once, in any order;
2. after $t \ge K$ rounds it plays an arm $j$ maximizing $\bar x_j + \sqrt{a \log t/N_j}$, where
  $N_j$ is the number of rounds $u < t$ with $A_u = j$ and
  $\bar x_j = (x_{j,0} + \dots + x_{j,N_j - 1})/N_j$; ties may be broken in any way.

The logarithm is natural and the square root of a negative number is $0$, so for $a \le 0$ the
rule plays an arm of largest mean. For $a = 2$ the rule is UCB1.

Source: introduced here. Background: J.-Y. Audibert, R. Munos and Cs. Szepesvári,
*Exploration–exploitation tradeoff using variance estimates in multi-armed bandits*, Theoretical
Computer Science 410(19) (2009), 1876–1902 (not read; unverified). -/
def IsBonusRun (a : ℝ) (x : Fin K → ℕ → ℝ) (A : ℕ → Fin K) : Prop :=
  (∀ j, Nat.count (A · = j) K = 1) ∧
    ∀ t, K ≤ t → ∀ j,
      (∑ m ∈ range (Nat.count (A · = j) t), x j m) / Nat.count (A · = j) t +
          √(a * log t / Nat.count (A · = j) t) ≤
        (∑ m ∈ range (Nat.count (A · = A t) t), x (A t) m) / Nat.count (A · = A t) t +
          √(a * log t / Nat.count (A · = A t) t)

-- With two arms, the plays of the two arms add up to the number of rounds.
private theorem count_zero_add_count_one (A : ℕ → Fin 2) (n : ℕ) :
    Nat.count (A · = 0) n + Nat.count (A · = 1) n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ]
    rcases Fin.exists_fin_two.1 ⟨A n, rfl⟩ with h | h <;> simp [h] <;> omega

/-- **If the first $m \ge 1$ rewards of the second arm are $0$ and $a \log n \le c^2 m$, the index
rule with bonus $\sqrt{a \log t/N}$ plays this arm at most $m$ times in the first $n$ rounds, and
the arm that always pays $c > 0$ at least $n - m$ times.** Take two arms, the first and the second,
and real numbers $a$ and $c > 0$. Let $x_{j,0}, x_{j,1}, \dots$ be the rewards of arm $j$, every
reward of the first arm being $c$, and let $A$ be a run of the index rule with constant $a$ on
them: each arm is played once in the first two rounds, and after $t \ge 2$ rounds an arm
maximizing the mean of its rewards plus $\sqrt{a \log t/N}$ is played, where $N$ is its number of
plays so far, with ties broken in any way. Let $n$ and $m \ge 1$ be natural numbers with
$a \log n \le c^2 m$, and suppose that the first $m$ rewards of the second arm are $0$. Then among
the rounds $0, \dots, n - 1$:

1. the second arm is played at most $m$ times;
2. the first arm is played at least $n - m$ times (an empty statement when $m \ge n$).

The logarithm is natural, and for $a \le 0$ the bonus is $0$.

Source: derived here. Background: J.-Y. Audibert, R. Munos and Cs. Szepesvári,
*Exploration–exploitation tradeoff using variance estimates in multi-armed bandits*, Theoretical
Computer Science 410(19) (2009), 1876–1902 (not read; unverified). -/
theorem count_le_of_zeros {a c : ℝ} (hc : 0 < c) {x : Fin 2 → ℕ → ℝ} (hx0 : ∀ k, x 0 k = c)
    {A : ℕ → Fin 2} (hA : IsBonusRun a x A) {n m : ℕ} (hm : 1 ≤ m)
    (hmn : a * log n ≤ c ^ 2 * m) (hx1 : ∀ k < m, x 1 k = 0) :
    Nat.count (A · = 1) n ≤ m ∧ n - m ≤ Nat.count (A · = 0) n := by
  obtain ⟨hstart, hmax⟩ := hA
  have h1 : Nat.count (A · = 1) n ≤ m := by
    -- By induction on the number of rounds, arm `1` is never played more than `m` times.
    suffices h : ∀ t ≤ n, Nat.count (A · = 1) t ≤ m from h n le_rfl
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro htn
      have ih := ih (by omega)
      by_cases ht : t < 2
      · calc Nat.count (A · = 1) (t + 1) ≤ Nat.count (A · = 1) 2 :=
            Nat.count_monotone _ (by omega)
          _ = 1 := hstart 1
          _ ≤ m := hm
      rw [not_lt] at ht
      rw [Nat.count_succ]
      by_cases hlt : Nat.count (A · = 1) t < m
      · split_ifs <;> omega
      have heq : Nat.count (A · = 1) t = m := le_antisymm ih (not_lt.1 hlt)
      -- After `m` plays of arm `1`, all of reward `0`, arm `0` has the larger index.
      have hA1 : A t ≠ 1 := by
        intro hAt
        have h := hmax t ht 0
        rw [hAt, heq] at h
        have hN0 : 1 ≤ Nat.count (A · = 0) t :=
          (hstart 0).symm.le.trans (Nat.count_monotone _ ht)
        have hN0' : (0 : ℝ) < Nat.count (A · = 0) t := by exact_mod_cast hN0
        have hsum0 : (∑ k ∈ range (Nat.count (A · = 0) t), x 0 k) /
            Nat.count (A · = 0) t = c := by
          simp only [hx0, sum_const, card_range, nsmul_eq_mul]
          field_simp
        have hsum1 : ∑ k ∈ range m, x 1 k = 0 :=
          sum_eq_zero fun k hk ↦ hx1 k (mem_range.1 hk)
        rw [hsum0, hsum1, zero_div, zero_add] at h
        have hm' : (0 : ℝ) < m := by exact_mod_cast hm
        have hlogt : 0 < log t := log_pos (by exact_mod_cast (by omega : 1 < t))
        rcases le_or_gt a 0 with ha | ha
        · have : √(a * log t / m) = 0 :=
            sqrt_eq_zero'.2 (div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg ha hlogt.le) hm'.le)
          rw [this] at h
          linarith [sqrt_nonneg (a * log t / Nat.count (A · = 0) t)]
        · have hle : a * log t / m ≤ c ^ 2 := by
            rw [div_le_iff₀ hm']
            calc a * log t ≤ a * log n := by
                  refine mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_) ha.le
                  exact_mod_cast (by omega : t ≤ n)
              _ ≤ c ^ 2 * m := hmn
          have h2 : √(a * log t / m) ≤ c := by
            calc √(a * log t / m) ≤ √(c ^ 2) := sqrt_le_sqrt hle
              _ = c := sqrt_sq hc.le
          have h3 : 0 < √(a * log t / Nat.count (A · = 0) t) :=
            sqrt_pos.2 (div_pos (mul_pos ha hlogt) hN0')
          linarith
      simp [hA1, heq]
  refine ⟨h1, ?_⟩
  have := count_zero_add_count_one A n
  omega

/-- **If each reward of the second arm is $0$ with probability at least $1 - p$, independently,
then with probability at least $(1 - p)^m$ the index rule with bonus $\sqrt{a \log t/N}$ plays this
arm at most $m$ times in the first $n$ rounds, and the arm that always pays $c > 0$ is played at
least $(n - m)(1 - p)^m$ times on average, whenever $m \ge 1$ and $a \log n \le c^2 m$.** Let
$(\Omega, P)$ be a probability space and $a$, $c > 0$ and $p \le 1$ real numbers. Take two arms:
the first pays $c$ at every play, and the $k$-th play of the second, counted from $0$, gives a
random reward $Y_k$. The rewards $Y_0, Y_1, \dots$ are measurable and independent, and each is
$0$ with probability at least $1 - p$. For each outcome let $A$ be a run of the index rule with
constant $a$ on these rewards: each arm is played once in the first two rounds, and after
$t \ge 2$ rounds an arm maximizing the mean of its rewards plus $\sqrt{a \log t/N}$ is played,
where $N$ is its number of plays so far, with ties broken in any way. Let $n$ and $m \ge 1$ be
natural numbers with $a \log n \le c^2 m$, and let $N_1(n)$ and $N_2(n)$ be the numbers of plays of
the first and of the second arm in the rounds $0, \dots, n - 1$.

1. $P(N_2(n) \le m) \ge (1 - p)^m$.
2. The average of $N_1(n)$ is at least $(n - m)(1 - p)^m$.

The average is the lower Lebesgue integral, which is the expectation when $N_1(n)$ is measurable,
and the probability of item 1 is the outer measure of the event. When $m > n$ the bound of item 2 is
negative and says nothing. When the second arm pays $1$ with probability $p > c$ and $0$
otherwise, the regret of the first $n$ rounds is $p - c$ times the expectation of $N_1(n)$.

Source: derived here. Background: J.-Y. Audibert, R. Munos and Cs. Szepesvári,
*Exploration–exploitation tradeoff using variance estimates in multi-armed bandits*, Theoretical
Computer Science 410(19) (2009), 1876–1902 (not read; unverified). -/
theorem lintegral_count_ge {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {a c p : ℝ}
    (hc : 0 < c) (hp : p ≤ 1) {X : Fin 2 → ℕ → Ω → ℝ} (hX0 : ∀ k ω, X 0 k ω = c)
    (hmeas : ∀ k, Measurable (X 1 k)) (hindep : iIndepFun (X 1) μ)
    (hzero : ∀ k, 1 - p ≤ μ.real {ω | X 1 k ω = 0}) {A : Ω → ℕ → Fin 2}
    (hA : ∀ ω, IsBonusRun a (fun j k ↦ X j k ω) (A ω)) {n m : ℕ} (hm : 1 ≤ m)
    (hmn : a * log n ≤ c ^ 2 * m) :
    (1 - p) ^ m ≤ μ.real {ω | Nat.count (A ω · = 1) n ≤ m} ∧
    ENNReal.ofReal ((n - m) * (1 - p) ^ m) ≤ ∫⁻ ω, (Nat.count (A ω · = 0) n : ℝ≥0∞) ∂μ := by
  have hprob := hindep.isProbabilityMeasure
  -- The event that the first `m` rewards of arm `1` are all `0`.
  set E : Set Ω := ⋂ k ∈ range m, {ω | X 1 k ω = 0} with hE
  have hEm : MeasurableSet E :=
    Finset.measurableSet_biInter _ fun k _ ↦ measurableSet_eq_fun (hmeas k) measurable_const
  have hEprob : (1 - p) ^ m ≤ μ.real E := by
    have hmul : μ E = ∏ k ∈ range m, μ {ω | X 1 k ω = 0} :=
      hindep.meas_biInter fun k _ ↦ ⟨{0}, measurableSet_singleton 0, rfl⟩
    rw [measureReal_def, hmul, ENNReal.toReal_prod]
    calc (1 - p) ^ m = ∏ _k ∈ range m, (1 - p) := by rw [prod_const, card_range]
      _ ≤ ∏ k ∈ range m, μ.real {ω | X 1 k ω = 0} :=
          prod_le_prod₀ (fun _ _ ↦ by linarith) fun k _ ↦ hzero k
  -- On this event arm `1` is played at most `m` times.
  have hsub : ∀ ω ∈ E, Nat.count (A ω · = 1) n ≤ m ∧ n - m ≤ Nat.count (A ω · = 0) n := by
    intro ω hω
    simp only [hE, Set.mem_iInter, Set.mem_ofPred_eq, mem_range] at hω
    exact count_le_of_zeros hc (fun k ↦ hX0 k ω) (hA ω) hm hmn hω
  refine ⟨hEprob.trans (measureReal_mono fun ω hω ↦ (hsub ω hω).1), ?_⟩
  rcases le_or_gt (m : ℝ) n with hmn' | hmn'
  · calc ENNReal.ofReal ((n - m) * (1 - p) ^ m)
        = ENNReal.ofReal (n - m) * ENNReal.ofReal ((1 - p) ^ m) :=
          ENNReal.ofReal_mul (by linarith)
      _ ≤ ENNReal.ofReal (n - m) * μ E := by
          gcongr
          exact ENNReal.ofReal_le_of_le_toReal hEprob
      _ = ∫⁻ ω, E.indicator (fun _ ↦ ENNReal.ofReal (n - m)) ω ∂μ := by
          rw [lintegral_indicator_const hEm, mul_comm]
      _ ≤ ∫⁻ ω, (Nat.count (A ω · = 0) n : ℝ≥0∞) ∂μ := by
          refine lintegral_mono fun ω ↦ ?_
          by_cases hω : ω ∈ E
          · rw [Set.indicator_of_mem hω]
            have h := (hsub ω hω).2
            have hm_le : m ≤ n := by exact_mod_cast hmn'
            rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast]
            have : ((n - m : ℕ) : ℝ) = n - m := by rw [Nat.cast_sub hm_le]
            rw [← this]
            exact_mod_cast h
          · rw [Set.indicator_of_notMem hω]
            exact zero_le
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (pow_nonneg (by linarith) m))]
    exact zero_le

-- A positive multiple of a positive power of `n` grows faster than `log n`.
private theorem tendsto_mul_rpow_div_log {K s : ℝ} (hK : 0 < K) (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ K * (n : ℝ) ^ s / log n) atTop atTop := by
  refine (((Real.tendsto_rpow_div_log_atTop hs).const_mul_atTop hK).comp
    tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp only [Function.comp_apply, mul_div_assoc]

/-- **For $a \ge 0$ the arm that always pays $c > 0$ is played on average at least
$(n - a \log n/c^2 - 1)(1 - p) n^{-\beta}$ times in $n$ rounds, and at least
$\frac{1 - p}{2} n^{1 - \beta}$ times for every large $n$, with $\beta = a \log(1/(1 - p))/c^2$;
for every real $a$, when $p < 1$ and $\beta < 1$, it is played more than any multiple of
$\log n$.** Let $(\Omega, P)$ be a probability space and $a$, $c > 0$ and $p \le 1$ real numbers.
Take two arms: the first pays $c$ at every play, and the $k$-th play of the second, counted from
$0$, gives a random reward $Y_k$. The rewards $Y_0, Y_1, \dots$ are measurable and independent,
and each is $0$ with probability at least $1 - p$. For each outcome let $A$ be a run of the index
rule with constant $a$ on these rewards: each arm is played once in the first two rounds, and
after $t \ge 2$ rounds an arm maximizing the mean of its rewards plus $\sqrt{a \log t/N}$ is
played, where $N$ is its number of plays so far, with ties broken in any way. Let $E(n)$ be the
average number of plays of the first arm in the rounds $0, \dots, n - 1$, and
$\beta = a \log(1/(1 - p))/c^2$.

1. If $a \ge 0$, then $E(n) \ge (n - a \log n/c^2 - 1)(1 - p)\, n^{-\beta}$ for every natural
  number $n$.
2. If $a \ge 0$, then $E(n) \ge \frac{1 - p}{2} n^{1 - \beta}$ for every large $n$.
3. If $p < 1$ and $a \log(1/(1 - p)) < c^2$, that is $\beta < 1$, then $E(n)/\log n$ tends to
  infinity.

The logarithm is natural, $n^{-\beta}$ is the real power, and the average is the lower Lebesgue
integral, which is the expectation when the number of plays is measurable. For $\beta < 1$ the
exponent $1 - \beta$ is positive. When the second arm pays $1$ with probability $p > c$ and $0$
otherwise, the regret of the first $n$ rounds is $p - c$ times the expectation of the number of
plays of the first arm.

Source: derived here. Background: J.-Y. Audibert, R. Munos and Cs. Szepesvári,
*Exploration–exploitation tradeoff using variance estimates in multi-armed bandits*, Theoretical
Computer Science 410(19) (2009), 1876–1902 (not read; unverified). -/
theorem lintegral_count_ge_rpow {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {a c p : ℝ} (hc : 0 < c) (hp : p ≤ 1) {X : Fin 2 → ℕ → Ω → ℝ} (hX0 : ∀ k ω, X 0 k ω = c)
    (hmeas : ∀ k, Measurable (X 1 k)) (hindep : iIndepFun (X 1) μ)
    (hzero : ∀ k, 1 - p ≤ μ.real {ω | X 1 k ω = 0}) {A : Ω → ℕ → Fin 2}
    (hA : ∀ ω, IsBonusRun a (fun j k ↦ X j k ω) (A ω)) :
    let β := a * log (1 / (1 - p)) / c ^ 2
    let N : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ ω, (Nat.count (A ω · = 0) n : ℝ≥0∞) ∂μ
    (0 ≤ a → ∀ n : ℕ,
      ENNReal.ofReal ((n - a * log n / c ^ 2 - 1) * (1 - p) * (n : ℝ) ^ (-β)) ≤ N n) ∧
    (0 ≤ a → ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((1 - p) / 2 * (n : ℝ) ^ (1 - β)) ≤ N n) ∧
    (p < 1 → a * log (1 / (1 - p)) < c ^ 2 →
      Tendsto (fun n : ℕ ↦ (N n).toReal / log n) atTop atTop) := by
  intro β N
  have hprob := hindep.isProbabilityMeasure
  have hp0 : 0 ≤ 1 - p := by linarith
  -- A probability is at most one, so `0 ≤ p`.
  have hpnn : 0 ≤ p := by linarith [hzero 0, measureReal_le_one (μ := μ) (s := {ω | X 1 0 ω = 0})]
  -- The expected number of plays is finite.
  have hNtop : ∀ n, N n ≠ ⊤ := by
    intro n
    refine ne_top_of_le_ne_top (b := (n : ℝ≥0∞)) (ENNReal.natCast_ne_top n) ?_
    calc N n ≤ ∫⁻ _, (n : ℝ≥0∞) ∂μ :=
          lintegral_mono fun ω ↦ by exact_mod_cast Nat.count_le _
      _ = n := by rw [lintegral_const, measure_univ, mul_one]
  -- The bound for one horizon `n`.
  have item1 : 0 ≤ a → ∀ n : ℕ,
      ENNReal.ofReal ((n - a * log n / c ^ 2 - 1) * (1 - p) * (n : ℝ) ^ (-β)) ≤ N n := by
    intro ha n
    set x := a * log n / c ^ 2 with hx
    have hlogn : 0 ≤ log n := log_natCast_nonneg n
    have hx0 : 0 ≤ x := div_nonneg (mul_nonneg ha hlogn) (by positivity)
    by_cases hpos : (n : ℝ) - x - 1 ≤ 0
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hpos hp0) (rpow_nonneg (Nat.cast_nonneg n) _))]
      exact zero_le
    rw [not_le] at hpos
    have hn : (0 : ℝ) < n := by linarith
    set m := max 1 ⌈x⌉₊ with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hxm : x ≤ m := (Nat.le_ceil x).trans (by exact_mod_cast le_max_right _ _)
    have hmn : a * log n ≤ c ^ 2 * m := by
      have : a * log n = c ^ 2 * x := by rw [hx]; field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left hxm (by positivity)
    have hmx : (m : ℝ) ≤ x + 1 := by
      rcases le_total ⌈x⌉₊ 1 with h | h
      · rw [hm, max_eq_left h]
        push_cast
        linarith
      · rw [hm, max_eq_right h]
        exact (Nat.ceil_lt_add_one hx0).le
    refine le_trans ?_ (lintegral_count_ge hc hp hX0 hmeas hindep hzero hA hm1 hmn).2
    refine ENNReal.ofReal_le_ofReal ?_
    -- `(1 - p) n^{-β} = (1 - p)^{x + 1} ≤ (1 - p)^m`.
    have hpow : (1 - p) * (n : ℝ) ^ (-β) ≤ (1 - p) ^ m := by
      rcases hp.lt_or_eq with hp1 | hp1
      · have hb : 0 < 1 - p := by linarith
        have hexp : (n : ℝ) ^ (-β) = (1 - p) ^ x := by
          rw [rpow_def_of_pos hn, rpow_def_of_pos hb, hx]
          congr 1
          simp only [β, one_div, log_inv]
          field_simp
        rw [hexp, ← rpow_natCast, mul_comm, ← rpow_add_one hb.ne']
        exact rpow_le_rpow_of_exponent_ge hb (by linarith) hmx
      · rw [hp1, sub_self, zero_mul, zero_pow (by omega)]
    calc (n - x - 1) * (1 - p) * (n : ℝ) ^ (-β)
        = (n - x - 1) * ((1 - p) * (n : ℝ) ^ (-β)) := by ring
      _ ≤ (n - m) * (1 - p) ^ m :=
          mul_le_mul (by linarith) hpow (mul_nonneg hp0 (rpow_nonneg hn.le _)) (by linarith)
  -- Eventually `a log n / c² + 1 ≤ n / 2`.
  have item2 : 0 ≤ a → ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((1 - p) / 2 * (n : ℝ) ^ (1 - β)) ≤ N n := by
    intro ha
    have hε : 0 < c ^ 2 / (4 * (a + 1)) := by positivity
    have hlog : ∀ᶠ n : ℕ in atTop, log n ≤ c ^ 2 / (4 * (a + 1)) * n := by
      have h := (isLittleO_log_id_atTop.bound hε).filter_mono le_rfl
      filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
      simp only [id, norm_eq_abs] at hn
      rw [abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n)] at hn
      exact (le_abs_self _).trans hn
    filter_upwards [hlog, eventually_ge_atTop 4] with n hn hn4
    have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    have hnpos : (0 : ℝ) < n := by linarith
    have hlogn : 0 ≤ log n := log_natCast_nonneg n
    have hhalf : (n : ℝ) / 2 ≤ n - a * log n / c ^ 2 - 1 := by
      have h1 : a * log n ≤ c ^ 2 * n / 4 := by
        calc a * log n ≤ (a + 1) * log n := by nlinarith
          _ ≤ (a + 1) * (c ^ 2 / (4 * (a + 1)) * n) :=
              mul_le_mul_of_nonneg_left hn (by linarith)
          _ = c ^ 2 * n / 4 := by field_simp
      have h2 : a * log n / c ^ 2 ≤ n / 4 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (item1 ha n)
    rw [show (1 : ℝ) - β = 1 + -β by ring, rpow_add hnpos, rpow_one]
    have hq : 0 ≤ (1 - p) * (n : ℝ) ^ (-β) := mul_nonneg hp0 (rpow_nonneg hnpos.le _)
    nlinarith
  refine ⟨item1, item2, fun hp1 hβ ↦ ?_⟩
  -- A positive power of `n` below the expected number of plays.
  have hK : 0 < (1 - p) / 2 := by linarith
  obtain ⟨s, hs, hbound⟩ : ∃ s : ℝ, 0 < s ∧
      ∀ᶠ n : ℕ in atTop, (1 - p) / 2 * (n : ℝ) ^ s ≤ (N n).toReal := by
    rcases le_or_gt 0 a with ha | ha
    · refine ⟨1 - β, ?_, ?_⟩
      · have : β < 1 := by rw [div_lt_one (by positivity)]; exact hβ
        linarith
      · filter_upwards [item2 ha] with n hn
        exact (ENNReal.ofReal_le_iff_le_toReal (hNtop n)).1 hn
    · refine ⟨1, one_pos, ?_⟩
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have hmn : a * log n ≤ c ^ 2 * (1 : ℕ) := by
        have := log_natCast_nonneg n
        push_cast
        nlinarith
      have h := (lintegral_count_ge hc hp hX0 hmeas hindep hzero hA le_rfl hmn).2
      have h' := (ENNReal.ofReal_le_iff_le_toReal (hNtop n)).1 h
      have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      push_cast at h'
      rw [rpow_one]
      nlinarith
  refine tendsto_atTop_mono' atTop ?_ (tendsto_mul_rpow_div_log hK hs)
  filter_upwards [hbound, eventually_ge_atTop 2] with n hn hn2
  have hlog : 0 < log n := log_pos (by exact_mod_cast hn2)
  exact div_le_div_of_nonneg_right hn hlog.le

end Cslib.MachineLearning.Bandit.SmallBonus
