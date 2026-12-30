/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.HoeffdingBounded
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Count

/-!
# Past observations in a bandit

Before a bandit starts, $m_a \ge 0$ rewards of each arm $a$ are already known, for instance from
logged data. How much exploration do they save? Each arm $a$ has a stack of rewards whose first
$m_a$ entries are known in advance; each pull reveals the next one. The strategy plays an arm with
no known reward if there is one, and otherwise an arm $a$ maximizing
$\hat\mu_a(n_a) + c/\sqrt{n_a}$, where $n_a$ is the number of known rewards of $a$ and
$\hat\mu_a(n_a)$ their mean. Let $b$ be an arm of largest mean and $\Delta_a = \mu_b - \mu_a$.

* On good data up to $T$, that is, $|\hat\mu_a(n) - \mu_a| \le c/\sqrt n$ for every arm $a$ and
  $1 \le n \le m_a + T$, and with no condition on $c$ or on the range of the rewards, every arm with
  $\Delta_a > 0$ is pulled at most $\max(0, 4c^2/\Delta_a^2 - m_a) + 1$ times in $T$ rounds, and
  never if $m_a > 4c^2/\Delta_a^2$; the regret is at most
  $\sum_{a : \Delta_a > 0} \Delta_a(\max(0, 4c^2/\Delta_a^2 - m_a) + 1)$. Each past observation of a
  suboptimal arm saves one pull in this bound, until none is needed; past observations of a best arm
  do not appear in it.
* When the rewards lie in $[0, 1]$, have the means $\mu_a$, are measurable, and the rewards of each
  arm are independent, the data fail to be good up to $T$ with probability at most $2N e^{-2c^2}$
  for every $c \ge 0$, with $N = KT + \sum_a m_a$; for $0 < \delta \le 1$ and
  $c^2 = \log(2N/\delta)/2$, this is at most $\delta$.

So, on a probability space and under these conditions, with probability at least $1 - \delta$ the
regret of $T$ rounds with $4c^2 = 2\log(2N/\delta)$ is at most
$\sum_{a : \Delta_a > 0} \Delta_a\bigl(\max(0, 2\log(2N/\delta)/\Delta_a^2 - m_a) + 1\bigr)$.

## Main results

* `past_observations_pulls`: the pull bound, the arms never pulled and the regret bound on good
  data.
* `past_observations_good_data`: the probability that the data are not good.

## Implementation notes

The model is the reward-stack model of UCB1: the stack of arm `a` is `x a`, the arm played at round
`t` is `A t`, and the number of pulls of `a` before round `t` is `Nat.count (A · = a) t`. The
number of known rewards is `known`, the mean of the first rewards of a stack `stackMean`, the index
`warmIndex`, the runs `IsWarmRun` and the good data `GoodData`. A run plays any arm with no known
reward, or, once every arm has one, any arm of largest index.

* When a suboptimal arm $a$ is played with $n_a \ge 1$ known rewards, every arm has one, so on good
  data $\mu_b \le$ the index of $b \le$ the index of $a \le \mu_a + 2c/\sqrt{n_a}$, and
  $n_a \le 4c^2/\Delta_a^2$. Before each pull of $a$, the number of its earlier pulls is therefore
  at most $\max(0, 4c^2/\Delta_a^2 - m_a)$ (or $0$ when $n_a = 0$), and induction over the rounds
  gives the pull bound. The regret is $\sum_a \Delta_a$ times the number of pulls of $a$.
* For each arm $a$ and $1 \le n \le m_a + T$, Hoeffding's inequality with the deviation $c/\sqrt n$
  bounds the probability of $|\hat\mu_a(n) - \mu_a| \ge c/\sqrt n$ by $2e^{-2c^2}$; there are $N$
  such pairs, and a union bound gives $2N e^{-2c^2}$.

## References

* P. Shivaswamy and T. Joachims, *Multi-armed Bandit Problems with History*, AISTATS 2012 (not read;
  unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.PastObservations

open Finset Real MeasureTheory ProbabilityTheory

variable {K : ℕ}

/-! ### The model -/

-- The number of rewards of arm `a` known before round `t`: the `m a` given in advance and those of
-- the pulls of `a` in the rounds before `t`.
@[nolint docBlame]
def known (m : Fin K → ℕ) (A : ℕ → Fin K) (a : Fin K) (t : ℕ) : ℕ :=
  m a + Nat.count (A · = a) t

-- The mean of the first `n` rewards of the stack of arm `a`.
@[nolint docBlame]
noncomputable def stackMean (x : Fin K → ℕ → ℝ) (a : Fin K) (n : ℕ) : ℝ :=
  (∑ j ∈ range n, x a j) / n

-- The index of arm `a` before round `t`: the mean of its known rewards plus `c / √n`, with `n`
-- the number of its known rewards.
@[nolint docBlame]
noncomputable def warmIndex (x : Fin K → ℕ → ℝ) (m : Fin K → ℕ) (c : ℝ) (A : ℕ → Fin K)
    (a : Fin K) (t : ℕ) : ℝ :=
  stackMean x a (known m A a t) + c / √(known m A a t)

-- A run of the strategy: at each round, an arm with no known reward, or, when every arm has a
-- known reward, an arm of largest index; ties may be broken in any way.
@[nolint docBlame]
def IsWarmRun (x : Fin K → ℕ → ℝ) (m : Fin K → ℕ) (c : ℝ) (A : ℕ → Fin K) : Prop :=
  ∀ t, known m A (A t) t = 0 ∨
    ((∀ a, 1 ≤ known m A a t) ∧ ∀ a, warmIndex x m c A a t ≤ warmIndex x m c A (A t) t)

-- Good data: the mean of the first `n` rewards of every arm `a` is within `c / √n` of its mean,
-- for `1 ≤ n ≤ m a + T`.
@[nolint docBlame]
def GoodData (x : Fin K → ℕ → ℝ) (μ : Fin K → ℝ) (m : Fin K → ℕ) (c : ℝ) (T : ℕ) : Prop :=
  ∀ a n, 1 ≤ n → n ≤ m a + T → |stackMean x a n - μ a| ≤ c / √n


/-! ### Good data and the index -/

section Index

variable {x : Fin K → ℕ → ℝ} {μ : Fin K → ℝ} {m : Fin K → ℕ} {c : ℝ} {T : ℕ} {A : ℕ → Fin K}

private theorem known_le (a : Fin K) {t : ℕ} (ht : t ≤ T) : known m A a t ≤ m a + T := by
  have := Nat.count_le (p := (A · = a)) (n := t)
  rw [known]
  omega

-- On good data, the index of a known arm is between its mean and its mean plus `2 c / √n`.
private theorem le_warmIndex (hgood : GoodData x μ m c T) {a : Fin K} {t : ℕ} (ht : t ≤ T)
    (h1 : 1 ≤ known m A a t) : μ a ≤ warmIndex x m c A a t := by
  have h := hgood a _ h1 (known_le a ht)
  rw [abs_le] at h
  rw [warmIndex]
  linarith [h.1]

private theorem warmIndex_le (hgood : GoodData x μ m c T) {a : Fin K} {t : ℕ} (ht : t ≤ T)
    (h1 : 1 ≤ known m A a t) :
    warmIndex x m c A a t ≤ μ a + 2 * c / √(known m A a t) := by
  have h := hgood a _ h1 (known_le a ht)
  rw [abs_le] at h
  rw [warmIndex]
  have : 2 * c / √(known m A a t) = c / √(known m A a t) + c / √(known m A a t) := by ring
  linarith [h.2]

-- At a round before `T` where a suboptimal arm is played with known rewards, their number is at
-- most `4 c² / Δ²`.
private theorem known_le_of_play (hA : IsWarmRun x m c A) {b : Fin K}
    (hgood : GoodData x μ m c T) {a : Fin K} (ha : μ a < μ b) {t : ℕ} (ht : t < T)
    (hplay : A t = a) (h1 : 1 ≤ known m A a t) :
    (known m A a t : ℝ) ≤ 4 * c ^ 2 / (μ b - μ a) ^ 2 := by
  rcases hA t with h0 | ⟨hall, hmax⟩
  · rw [hplay] at h0
    omega
  · have hb1 := le_warmIndex hgood ht.le (hall b)
    have hab := hmax b
    rw [hplay] at hab
    have ha1 := warmIndex_le hgood ht.le h1
    have hk : (0 : ℝ) < known m A a t := by exact_mod_cast h1
    have hs : 0 < √(known m A a t : ℝ) := Real.sqrt_pos.mpr hk
    have hΔ : 0 < μ b - μ a := sub_pos.mpr ha
    have h2 : (μ b - μ a) * √(known m A a t : ℝ) ≤ 2 * c := by
      have : μ b - μ a ≤ 2 * c / √(known m A a t : ℝ) := by linarith
      rwa [le_div_iff₀ hs] at this
    have hc : 0 ≤ 2 * c := le_trans (mul_nonneg hΔ.le hs.le) h2
    have h3 : (μ b - μ a) ^ 2 * (known m A a t : ℝ) ≤ (2 * c) ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg hΔ.le hs.le) h2 2
      rwa [mul_pow, Real.sq_sqrt hk.le] at this
    rw [le_div_iff₀ (pow_pos hΔ 2)]
    nlinarith

end Index

/-! ### The theorems -/

/-- **With $m$ past observations of a suboptimal arm, upper confidence bounds pull it at most
$\max(0, 4c^2/\Delta^2 - m) + 1$ times on good data.** A bandit has $K$ arms, and arm $a$ has a
stack of rewards $x_a(0), x_a(1), \dots$: the first $m_a$ of them are known in advance, and each
pull of $a$ reveals the next one. Rounds are numbered $0, 1, \dots$; before round $t$, arm $a$ has
$n_a(t)$ known rewards, $m_a$ plus the number of its pulls in the earlier rounds, and
$\hat\mu_a(n)$ is the mean of the first $n$ rewards of its stack. With a real number $c$, the
strategy plays at each round an arm with no known reward if there is one, and otherwise an arm $a$
that maximizes $\hat\mu_a(n_a(t)) + c/\sqrt{n_a(t)}$, with ties broken in any way. Let $\mu_a$ be
real numbers, the means of the arms, let $b$ be an arm with $\mu_a \le \mu_b$ for every arm $a$,
and let $\Delta_a = \mu_b - \mu_a$. Let $T$ be a number of rounds, and suppose that the data are
good up to $T$: $|\hat\mu_a(n) - \mu_a| \le c/\sqrt n$ for every arm $a$ and every $n$ with
$1 \le n \le m_a + T$. Then, in the first $T$ rounds:

1. every arm $a$ with $\Delta_a > 0$ is pulled at most $\max(0, 4c^2/\Delta_a^2 - m_a) + 1$ times,
   and never if $m_a > 4c^2/\Delta_a^2$;
2. the regret $\sum_{t < T} \Delta_{A_t}$, where $A_t$ is the arm played at round $t$, is at most
   $\sum_{a : \Delta_a > 0} \Delta_a \bigl(\max(0, 4c^2/\Delta_a^2 - m_a) + 1\bigr)$.

The statement is deterministic, on good data, and needs no condition on $c$ or on the range of the
rewards. Each past observation of a suboptimal arm saves one pull in this bound, until none is
needed; past observations of a best arm do not appear in it.

Source: derived here. Background: P. Shivaswamy and T. Joachims, *Multi-armed Bandit Problems with
History*, AISTATS 2012 (not read; unverified). -/
theorem past_observations_pulls {x : Fin K → ℕ → ℝ} {μ : Fin K → ℝ} {m : Fin K → ℕ} {c : ℝ}
    {T : ℕ} {A : ℕ → Fin K} (hA : IsWarmRun x m c A) {b : Fin K} (hb : ∀ a, μ a ≤ μ b)
    (hgood : GoodData x μ m c T) :
    (∀ a, μ a < μ b →
      (Nat.count (A · = a) T : ℝ) ≤ max 0 (4 * c ^ 2 / (μ b - μ a) ^ 2 - m a) + 1 ∧
      (4 * c ^ 2 / (μ b - μ a) ^ 2 < m a → Nat.count (A · = a) T = 0)) ∧
    ∑ t ∈ range T, (μ b - μ (A t)) ≤
      ∑ a ∈ univ.filter (fun a => μ a < μ b),
        (μ b - μ a) * (max 0 (4 * c ^ 2 / (μ b - μ a) ^ 2 - m a) + 1) := by
  -- the pull bound for one arm
  have hpull : ∀ a, μ a < μ b →
      (Nat.count (A · = a) T : ℝ) ≤ max 0 (4 * c ^ 2 / (μ b - μ a) ^ 2 - m a) + 1 := by
    intro a ha
    set B := max 0 (4 * c ^ 2 / (μ b - μ a) ^ 2 - m a)
    have hB : 0 ≤ B := le_max_left _ _
    -- before every play of `a`, at most `B` pulls of `a`
    have hstep : ∀ t < T, A t = a → (Nat.count (A · = a) t : ℝ) ≤ B := by
      intro t ht hplay
      by_cases h1 : 1 ≤ known m A a t
      · have h := known_le_of_play hA hgood ha ht hplay h1
        have hk : (known m A a t : ℝ) = m a + Nat.count (A · = a) t := by
          rw [known]
          push_cast
          ring
        rw [hk] at h
        exact le_trans (by linarith) (le_max_right _ _)
      · have : Nat.count (A · = a) t = 0 := by rw [known] at h1; omega
        rw [this, Nat.cast_zero]
        exact hB
    have key : ∀ t ≤ T, (Nat.count (A · = a) t : ℝ) ≤ B + 1 := by
      intro t
      induction t with
      | zero => intro _; simp only [Nat.count_zero, Nat.cast_zero]; linarith
      | succ t ih =>
        intro ht
        rw [Nat.count_succ]
        by_cases hp : A t = a
        · rw [ite_eq_left hp]
          push_cast
          linarith [hstep t (by omega) hp]
        · rw [ite_eq_right hp, add_zero]
          exact ih (by omega)
    exact key T le_rfl
  refine ⟨fun a ha => ⟨hpull a ha, fun hlt => ?_⟩, ?_⟩
  · -- never pulled
    have hm : 1 ≤ m a := by
      have : (0 : ℝ) ≤ 4 * c ^ 2 / (μ b - μ a) ^ 2 := by positivity
      have : (0 : ℝ) < m a := lt_of_le_of_lt this hlt
      exact_mod_cast this
    rw [Nat.count_eq_card_filter_range, card_eq_zero, filter_eq_empty_iff]
    intro t ht hplay
    have h1 : 1 ≤ known m A a t := by rw [known]; omega
    have h := known_le_of_play hA hgood ha (mem_range.mp ht) hplay h1
    have hk : (m a : ℝ) ≤ known m A a t := by
      exact_mod_cast (Nat.le_add_right (m a) _ : m a ≤ m a + Nat.count (A · = a) t)
    linarith
  · -- the regret
    have hsplit : ∑ t ∈ range T, (μ b - μ (A t)) =
        ∑ a, (μ b - μ a) * (Nat.count (A · = a) T : ℝ) := by
      rw [← sum_fiberwise (range T) A (fun t => μ b - μ (A t))]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2], sum_const, nsmul_eq_mul,
        Nat.count_eq_card_filter_range, mul_comm]
    rw [hsplit, ← sum_filter_add_sum_filter_not univ (fun a => μ a < μ b)]
    have hzero : ∑ a ∈ univ.filter (fun a => ¬ μ a < μ b),
        (μ b - μ a) * (Nat.count (A · = a) T : ℝ) = 0 := by
      refine sum_eq_zero fun a ha => ?_
      have : μ a = μ b := le_antisymm (hb a) (not_lt.mp (mem_filter.mp ha).2)
      rw [this, sub_self, zero_mul]
    rw [hzero, add_zero]
    exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hpull a (mem_filter.mp ha).2)
      (sub_pos.mpr (mem_filter.mp ha).2).le

/-! ### The probability of good data -/

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Fin K → ℕ → ℝ} {μ : Fin K → ℝ}

-- Hoeffding's inequality for the mean of the first `n ≥ 1` rewards of one arm.
private theorem bad_mean_le (hmeas : ∀ a j, Measurable fun ω => X ω a j)
    (hind : ∀ a, iIndepFun (fun j ω => X ω a j) P)
    (hrange : ∀ a j, ∀ᵐ ω ∂P, X ω a j ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ a j, ∫ ω, X ω a j ∂P = μ a) (a : Fin K) {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc : 0 ≤ c) :
    P.real {ω | c / √n ≤ |stackMean (X ω) a n - μ a|} ≤ 2 * exp (-2 * c ^ 2) := by
  set Z : Fin n → Ω → ℝ := fun i ω => X ω a i
  have hZind : iIndepFun Z P := (hind a).precomp Fin.val_injective
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 ≤ c / √(n : ℝ) := div_nonneg hc (Real.sqrt_nonneg _)
  have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le hZind
    (fun i => (hmeas a i).aemeasurable) (fun i => hrange a i) ht
  have hmeanZ : (1 / n : ℝ) * ∑ i, P[Z i] = μ a := by
    simp only [Z, hmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have havg : ∀ ω, (1 / n : ℝ) * ∑ i, Z i ω = stackMean (X ω) a n := by
    intro ω
    rw [stackMean, Fin.sum_univ_eq_sum_range (fun j => X ω a j) n, one_div_mul_eq_div]
  have hexp : -2 * (n : ℝ) * (c / √(n : ℝ)) ^ 2 / (1 - 0) ^ 2 = -2 * c ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn'.le]
    field_simp
    ring
  simp_rw [hmeanZ, havg, hexp] at h
  exact h

end Probability

/-- **The data fail to be good with probability at most $\delta$ when $c^2 = \log(2N/\delta)/2$,
with $N = KT + \sum_a m_a$.** Let $K$ arms have random stacks of rewards $X_a(0), X_a(1), \dots$
under a measure $P$: each reward $X_a(j)$ is measurable, lies in $[0, 1]$ almost surely and has the
mean $\mu_a$, and, for each arm $a$, the rewards $X_a(0), X_a(1), \dots$ are independent; nothing is
assumed between different arms. Let $m_a \ge 0$ be numbers of past observations, $T$ a number of
rounds, $N = KT + \sum_a m_a$, and $\hat\mu_a(n)$ the mean of the first $n$ rewards of the stack of
$a$. The data are good up to $T$, for a real number $c$, if $|\hat\mu_a(n) - \mu_a| \le c/\sqrt n$
for every arm $a$ and every $n$ with $1 \le n \le m_a + T$. Then:

1. for every $c \ge 0$, the data fail to be good up to $T$ with probability at most $2N e^{-2c^2}$;
2. for every $\delta$ with $0 < \delta \le 1$ and $c = \sqrt{\log(2N/\delta)/2}$, they fail to be
   good up to $T$ with probability at most $\delta$.

Source: derived here. Background: P. Shivaswamy and T. Joachims, *Multi-armed Bandit Problems with
History*, AISTATS 2012 (not read; unverified). -/
theorem past_observations_good_data {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Fin K → ℕ → ℝ} {μ : Fin K → ℝ} (hmeas : ∀ a j, Measurable fun ω => X ω a j)
    (hind : ∀ a, iIndepFun (fun j ω => X ω a j) P)
    (hrange : ∀ a j, ∀ᵐ ω ∂P, X ω a j ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ a j, ∫ ω, X ω a j ∂P = μ a) (m : Fin K → ℕ) (T : ℕ) :
    (∀ c, 0 ≤ c → P.real {ω | ¬ GoodData (X ω) μ m c T} ≤
      2 * ((K : ℝ) * T + ∑ a, (m a : ℝ)) * exp (-2 * c ^ 2)) ∧
    ∀ δ, 0 < δ → δ ≤ 1 →
      P.real {ω | ¬ GoodData (X ω) μ m (√(log (2 * ((K : ℝ) * T + ∑ a, (m a : ℝ)) / δ) / 2)) T}
        ≤ δ := by
  -- the bound for every `c ≥ 0`
  have hbound : ∀ c, 0 ≤ c → P.real {ω | ¬ GoodData (X ω) μ m c T} ≤
      2 * ((K : ℝ) * T + ∑ a, (m a : ℝ)) * exp (-2 * c ^ 2) := by
    intro c hc
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have : {ω | ¬ GoodData (X ω) μ m c T} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        intro a
        exact a.elim0
      rw [this, measureReal_empty]
      simp
    have : IsProbabilityMeasure P := (hind ⟨0, hK⟩).isProbabilityMeasure
    have hsub : {ω | ¬ GoodData (X ω) μ m c T} ⊆
        ⋃ a ∈ (univ : Finset (Fin K)), ⋃ n ∈ Icc 1 (m a + T),
          {ω | c / √n ≤ |stackMean (X ω) a n - μ a|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, GoodData, not_forall, not_le] at hω
      obtain ⟨a, n, h1, h2, h3⟩ := hω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_univ, mem_Icc, exists_prop, true_and]
      exact ⟨a, n, ⟨h1, h2⟩, h3.le⟩
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc ∑ a ∈ (univ : Finset (Fin K)), P.real (⋃ n ∈ Icc 1 (m a + T),
          {ω | c / √n ≤ |stackMean (X ω) a n - μ a|})
        ≤ ∑ a : Fin K, ((m a + T : ℕ) : ℝ) * (2 * exp (-2 * c ^ 2)) := by
          refine sum_le_sum fun a _ => (measureReal_biUnion_finset_le _ _).trans ?_
          calc ∑ n ∈ Icc 1 (m a + T), P.real {ω | c / √n ≤ |stackMean (X ω) a n - μ a|}
              ≤ ∑ _n ∈ Icc 1 (m a + T), 2 * exp (-2 * c ^ 2) :=
                sum_le_sum fun n hn => bad_mean_le hmeas hind hrange hmean a
                  (mem_Icc.mp hn).1 hc
            _ = ((m a + T : ℕ) : ℝ) * (2 * exp (-2 * c ^ 2)) := by
                rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      _ = 2 * ((K : ℝ) * T + ∑ a, (m a : ℝ)) * exp (-2 * c ^ 2) := by
          rw [← sum_mul]
          push_cast
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  refine ⟨hbound, fun δ hδ0 hδ1 => ?_⟩
  set N : ℝ := (K : ℝ) * T + ∑ a, (m a : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  refine (hbound _ (Real.sqrt_nonneg _)).trans ?_
  rcases hN0.lt_or_eq with hpos | hzero
  · -- `N > 0` is a natural number, so `N ≥ 1`
    have hN1 : 1 ≤ N := by
      have : N = ((K * T + ∑ a, m a : ℕ) : ℝ) := by rw [hN]; push_cast; rfl
      rw [this] at hpos ⊢
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hpos.ne')
    have hge : 1 ≤ 2 * N / δ := by
      rw [le_div_iff₀ hδ0]
      linarith
    have hlog : 0 ≤ log (2 * N / δ) / 2 := div_nonneg (Real.log_nonneg hge) (by norm_num)
    rw [Real.sq_sqrt hlog, show -2 * (log (2 * N / δ) / 2) = -log (2 * N / δ) by ring,
      Real.exp_neg, Real.exp_log (by linarith)]
    field_simp
    exact le_refl _
  · rw [← hzero]
    simp only [mul_zero, zero_mul]
    exact hδ0.le

end Cslib.MachineLearning.Bandit.PastObservations
