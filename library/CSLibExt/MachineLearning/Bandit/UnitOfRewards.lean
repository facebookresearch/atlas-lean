/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Nat.Count
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import CSLibExt.MachineLearning.UCB1.Basic

/-!
# The unit of the rewards is an exploration constant

An index rule for a multi-armed bandit plays, after a first play of each arm, an arm with the
largest average reward plus a bonus $\beta\, b(t, s)$, where $s$ is the number of plays of the arm
after $t$ rounds and $\beta$ a constant. Rewards are numbers only once a unit and a zero point are
chosen: euros or cents, a score in $[0, 1]$ or in $[0, 100]$. Does the rule depend on this choice?
Here the answer is yes, and exactly how: the run on the same rewards in another unit, with another
zero point, $c\,x + d$ with $c > 0$, is round by round the run on $x$ with the constant $\beta/c$.
The zero point does not matter. The conditions below relate the unit to the bonus: one keeps the
play counts within one, and another ensures greedy choices after the first play of each arm.
Multiplying the bonus by the range of the rewards seen makes the rule independent of the unit.

The rewards come from reward stacks: the $m$-th play of arm $j$, counted from $0$, gives the reward
$x_{j,m}$. Runs may play the first $K$ arms in any order and break ties in any way; the least-index
run plays the arms in order first and breaks ties toward the least arm.

* `bonusIndex`: the index $\bar x_j + \beta\, b(t, N_j)$ of an arm.
* `rangeSeen`: the largest minus the smallest reward seen.
* `scaledIndex`: the index $\bar x_j + \beta\, \sigma(x, N)\, b(t, N_j)$, with the bonus multiplied
  by a number $\sigma$ of the rewards and the counts.
* `IsIndexRun`: a run of an index rule.
* `indexArm`: the least-index run of an index rule.
* `playRegret`: the regret $\sum_{t < n} (\max_k \mu_k - \mu_{A_t})$ of a sequence of arms against
  numbers $\mu_j$.
* `unit_is_exploration_constant`: with at least one arm and $c > 0$, the rule with constant $\beta$
  on $c\,x + d$ is the rule with constant $\beta/c$ on $x$, for runs with any ties and for the
  least-index run; the greedy rule does not depend on the unit.
* `regret_in_another_unit`: with at least one arm and $c > 0$, the regret against $c\,\mu + d$ of
  the rule with $\beta$ on $c\,x + d$ is $c$ times the regret against $\mu$ of the rule with
  $\beta/c$ on $x$, for every outcome and in integral.
* `small_rewards_equal_plays`: for rewards $x$ in $[0, 1]$ and $c > 0$, when $c$ is below $\beta$
  times every drop $b(t, s) - b(t, s + 1)$ with $K \le t < n$ and $1 \le s < n$, every run on
  $c\,x + d$ has play counts differing by at most one after any $t \le n$ plays, each count being
  $\lfloor t/K \rfloor$ or $\lfloor t/K \rfloor + 1$.
* `large_rewards_greedy`: for whole-number rewards $x$ and $c > 0$, when $0 \le \beta\, b(t, s)$ and
  $\beta\, b(t, s)\, n^2 < c$ for $K \le t < n$ and $1 \le s < n$, every run on $c\,x + d$ plays an
  arm with the largest average in each round $t$ with $K \le t < n$.
* `ucb_bonus_regimes`: for the bonus $\sqrt{2 \log t/s}$ of UCB1, the drops are at least $1/(2\,(s +
  1)^{3/2})$ for $t \ge 2$ and $s \ge 1$. On $c\,x + d$ with $c > 0$, play counts stay within one
  through $n$ plays when $2c\, n^{3/2} < \beta$, for $K \ge 2$ and $x$ in $[0, 1]$. Choices are
  greedy in rounds $K \le t < n$ when $\beta\, n^2 \sqrt{2 \log n} < c$, for whole-number $x$ and
  $\beta \ge 0$.
* `range_rule_unit_free`: with at least one arm and $c > 0$, the range seen is multiplied by $c$,
  and a rule whose bonus is multiplied by a number $\sigma$ with $\sigma(c\,x + d) = c\,\sigma(x)$,
  for instance the range seen, makes the same choices on $c\,x + d$ as on $x$.

**Reading.** UCB1, of P. Auer, N. Cesa-Bianchi and P. Fischer, Machine Learning 47 (2002) (not read;
unverified), for rewards in $[0, 1]$, is the rule with $\beta = 1$ and $b(t, s) = \sqrt{2 \log
t/s}$. On rewards in cents instead of euros it is the rule with $\beta = 1/100$ on the rewards in
euros; on two arms with rewards in $[0, 1/20]$ it gives the arms numbers of plays within one up to
round $4$. Under the first scale condition above for the UCB1 bonus, with at least two arms and
rewards in $[0, 1]$, the counts stay within one through $n$ plays. Under the second, with
whole-number rewards and $\beta \ge 0$, the rule plays an arm with the largest average in rounds $K
\le t < n$. One rule that does not depend on the unit multiplies its bonus by the range of the
rewards seen. When two arms always pay $5$, the range seen is $0$ and the least-index run of this
rule plays the first arm from round $2$ on (see the tests).

## References

* P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time analysis of the multiarmed bandit problem*,
  Machine Learning 47 (2002), 235–256 (not read; unverified).
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020) (not read;
  unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.UnitOfRewards

open Finset MeasureTheory Real
open Cslib.MachineLearning.UCB1 (exists_argmax_finRange)

variable {K : ℕ}

/-- **The index of an arm: the average of its rewards so far plus $\beta$ times a bonus.** Let $K$
be a number of arms and, for each arm $j$, let $x_{j,0}, x_{j,1}, \dots$ be real numbers, the
rewards of its plays in order. Let $b(t, s)$ be a real number for all natural numbers $t$ and $s$,
and $\beta$ a real number. After $t$ rounds in which arm $j$ was played $N_j$ times, the index of
arm $j$ is $\bar x_j + \beta\, b(t, N_j)$, where $\bar x_j = (x_{j,0} + \dots + x_{j,N_j - 1})/N_j$
is the average of its rewards so far; for $N_j = 0$ the average is $0$, by the convention $0/0 = 0$.
For $\beta = 1$ and $b(t, s) = \sqrt{2 \log t/s}$ it is the index of UCB1.

Source: introduced here; for $\beta = 1$ and $b(t, s) = \sqrt{2 \log t / s}$ it is the index of UCB1
of P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time analysis of the multiarmed bandit problem*,
Machine Learning 47 (2002), 235–256 (not read; unverified). -/
noncomputable def bonusIndex (b : ℕ → ℕ → ℝ) (β : ℝ) (x : Fin K → ℕ → ℝ) (t : ℕ)
    (N : Fin K → ℕ) (j : Fin K) : ℝ :=
  (∑ m ∈ range (N j), x j m) / N j + β * b t (N j)

/-- **The range of the rewards seen: the largest minus the smallest of the rewards $x_{j,m}$ with
$m < N_j$.** Let $K$ be a number of arms, $x_{j,0}, x_{j,1}, \dots$ real numbers for each arm $j$,
the rewards of its plays in order, and $N_j$ natural numbers, the numbers of plays. The range is
$\max x_{j,m} - \min x_{j,m}$ over the arms $j$ and the $m < N_j$; it is $0$ when no reward has been
seen and when all the rewards seen are equal.

Source: introduced here. -/
noncomputable def rangeSeen (x : Fin K → ℕ → ℝ) (N : Fin K → ℕ) : ℝ :=
  if h : (univ.sigma fun j => range (N j)).Nonempty then
    (univ.sigma fun j => range (N j)).sup' h (fun p => x p.1 p.2) -
      (univ.sigma fun j => range (N j)).inf' h (fun p => x p.1 p.2)
  else 0

/-- **The index of an arm whose bonus is multiplied by a number $\sigma$ of the rewards and the
counts: $\bar x_j + \beta\, \sigma(x, N)\, b(t, N_j)$.** Let $K$ be a number of arms,
$x_{j,0}, x_{j,1}, \dots$ real numbers for each arm $j$, the rewards of its plays in order,
$b(t, s)$ real numbers for all natural numbers $t$ and $s$, $\beta$ a real number and $\sigma(x, N)$
a real number for all such rewards $x$ and numbers of plays $N$, for instance the range of the
rewards seen. After $t$ rounds in which arm $j$ was played $N_j$ times, the index of arm $j$ is
$\bar x_j + \beta\, \sigma(x, N)\, b(t, N_j)$, with
$\bar x_j = (x_{j,0} + \dots + x_{j,N_j - 1})/N_j$ (and $0$ for $N_j = 0$).

Source: introduced here. -/
noncomputable def scaledIndex (b : ℕ → ℕ → ℝ) (β : ℝ)
    (σ : (Fin K → ℕ → ℝ) → (Fin K → ℕ) → ℝ) (x : Fin K → ℕ → ℝ) (t : ℕ) (N : Fin K → ℕ)
    (j : Fin K) : ℝ :=
  (∑ m ∈ range (N j), x j m) / N j + β * σ x N * b t (N j)

/-- **A run of an index rule.** Let $K$ be a number of arms and, for every round $t$, every choice
of numbers of plays $N = (N_0, \dots, N_{K-1})$ and every arm $j$, let $\iota_t(N, j)$ be a real
number, the index of arm $j$. A sequence of arms $A_0, A_1, \dots$, which plays arm $A_t$ in round
$t$, is a run of the rule when its first $K$ rounds play each arm once, in any order, and for every
$t \ge K$ the arm $A_t$ maximizes $\iota_t(N(t), \cdot)$, where $N_j(t)$ is the number of rounds
$u < t$ with $A_u = j$; ties may be broken in any way.

Source: introduced here. -/
def IsIndexRun (ι : ℕ → (Fin K → ℕ) → Fin K → ℝ) (A : ℕ → Fin K) : Prop :=
  (∀ j, Nat.count (A · = j) K = 1) ∧
    ∀ t, K ≤ t → ∀ j, ι t (fun k ↦ Nat.count (A · = k) t) j ≤
      ι t (fun k ↦ Nat.count (A · = k) t) (A t)

/-- **The least-index run of an index rule.** Let $K \ge 1$ be a number of arms, numbered
$0, \dots, K - 1$, and $\iota_t(N, j)$ an index as for a run of an index rule. The run plays arm $t$
in round $t < K$, and in round $t \ge K$ the least arm maximizing $\iota_t(N(t), \cdot)$, where
$N_j(t)$ is the number of earlier rounds that played arm $j$.

Source: introduced here. -/
noncomputable def indexArm [NeZero K] (ι : ℕ → (Fin K → ℕ) → Fin K → ℝ) (t : ℕ) : Fin K :=
  if h : t < K then ⟨t, h⟩ else
    ((List.finRange K).argmax
      (ι t fun j ↦ ((range t).attach.filter fun u ↦ indexArm ι u.1 = j).card)).getD 0
termination_by t
decreasing_by all_goals exact mem_range.mp ‹↥(range t)›.2

/-- **The regret of a sequence of arms against numbers $\mu_j$:
$\sum_{t < n} (\max_k \mu_k - \mu_{A_t})$.** Let $K \ge 1$ be a number of arms, $\mu_j$ a real
number for each arm $j$, $A_0, A_1, \dots$ a sequence of arms and $n$ a natural number. The regret
of the first $n$ rounds is $\sum_{t < n} (\max_k \mu_k - \mu_{A_t})$. When the $\mu_j$ are the means
of the laws of the rewards of the arms, it is $n$ times the largest mean minus the sum of the means
of the arms played.

Source: introduced here. -/
noncomputable def playRegret [NeZero K] (μ : Fin K → ℝ) (A : ℕ → Fin K) (n : ℕ) : ℝ :=
  ∑ t ∈ range n, (univ.sup' univ_nonempty μ - μ (A t))

/-- **The arm of the least-index run, written with the counts.** Let $K \ge 1$ arms be numbered $0,
\dots, K - 1$, and let $\iota_t(N, j)$ be a real number, the index of arm $j$, for every round $t$,
every choice of numbers of plays $N$ and every arm $j$. The least-index run plays arm $t$ in round
$t < K$, and in round $t \ge K$ the least arm maximizing $\iota_t(N(t), \cdot)$, where $N_j(t)$ is
the number of rounds $u < t$ in which it played arm $j$. Then the arm of round $t$ is $t$ if $t <
K$, and otherwise the first arm, in the order $0, \dots, K - 1$, at which $j \mapsto \iota_t(N(t),
j)$ is largest.

Source: derived here. -/
theorem indexArm_eq_argmax [NeZero K] (ι : ℕ → (Fin K → ℕ) → Fin K → ℝ) (t : ℕ) :
    indexArm ι t = if h : t < K then ⟨t, h⟩ else
      ((List.finRange K).argmax (ι t fun j ↦ Nat.count (indexArm ι · = j) t)).getD 0 := by
  have hc : (fun j ↦ ((range t).attach.filter fun u ↦ indexArm ι u.1 = j).card) =
      fun j ↦ Nat.count (indexArm ι · = j) t := by
    funext j
    rw [Nat.count_eq_card_filter_range, filter_attach (fun u ↦ indexArm ι u = j), card_map,
      card_attach]
  rw [indexArm, hc]

-- The argmax over all arms is unchanged by an increasing affine map.
private theorem argmax_affine [NeZero K] (f : Fin K → ℝ) {a : ℝ} (ha : 0 < a) (e : ℝ) :
    (List.finRange K).argmax (fun j ↦ a * f j + e) = (List.finRange K).argmax f := by
  obtain ⟨m, hm⟩ := exists_argmax_finRange f
  rw [hm, List.argmax_eq_some_iff]
  obtain ⟨h0, h1, h2⟩ := List.argmax_eq_some_iff.mp hm
  refine ⟨h0, fun j hj => ?_, fun j hj hle => h2 j hj ?_⟩
  · have := h1 j hj
    nlinarith
  · by_contra hlt
    push Not at hlt
    nlinarith

-- In a run, after the first `K` rounds every arm has been played.
private theorem count_pos_of_run {ι : ℕ → (Fin K → ℕ) → Fin K → ℝ} {A : ℕ → Fin K}
    (hA : IsIndexRun ι A) {t : ℕ} (ht : K ≤ t) (j : Fin K) : Nat.count (A · = j) t ≠ 0 := by
  have h1 := hA.1 j
  have := Nat.count_monotone (A · = j) ht
  omega

-- If an index is an increasing affine map of another after the first `K` rounds, when every arm
-- has been played, the two rules have the same runs.
private theorem isIndexRun_iff_of_affine {ι ι' : ℕ → (Fin K → ℕ) → Fin K → ℝ}
    (h : ∀ t N, K ≤ t → (∀ j, N j ≠ 0) → ∃ a e, 0 < a ∧ ∀ j, ι' t N j = a * ι t N j + e)
    (A : ℕ → Fin K) : IsIndexRun ι' A ↔ IsIndexRun ι A := by
  have key : ∀ t, K ≤ t → (∀ j, Nat.count (A · = j) t ≠ 0) → ∀ j,
      (ι' t (fun k ↦ Nat.count (A · = k) t) j ≤ ι' t (fun k ↦ Nat.count (A · = k) t) (A t) ↔
        ι t (fun k ↦ Nat.count (A · = k) t) j ≤ ι t (fun k ↦ Nat.count (A · = k) t) (A t)) := by
    intro t ht hN j
    obtain ⟨a, e, ha, he⟩ := h t _ ht hN
    rw [he, he]
    constructor <;> intro hle <;> nlinarith
  constructor
  · intro hA
    exact ⟨hA.1, fun t ht j => (key t ht (count_pos_of_run hA ht) j).1 (hA.2 t ht j)⟩
  · intro hA
    exact ⟨hA.1, fun t ht j => (key t ht (count_pos_of_run hA ht) j).2 (hA.2 t ht j)⟩

/-- **The first $K$ rounds of the least-index run play the arms in order.** Let $K \ge 1$ arms be
numbered $0, \dots, K - 1$, and let $\iota_t(N, j)$ be a real number, the index of arm $j$, for
every round $t$, every choice of numbers of plays $N$ and every arm $j$. The least-index run plays
arm $t$ in round $t < K$, and in round $t \ge K$ the least arm maximizing $\iota_t(N(t), \cdot)$,
where $N_j(t)$ is the number of rounds $u < t$ in which it played arm $j$. Then for every round $t <
K$ the run plays arm $t$.

Source: derived here. -/
theorem indexArm_of_lt [NeZero K] (ι : ℕ → (Fin K → ℕ) → Fin K → ℝ) {t : ℕ}
    (ht : t < K) : indexArm ι t = ⟨t, ht⟩ := by
  rw [indexArm_eq_argmax, dite_eq_left ht]

-- After the first `K` rounds of the least-index run, every arm has been played.
private theorem count_indexArm_pos [NeZero K] (ι : ℕ → (Fin K → ℕ) → Fin K → ℝ) {t : ℕ}
    (ht : K ≤ t) (j : Fin K) : Nat.count (indexArm ι · = j) t ≠ 0 := by
  have h := Nat.count_strict_mono (p := (indexArm ι · = j)) (indexArm_of_lt ι j.2)
    (show j.1 < t by omega)
  omega

-- If an index is an increasing affine map of another after the first `K` rounds, when every arm
-- has been played, the two least-index runs are equal.
private theorem indexArm_eq_of_affine [NeZero K] {ι ι' : ℕ → (Fin K → ℕ) → Fin K → ℝ}
    (h : ∀ t N, K ≤ t → (∀ j, N j ≠ 0) → ∃ a e, 0 < a ∧ ∀ j, ι' t N j = a * ι t N j + e) :
    indexArm ι' = indexArm ι := by
  funext t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  by_cases ht : t < K
  · rw [indexArm_of_lt ι' ht, indexArm_of_lt ι ht]
  · rw [indexArm_eq_argmax, indexArm_eq_argmax, dite_eq_right ht, dite_eq_right ht]
    have hc : (fun j ↦ Nat.count (indexArm ι' · = j) t) =
        fun j ↦ Nat.count (indexArm ι · = j) t := by
      funext j
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      congr 1
      exact filter_congr fun u hu => by rw [ih u (mem_range.mp hu)]
    rw [hc]
    obtain ⟨a, e, ha, he⟩ := h t _ (not_lt.mp ht) (count_indexArm_pos ι (not_lt.mp ht))
    have hfun : ι' t (fun j ↦ Nat.count (indexArm ι · = j) t) =
        fun j ↦ a * ι t (fun j ↦ Nat.count (indexArm ι · = j) t) j + e := funext he
    rw [hfun, argmax_affine _ ha]

/-- **The least-index run is a run of the index rule.** Let $K \ge 1$ arms be numbered $0, \dots,
K - 1$, and let $\iota_t(N, j)$ be a real number, the index of arm $j$, for every round $t$, every
choice of numbers of plays $N$ and every arm $j$. The least-index run plays arm $t$ in round $t <
K$, and in round $t \ge K$ the least arm maximizing $\iota_t(N(t), \cdot)$, where $N_j(t)$ is the
number of rounds $u < t$ in which it played arm $j$. Then it plays each arm once in its first $K$
rounds and, in every later round, an arm that maximizes the index: it is a run of the index rule.

Source: derived here. -/
theorem isIndexRun_indexArm [NeZero K] (ι : ℕ → (Fin K → ℕ) → Fin K → ℝ) :
    IsIndexRun ι (indexArm ι) := by
  refine ⟨fun j ↦ ?_, fun t ht j ↦ ?_⟩
  · rw [Nat.count_eq_card_filter_range, card_eq_one]
    refine ⟨j, Finset.ext fun u ↦ ?_⟩
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hu, h⟩
      rw [indexArm_of_lt ι hu] at h
      exact congrArg Fin.val h
    · rintro rfl
      exact ⟨j.2, indexArm_of_lt ι j.2⟩
  · set f := ι t fun k ↦ Nat.count (indexArm ι · = k) t
    obtain ⟨m, hm⟩ := exists_argmax_finRange f
    have hA : indexArm ι t = m := by
      rw [indexArm_eq_argmax, dite_eq_right (not_lt.mpr ht), hm, Option.getD_some]
    rw [hA]
    exact List.le_of_mem_argmax (List.mem_finRange j) hm

-- Mean of the rewards in another unit.
private theorem mean_affine (x : Fin K → ℕ → ℝ) (c d : ℝ) (N : Fin K → ℕ) (j : Fin K)
    (hN : N j ≠ 0) :
    (∑ m ∈ range (N j), (c * x j m + d)) / N j = c * ((∑ m ∈ range (N j), x j m) / N j) + d := by
  have hN' : (N j : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  field_simp

-- An increasing affine map commutes with the largest value over a nonempty finite set.
private theorem sup'_affine {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) {c : ℝ}
    (hc : 0 < c) (d : ℝ) : s.sup' hs (fun i ↦ c * f i + d) = c * s.sup' hs f + d := by
  have hm : Monotone fun y : ℝ ↦ c * y + d := fun a b hab => by nlinarith
  exact (apply_sup'_eq_sup'_comp hs (fun y : ℝ ↦ c * y + d) fun a b => hm.map_max).symm

-- An increasing affine map commutes with the smallest value over a nonempty finite set.
private theorem inf'_affine {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) {c : ℝ}
    (hc : 0 < c) (d : ℝ) : s.inf' hs (fun i ↦ c * f i + d) = c * s.inf' hs f + d := by
  have hm : Monotone fun y : ℝ ↦ c * y + d := fun a b hab => by nlinarith
  exact (apply_inf'_eq_inf'_comp hs (fun y : ℝ ↦ c * y + d) fun a b => hm.map_min).symm

-- The numbers of plays of the arms add up to the number of rounds.
private theorem sum_count (A : ℕ → Fin K) (t : ℕ) : ∑ i, Nat.count (A · = i) t = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [Nat.count_succ, sum_add_distrib, ih]
    simp

-- Up to the end of the first `K` rounds every arm has been played at most once.
private theorem count_le_one_of_run {ι : ℕ → (Fin K → ℕ) → Fin K → ℝ} {A : ℕ → Fin K}
    (hA : IsIndexRun ι A) {t : ℕ} (ht : t ≤ K) (j : Fin K) : Nat.count (A · = j) t ≤ 1 := by
  have := Nat.count_monotone (A · = j) ht
  have h1 := hA.1 j
  omega

-- Counts that differ by at most one and add up to `t` are `⌊t/K⌋` or `⌊t/K⌋ + 1`.
private theorem floor_bounds {N : Fin K → ℕ} {t : ℕ} (hsum : ∑ i, N i = t)
    (hbal : ∀ i j, N i ≤ N j + 1) (i : Fin K) : t / K ≤ N i ∧ N i ≤ t / K + 1 := by
  obtain ⟨i0, -, hi0⟩ := exists_min_image univ N ⟨i, mem_univ _⟩
  have hlow : N i0 * K ≤ t := by
    rw [← hsum]
    calc N i0 * K = ∑ _j : Fin K, N i0 := by simp [mul_comm]
      _ ≤ ∑ j, N j := sum_le_sum fun j _ => hi0 j (mem_univ _)
  have hup : t < (N i0 + 1) * K := by
    rw [← hsum]
    calc ∑ j, N j < ∑ _j : Fin K, (N i0 + 1) :=
          sum_lt_sum (fun j _ => hbal j i0) ⟨i0, mem_univ _, by omega⟩
      _ = (N i0 + 1) * K := by simp [mul_comm]
  have hdiv : t / K = N i0 := Nat.div_eq_of_lt_le hlow hup
  rw [hdiv]
  exact ⟨hi0 i (mem_univ _), hbal i i0⟩

-- The mean of rewards in `[0, 1]` over `N ≥ 1` plays lies in `[0, 1]`.
private theorem mean_mem_unit (x : Fin K → ℕ → ℝ) (hx : ∀ j m, 0 ≤ x j m ∧ x j m ≤ 1)
    (N : Fin K → ℕ) (j : Fin K) (hN : N j ≠ 0) :
    0 ≤ (∑ m ∈ range (N j), x j m) / N j ∧ (∑ m ∈ range (N j), x j m) / N j ≤ 1 := by
  have hN' : (0 : ℝ) < N j := by exact_mod_cast Nat.pos_of_ne_zero hN
  refine ⟨div_nonneg (sum_nonneg fun m _ => (hx j m).1) hN'.le, ?_⟩
  rw [div_le_one hN']
  calc ∑ m ∈ range (N j), x j m ≤ ∑ _m ∈ range (N j), (1 : ℝ) :=
        sum_le_sum fun m _ => (hx j m).2
    _ = N j := by simp

/-- **With at least one arm, for $c > 0$ and real $d$, the index rule with constant $\beta$ on the
rewards $c\,x + d$ makes, round by round, the same choices as the rule with constant $\beta/c$ on
the rewards $x$; in particular the greedy rule, with $\beta = 0$, makes the same choices in every
unit and from every zero point.** Let $K \ge 1$ be a number of arms and, for each arm $j$, let
$x_{j,0}, x_{j,1}, \dots$ be real numbers: the $m$-th play of arm $j$, counted from $0$, gives the
reward $x_{j,m}$. Let $b(t, s)$ be a real number for all natural numbers $t$ and $s$, the bonus, and
$\beta$ a real number. A run of the index rule with constant $\beta$ on these rewards plays each arm
once in its first $K$ rounds, in any order, and after $t \ge K$ rounds an arm $j$ maximizing
$\bar x_j + \beta\, b(t, N_j)$, where $N_j$ is the number of rounds $u < t$ that played arm $j$ and
$\bar x_j = (x_{j,0} + \dots + x_{j,N_j - 1})/N_j$; ties may be broken in any way. The least-index
run plays arm $t$ in round $t < K$, the arms being numbered $0, \dots, K - 1$, and later the least
maximizing arm. Let $c > 0$ and $d$ be real numbers: the rewards $c\,x_{j,m} + d$ are the same
rewards in another unit, with another zero point; $c = 100$ and $d = 0$ give cents instead of euros.

1. After every round $t$, for all numbers of plays $N$ and every arm $j$ with $N_j \ne 0$, the index
   of arm $j$ with constant $\beta$ on the rewards $c\,x + d$ is $c$ times its index with constant
   $\beta/c$ on the rewards $x$, plus $d$.
2. A sequence of arms is a run of the rule with constant $\beta$ on $c\,x + d$ exactly when it is a
   run of the rule with constant $\beta/c$ on $x$.
3. The least-index runs of these two rules are equal.
4. For $\beta = 0$ the least-index runs on $c\,x + d$ and on $x$ are equal.

With $c = 100$ and $d = 0$, item 2 says that a rule with the constant $\beta$ on rewards in cents is
the rule with the constant $\beta/100$ on the same rewards in euros. For $\beta = 1$ and $b(t, s) =
\sqrt{2 \log t/s}$ the rule is UCB1 of P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time
analysis of the multiarmed bandit problem*, Machine Learning 47 (2002), 235–256 (not read;
unverified).

Source: derived here. -/
theorem unit_is_exploration_constant [NeZero K] (b : ℕ → ℕ → ℝ) (β : ℝ) (x : Fin K → ℕ → ℝ)
    {c : ℝ} (hc : 0 < c) (d : ℝ) :
    (∀ t (N : Fin K → ℕ) j, N j ≠ 0 →
      bonusIndex b β (fun j m ↦ c * x j m + d) t N j = c * bonusIndex b (β / c) x t N j + d) ∧
    (∀ A, IsIndexRun (bonusIndex b β (fun j m ↦ c * x j m + d)) A ↔
      IsIndexRun (bonusIndex b (β / c) x) A) ∧
    indexArm (bonusIndex b β (fun j m ↦ c * x j m + d)) = indexArm (bonusIndex b (β / c) x) ∧
    indexArm (bonusIndex b 0 (fun j m ↦ c * x j m + d)) = indexArm (bonusIndex b 0 x) := by
  have hid : ∀ t (N : Fin K → ℕ) j, N j ≠ 0 →
      bonusIndex b β (fun j m ↦ c * x j m + d) t N j = c * bonusIndex b (β / c) x t N j + d := by
    intro t N j hN
    rw [bonusIndex, bonusIndex, mean_affine x c d N j hN]
    field_simp
    ring
  have haff : ∀ t N, K ≤ t → (∀ j, N j ≠ 0) → ∃ a e, 0 < a ∧ ∀ j,
      bonusIndex b β (fun j m ↦ c * x j m + d) t N j = a * bonusIndex b (β / c) x t N j + e :=
    fun t N _ hN => ⟨c, d, hc, fun j => hid t N j (hN j)⟩
  have h3 := indexArm_eq_of_affine haff
  refine ⟨hid, isIndexRun_iff_of_affine haff, h3, ?_⟩
  have h0 : indexArm (bonusIndex b 0 (fun j m ↦ c * x j m + d)) =
      indexArm (bonusIndex b (0 / c) x) :=
    indexArm_eq_of_affine fun t N _ hN => ⟨c, d, hc, fun j => by
      rw [bonusIndex, bonusIndex, mean_affine x c d N j (hN j)]; simp⟩
  rw [h0, zero_div]

/-- **With at least one arm, for $c > 0$, real $d$ and numbers $\mu_j$, the regret
$\sum_{t < n} (\max_k \mu_k - \mu_{A_t})$ of a sequence of arms measured with $c\,\mu + d$ is $c$
times its regret measured with $\mu$; so the regret of the least-index rule with constant $\beta$ on
the rewards $c\,x + d$ is $c$ times the regret of the rule with constant $\beta/c$ on $x$, for every
outcome of random rewards and in integral.** Let $K \ge 1$ be a number of arms, $b(t, s)$ real
numbers for all natural numbers $t$ and $s$, $\beta$ a real number, $\mu_j$ a real number for each
arm $j$ and $n$ a natural number. Let $(\Omega, P)$ be a measure space and, for each outcome
$\omega$, let $X_{j,m}(\omega)$ be real numbers, the reward of the $m$-th play of arm $j$, counted
from $0$; no measurability is assumed. The least-index run of the index rule with constant $\beta$
on rewards $x$ plays arm $t$ in round $t < K$ and in round $t \ge K$ the least arm maximizing
$\bar x_j + \beta\, b(t, N_j)$, where $N_j$ is the number of earlier plays of arm $j$ and $\bar x_j$
the average of their rewards. Let $c > 0$ and $d$ be real numbers: the rewards $c\,x_{j,m} + d$ are
the same rewards in another unit, with another zero point; $c = 100$ and $d = 0$ give cents instead
of euros.

1. For every sequence of arms $A$, the regret of the first $n$ rounds against the numbers
   $c\,\mu_j + d$ is $c$ times the regret against the $\mu_j$.
2. For every outcome $\omega$, the regret against $c\,\mu + d$ of the least-index run with constant
   $\beta$ on the rewards $c\,X(\omega) + d$ is $c$ times the regret against $\mu$ of the
   least-index run with constant $\beta/c$ on $X(\omega)$.
3. The same holds for the integrals of these two regrets over $P$.

The numbers $\mu_j$ are arbitrary. If $P$ is a probability measure and the regrets are integrable,
item 3 compares their expectations. When the regret is not integrable, both integrals are $0$, by
the convention for integrals that do not exist.

Source: derived here. -/
theorem regret_in_another_unit [NeZero K] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (b : ℕ → ℕ → ℝ) (β : ℝ) (X : Ω → Fin K → ℕ → ℝ) {c : ℝ} (hc : 0 < c) (d : ℝ)
    (μ : Fin K → ℝ) (n : ℕ) :
    (∀ A : ℕ → Fin K, playRegret (fun j ↦ c * μ j + d) A n = c * playRegret μ A n) ∧
    (∀ ω, playRegret (fun j ↦ c * μ j + d)
        (indexArm (bonusIndex b β (fun j m ↦ c * X ω j m + d))) n =
      c * playRegret μ (indexArm (bonusIndex b (β / c) (X ω))) n) ∧
    ∫ ω, playRegret (fun j ↦ c * μ j + d)
        (indexArm (bonusIndex b β (fun j m ↦ c * X ω j m + d))) n ∂P =
      c * ∫ ω, playRegret μ (indexArm (bonusIndex b (β / c) (X ω))) n ∂P := by
  have h1 : ∀ A : ℕ → Fin K, playRegret (fun j ↦ c * μ j + d) A n = c * playRegret μ A n := by
    intro A
    simp only [playRegret, sup'_affine univ_nonempty μ hc d, mul_sum]
    exact sum_congr rfl fun t _ => by ring
  have h2 : ∀ ω, playRegret (fun j ↦ c * μ j + d)
      (indexArm (bonusIndex b β (fun j m ↦ c * X ω j m + d))) n =
      c * playRegret μ (indexArm (bonusIndex b (β / c) (X ω))) n := fun ω => by
    rw [(unit_is_exploration_constant b β (X ω) hc d).2.2.1, h1]
  refine ⟨h1, h2, ?_⟩
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ h2)

/-- **Let the rewards $x$ lie in $[0, 1]$, let $c > 0$ and $d$ be real numbers and $n$ a natural
number. If $c$ is smaller than $\beta$ times every drop $b(t, s) - b(t, s + 1)$ with $K \le t < n$
and $1 \le s < n$, then in every run of the index rule with constant $\beta$ on the rewards $c\,x +
d$, after any $t \le n$ plays the numbers of plays of any two arms differ by at most one, and each
is $\lfloor t/K \rfloor$ or $\lfloor t/K \rfloor + 1$.** Let $K$ be a number of arms and, for each
arm $j$, let $x_{j,0}, x_{j,1}, \dots$ be real numbers: the $m$-th play of arm $j$, counted from
$0$, gives the reward $x_{j,m}$. Let $b(t, s)$ be a real number for all natural numbers $t$ and $s$,
the bonus, and $\beta$ a real number. A run of the index rule with constant $\beta$ on these rewards
plays each arm once in its first $K$ rounds, in any order, and after $t \ge K$ rounds an arm $j$
maximizing $\bar x_j + \beta\, b(t, N_j)$, where $N_j$ is the number of rounds $u < t$ that played
arm $j$ and $\bar x_j = (x_{j,0} + \dots + x_{j,N_j - 1})/N_j$; ties may be broken in any way. Let
$c > 0$ and $d$ be real numbers: the rewards $c\,x_{j,m} + d$ are the same rewards in another unit,
with another zero point; $c = 100$ and $d = 0$ give cents instead of euros. Let $N_j(t)$ be the
number of rounds $u < t$ that played arm $j$. Assume $0 \le x_{j,m} \le 1$ for all $j$ and $m$, and
$c < \beta\,(b(t, s) - b(t, s + 1))$ whenever $K \le t < n$ and $1 \le s < n$. For every run $A$ of
the rule with constant $\beta$ on the rewards $c\,x + d$ and every $t \le n$:

1. $N_j(t) \le N_k(t) + 1$ for all arms $j$ and $k$;
2. $\lfloor t/K \rfloor \le N_j(t) \le \lfloor t/K \rfloor + 1$ for every arm $j$.

When $n \le K$ the condition on the drops is empty.

Source: derived here. -/
theorem small_rewards_equal_plays (b : ℕ → ℕ → ℝ) (β : ℝ) {x : Fin K → ℕ → ℝ}
    (hx : ∀ j m, 0 ≤ x j m ∧ x j m ≤ 1) {c : ℝ} (hc : 0 < c) (d : ℝ) {n : ℕ}
    (hb : ∀ t N, K ≤ t → t < n → 1 ≤ N → N < n → c < β * (b t N - b t (N + 1)))
    {A : ℕ → Fin K} (hA : IsIndexRun (bonusIndex b β (fun j m ↦ c * x j m + d)) A) :
    ∀ t ≤ n, (∀ i j, Nat.count (A · = i) t ≤ Nat.count (A · = j) t + 1) ∧
      ∀ i, t / K ≤ Nat.count (A · = i) t ∧ Nat.count (A · = i) t ≤ t / K + 1 := by
  have hbal : ∀ t ≤ n, ∀ i j, Nat.count (A · = i) t ≤ Nat.count (A · = j) t + 1 := by
    intro t
    induction t with
    | zero => intro _ i j; simp
    | succ t ih =>
      intro htn i j
      by_cases htK : t + 1 ≤ K
      · have := count_le_one_of_run hA htK i
        omega
      · have hKt : K ≤ t := by omega
        have ih' := ih (by omega)
        -- the arm played after `t` rounds has the least number of plays
        have hmin : ∀ k, Nat.count (A · = A t) t ≤ Nat.count (A · = k) t := by
          intro k
          by_contra hlt
          push Not at hlt
          have heq : Nat.count (A · = A t) t = Nat.count (A · = k) t + 1 := by
            have := ih' (A t) k
            omega
          have hN1 : 1 ≤ Nat.count (A · = k) t :=
            Nat.pos_of_ne_zero (count_pos_of_run hA hKt k)
          have hNn : Nat.count (A · = k) t < n := by
            have := Nat.count_le (p := (A · = k)) (n := t)
            omega
          have hle := hA.2 t hKt k
          simp only [bonusIndex] at hle
          have hNa := count_pos_of_run hA hKt (A t)
          have hNk := count_pos_of_run hA hKt k
          have e1 := mean_affine x c d (fun k ↦ Nat.count (A · = k) t) (A t) hNa
          have e2 := mean_affine x c d (fun k ↦ Nat.count (A · = k) t) k hNk
          rw [e1, e2] at hle
          have ha := mean_mem_unit x hx (fun k ↦ Nat.count (A · = k) t) (A t) hNa
          have hk := mean_mem_unit x hx (fun k ↦ Nat.count (A · = k) t) k hNk
          have hgap := hb t (Nat.count (A · = k) t) hKt (by omega) hN1 hNn
          have hbb : β * b t (Nat.count (A · = A t) t) =
              β * b t (Nat.count (A · = k) t + 1) := by rw [heq]
          nlinarith
        rw [Nat.count_succ, Nat.count_succ]
        have h1 := hmin j
        have h2 := ih' i j
        split_ifs with hi hj hj
        · omega
        · subst hi
          omega
        · omega
        · omega
  intro t htn
  exact ⟨hbal t htn, floor_bounds (sum_count A t) (hbal t htn)⟩

-- Two different means of integers over `N` and `N'` plays differ by at least `1/(N N')`.
private theorem mean_gap (x y : ℕ → ℤ) {N N' : ℕ} (hN : N ≠ 0) (hN' : N' ≠ 0)
    (hlt : (∑ m ∈ range N', (y m : ℝ)) / N' < (∑ m ∈ range N, (x m : ℝ)) / N) :
    1 / (N * N' : ℝ) ≤ (∑ m ∈ range N, (x m : ℝ)) / N - (∑ m ∈ range N', (y m : ℝ)) / N' := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hN0' : (0 : ℝ) < N' := by exact_mod_cast Nat.pos_of_ne_zero hN'
  set S := ∑ m ∈ range N, x m
  set S' := ∑ m ∈ range N', y m
  have hS : (∑ m ∈ range N, (x m : ℝ)) = S := by push_cast [S]; rfl
  have hS' : (∑ m ∈ range N', (y m : ℝ)) = S' := by push_cast [S']; rfl
  rw [hS, hS'] at hlt ⊢
  have hz : (0 : ℤ) < S * N' - S' * N := by
    have h1 : (S' : ℝ) * N < S * N' := by
      rw [div_lt_div_iff₀ hN0' hN0] at hlt
      linarith
    have h2 : ((S' * N : ℤ) : ℝ) < ((S * N' : ℤ) : ℝ) := by push_cast; exact h1
    have := Int.cast_lt.mp h2
    omega
  have hz1 : (1 : ℝ) ≤ ((S * N' - S' * N : ℤ) : ℝ) := by exact_mod_cast hz
  push_cast at hz1
  rw [div_sub_div _ _ hN0.ne' hN0'.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : (0 : ℝ) < N * N' := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hz1 hp.le]

/-- **Let the rewards $x$ be whole numbers, let $c > 0$ and $d$ be real numbers and $n$ a natural
number. If $0 \le \beta\, b(t, s)$ and $\beta\, b(t, s)\, n^2 < c$ for $K \le t < n$ and $1 \le s <
n$, then every run of the index rule with constant $\beta$ on the rewards $c\,x + d$ plays, in each
round $t$ with $K \le t < n$, an arm with the largest average reward.** Let $K$ be a number of arms
and, for each arm $j$, let $x_{j,0}, x_{j,1}, \dots$ be real numbers: the $m$-th play of arm $j$,
counted from $0$, gives the reward $x_{j,m}$. Let $b(t, s)$ be a real number for all natural numbers
$t$ and $s$, the bonus, and $\beta$ a real number. A run of the index rule with constant $\beta$ on
these rewards plays each arm once in its first $K$ rounds, in any order, and after $t \ge K$ rounds
an arm $j$ maximizing $\bar x_j + \beta\, b(t, N_j)$, where $N_j$ is the number of rounds $u < t$
that played arm $j$ and $\bar x_j = (x_{j,0} + \dots + x_{j,N_j - 1})/N_j$; ties may be broken in
any way. Let $c > 0$ and $d$ be real numbers: the rewards $c\,x_{j,m} + d$ are the same rewards in
another unit, with another zero point; $c = 100$ and $d = 0$ give cents instead of euros. Assume
that every $x_{j,m}$ is a whole number, and that $0 \le \beta\, b(t, s)$ and $\beta\, b(t, s)\, n^2
< c$ whenever $K \le t < n$ and $1 \le s < n$. Let $A$ be a run of the rule with constant $\beta$ on
the rewards $c\,x + d$. Then for every round $t$ with $K \le t < n$ and every arm $j$, the average
of the rewards $x$ of arm $j$ in the rounds before $t$ is at most the average of the rewards $x$ of
the arm $A_t$; the same holds for the rewards $c\,x + d$. Rewards $0$ and $1$, for a failure and a
success, are whole numbers.

Source: derived here. -/
theorem large_rewards_greedy (b : ℕ → ℕ → ℝ) (β : ℝ) (x : Fin K → ℕ → ℤ) {c : ℝ}
    (hc : 0 < c) (d : ℝ) {n : ℕ}
    (hb : ∀ t N, K ≤ t → t < n → 1 ≤ N → N < n → 0 ≤ β * b t N ∧ β * b t N * n ^ 2 < c)
    {A : ℕ → Fin K} (hA : IsIndexRun (bonusIndex b β (fun j m ↦ c * x j m + d)) A) :
    ∀ t, K ≤ t → t < n → ∀ j,
      (∑ m ∈ range (Nat.count (A · = j) t), (x j m : ℝ)) / Nat.count (A · = j) t ≤
        (∑ m ∈ range (Nat.count (A · = A t) t), (x (A t) m : ℝ)) / Nat.count (A · = A t) t := by
  intro t hKt htn j
  by_contra hlt
  push Not at hlt
  have hNa := count_pos_of_run hA hKt (A t)
  have hNj := count_pos_of_run hA hKt j
  have hgap := mean_gap (x j) (x (A t)) hNj hNa hlt
  have hle := hA.2 t hKt j
  simp only [bonusIndex] at hle
  have e1 := mean_affine (fun j m ↦ (x j m : ℝ)) c d (fun k ↦ Nat.count (A · = k) t) (A t) hNa
  have e2 := mean_affine (fun j m ↦ (x j m : ℝ)) c d (fun k ↦ Nat.count (A · = k) t) j hNj
  rw [e1, e2] at hle
  have hjn : Nat.count (A · = j) t < n := lt_of_le_of_lt (Nat.count_le _) htn
  have han : Nat.count (A · = A t) t < n := lt_of_le_of_lt (Nat.count_le _) htn
  have hbj := (hb t _ hKt htn (Nat.pos_of_ne_zero hNj) hjn).1
  have hba := (hb t _ hKt htn (Nat.pos_of_ne_zero hNa) han).2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hprod : (Nat.count (A · = j) t : ℝ) * Nat.count (A · = A t) t ≤ (n : ℝ) ^ 2 := by
    have h1 : (Nat.count (A · = j) t : ℝ) ≤ n := by exact_mod_cast hjn.le
    have h2 : (Nat.count (A · = A t) t : ℝ) ≤ n := by exact_mod_cast han.le
    have h0 : (0 : ℝ) ≤ Nat.count (A · = A t) t := Nat.cast_nonneg _
    nlinarith
  have hpos : (0 : ℝ) < (Nat.count (A · = j) t : ℝ) * Nat.count (A · = A t) t := by
    have h1 : (0 : ℝ) < Nat.count (A · = j) t := by exact_mod_cast Nat.pos_of_ne_zero hNj
    have h2 : (0 : ℝ) < Nat.count (A · = A t) t := by exact_mod_cast Nat.pos_of_ne_zero hNa
    positivity
  have hinv : 1 / (n : ℝ) ^ 2 ≤
      1 / ((Nat.count (A · = j) t : ℝ) * Nat.count (A · = A t) t) :=
    one_div_le_one_div_of_le hpos hprod
  have hcn : c / (n : ℝ) ^ 2 ≤ c * ((∑ m ∈ range (Nat.count (A · = j) t), (x j m : ℝ)) /
      Nat.count (A · = j) t - (∑ m ∈ range (Nat.count (A · = A t) t), (x (A t) m : ℝ)) /
      Nat.count (A · = A t) t) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (hinv.trans hgap) hc.le
  have hba' : β * b t (Nat.count (A · = A t) t) < c / (n : ℝ) ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    exact hba
  nlinarith

/-- **For the bonus $b(t, s) = \sqrt{2 \log t/s}$ of UCB1, every drop $b(t, s) - b(t, s + 1)$ with
$t \ge 2$ and $s \ge 1$ is at least $1/(2\,(s + 1)^{3/2})$; with $K \ge 2$ arms, rewards in $[0, 1]$
and $c > 0$, if $2c\, n^{3/2} < \beta$, every run of the rule with constant $\beta$ on the rewards
$c\,x + d$ keeps the numbers of plays of any two arms within one up to round $n$; with whole-number
rewards, $c > 0$ and $\beta \ge 0$, if $\beta\, n^2 \sqrt{2 \log n} < c$, every such run plays an
arm with the largest average reward in each round $t$ with $K \le t < n$.** Let $K$ be a number of
arms, let $x_{j,0}, x_{j,1}, \dots$ be the rewards of the plays of arm $j$ in order, let $c > 0$,
$d$ and $\beta$ be real numbers and $n$ a natural number. A run of the index rule with constant
$\beta$ on the rewards $c\,x + d$ plays each arm once in its first $K$ rounds, in any order, and
after $t \ge K$ rounds an arm $j$ maximizing $\bar y_j + \beta \sqrt{2 \log t/N_j}$, where $N_j$ is
the number of rounds $u < t$ that played arm $j$ and $\bar y_j$ the average of the rewards
$c\,x_{j,m} + d$ with $m < N_j$; ties may be broken in any way. Let $N_j(t)$ be the number of rounds
$u < t$ that played arm $j$.

1. For natural numbers $t \ge 2$ and $s \ge 1$,
   $\sqrt{2 \log t/s} - \sqrt{2 \log t/(s + 1)} \ge 1/(2\,(s + 1)\sqrt{s + 1})$.
2. If $K \ge 2$, $0 \le x_{j,m} \le 1$ for all $j$ and $m$, and $2c\, n \sqrt{n} < \beta$, then for
   every run $A$, every $t \le n$ and all arms $j$ and $k$, $N_j(t) \le N_k(t) + 1$.
3. If every $x_{j,m}$ is a whole number, $\beta \ge 0$ and $\beta \sqrt{2 \log n}\, n^2 < c$, then
   for every run $A$, every round $t$ with $K \le t < n$ and every arm $j$, the average of the
   rewards $x$ of arm $j$ in the rounds before $t$ is at most the average of the rewards $x$ of the
   arm $A_t$.

For $\beta = 1$ the rule is UCB1. The logarithm is natural and $\log 0 = 0$.

Source: derived here; the bonus is that of UCB1 of P. Auer, N. Cesa-Bianchi and P. Fischer,
*Finite-time analysis of the multiarmed bandit problem*, Machine Learning 47 (2002), 235–256 (not
read; unverified). -/
theorem ucb_bonus_regimes :
    (∀ t N : ℕ, 2 ≤ t → 1 ≤ N →
      1 / (2 * ((N + 1) * √(N + 1))) ≤ √(2 * log t / N) - √(2 * log t / (N + 1 : ℕ))) ∧
    (∀ {x : Fin K → ℕ → ℝ}, (∀ j m, 0 ≤ x j m ∧ x j m ≤ 1) → ∀ {c : ℝ}, 0 < c →
      ∀ (d β : ℝ) (n : ℕ), 2 ≤ K → 2 * c * (n * √n) < β → ∀ {A : ℕ → Fin K},
      IsIndexRun (bonusIndex (fun t N ↦ √(2 * log t / N)) β (fun j m ↦ c * x j m + d)) A →
      ∀ t ≤ n, ∀ i j, Nat.count (A · = i) t ≤ Nat.count (A · = j) t + 1) ∧
    (∀ (x : Fin K → ℕ → ℤ) {c : ℝ}, 0 < c → ∀ (d β : ℝ) (n : ℕ), 0 ≤ β →
      β * √(2 * log n) * n ^ 2 < c → ∀ {A : ℕ → Fin K},
      IsIndexRun (bonusIndex (fun t N ↦ √(2 * log t / N)) β (fun j m ↦ c * x j m + d)) A →
      ∀ t, K ≤ t → t < n → ∀ j,
        (∑ m ∈ range (Nat.count (A · = j) t), (x j m : ℝ)) / Nat.count (A · = j) t ≤
          (∑ m ∈ range (Nat.count (A · = A t) t), (x (A t) m : ℝ)) /
            Nat.count (A · = A t) t) := by
  have hgap : ∀ t N : ℕ, 2 ≤ t → 1 ≤ N →
      1 / (2 * ((N + 1) * √(N + 1))) ≤ √(2 * log t / N) - √(2 * log t / (N + 1 : ℕ)) := by
    intro t N ht hN
    have hL : 1 ≤ 2 * log t := by
      have h2 : log 2 ≤ log t := log_le_log (by norm_num) (by exact_mod_cast ht)
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at this
      linarith
    have hL0 : 0 ≤ 2 * log t := by linarith
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hu0 : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hv0 : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
    have hu2 : √(N : ℝ) ^ 2 = N := Real.sq_sqrt (by linarith)
    have hv2 : √((N : ℝ) + 1) ^ 2 = N + 1 := Real.sq_sqrt (by linarith)
    have huv : √(N : ℝ) ≤ √((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hs : 1 ≤ √(2 * log t) := Real.one_le_sqrt.2 hL
    rw [Real.sqrt_div hL0, Real.sqrt_div hL0]
    push_cast
    set u := √(N : ℝ)
    set v := √((N : ℝ) + 1)
    have e : 1 / u - 1 / v = 1 / (u * v * (u + v)) := by
      rw [div_sub_div _ _ hu0.ne' hv0.ne', div_eq_div_iff (by positivity) (by positivity)]
      have h1 : (v - u) * (v + u) = 1 := by nlinarith
      linear_combination (u * v) * h1
    have key : 1 / (2 * ((N + 1) * v)) ≤ 1 / u - 1 / v := by
      rw [e]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [← hv2]
      nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0.le huv 2) hv0.le,
        mul_le_mul_of_nonneg_right huv (sq_nonneg v)]
    have hd : 0 ≤ 1 / u - 1 / v := by
      rw [e]
      positivity
    calc 1 / (2 * ((N + 1) * v)) ≤ 1 / u - 1 / v := key
      _ ≤ √(2 * log t) * (1 / u - 1 / v) := le_mul_of_one_le_left hd hs
      _ = √(2 * log t) / u - √(2 * log t) / v := by ring
  refine ⟨hgap, ?_, ?_⟩
  · intro x hx c hc d β n hK hβ A hA t ht i j
    refine ((small_rewards_equal_plays _ β hx hc d (n := n) ?_ hA) t ht).1 i j
    intro t N hKt htn hN1 hNn
    have g := hgap t N (by omega) hN1
    have hNn' : (N : ℝ) + 1 ≤ n := by exact_mod_cast hNn
    have hn0 : (0 : ℝ) < n := by linarith [(show (0 : ℝ) ≤ N from Nat.cast_nonneg N)]
    have hmono : ((N : ℝ) + 1) * √((N : ℝ) + 1) ≤ n * √n :=
      mul_le_mul hNn' (Real.sqrt_le_sqrt hNn') (Real.sqrt_nonneg _) hn0.le
    have hpos : 0 < ((N : ℝ) + 1) * √((N : ℝ) + 1) := by positivity
    have hnpos : 0 < (n : ℝ) * √n := by positivity
    have hβ0 : 0 < β := lt_of_le_of_lt (by positivity) hβ
    have h1 : c < β / (2 * (n * √n)) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have h2 : β / (2 * (n * √n)) ≤ β * (1 / (2 * ((N + 1) * √(N + 1)))) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left hβ0.le (by positivity) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left g hβ0.le
    push_cast at h3 ⊢
    linarith
  · intro x c hc d β n hβ hβn A hA
    refine large_rewards_greedy _ β x hc d ?_ hA
    intro t N hKt htn hN1 hNn
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hlogt : 0 ≤ log t := Real.log_natCast_nonneg t
    have hlog : log t ≤ log n := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0, Nat.cast_zero, log_zero]
        exact Real.log_natCast_nonneg n
      · exact log_le_log (by exact_mod_cast h0) (by exact_mod_cast htn.le)
    have hb1 : √(2 * log t / N) ≤ √(2 * log n) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hb0 : 0 ≤ √(2 * log t / N) := Real.sqrt_nonneg _
    refine ⟨mul_nonneg hβ hb0, ?_⟩
    have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    calc β * √(2 * log t / N) * n ^ 2 ≤ β * √(2 * log n) * n ^ 2 := by
          gcongr
      _ < c := hβn

/-- **With at least one arm, for $c > 0$ and real $d$, the range of the rewards seen, the largest
minus the smallest, is multiplied by $c$ when the rewards $x$ are replaced by $c\,x + d$; every
index rule whose bonus $\beta\, b(t, s)$ is multiplied by a number $\sigma$ with
$\sigma(c\,x + d, N) = c\,\sigma(x, N)$ makes the same choices on $c\,x + d$ as on $x$; in
particular the rule whose bonus is multiplied by the range seen does not depend on the unit or the
zero point.** Let $K \ge 1$ be a number of arms and $x_{j,0}, x_{j,1}, \dots$ the rewards of the
plays of arm $j$ in order; let $b(t, s)$ be real numbers for all natural numbers $t$ and $s$, and
$\beta$ a real number. For numbers of plays $N = (N_0, \dots, N_{K-1})$ the range of the rewards
seen is $\max x_{j,m} - \min x_{j,m}$ over the arms $j$ and the $m < N_j$, and $0$ when no reward
has been seen. Let $\sigma(y, N)$ be a real number for all rewards $y$ and numbers of plays $N$. A
run of the rule with bonus multiplied by $\sigma$ plays each arm once in its first $K$ rounds, in
any order, and after $t \ge K$ rounds an arm $j$ maximizing
$\bar x_j + \beta\, \sigma(x, N)\, b(t, N_j)$, where $N_j$ is the number of rounds $u < t$ that
played arm $j$ and $\bar x_j$ the average of its rewards so far; ties may be broken in any way; the
least-index run plays arm $t$ in round $t < K$ and later the least maximizing arm. Let $c > 0$ and
$d$ be real numbers: the rewards $c\,x_{j,m} + d$ are the same rewards in another unit, with another
zero point; $c = 100$ and $d = 0$ give cents instead of euros.

1. For all numbers of plays $N$, the range of the rewards $c\,x + d$ seen is $c$ times the range of
   the rewards $x$ seen.
2. If $\sigma(c\,x + d, N) = c\,\sigma(x, N)$ for all $N$, then a sequence of arms is a run of the
   rule with bonus multiplied by $\sigma$ on $c\,x + d$ exactly when it is a run of this rule on
   $x$, and the two least-index runs are equal.
3. The least-index runs of the rule with bonus multiplied by the range seen, on $c\,x + d$ and on
   $x$, are equal.

Source: derived here. -/
theorem range_rule_unit_free [NeZero K] (b : ℕ → ℕ → ℝ) (β : ℝ) (x : Fin K → ℕ → ℝ) {c : ℝ}
    (hc : 0 < c) (d : ℝ) :
    (∀ N, rangeSeen (fun j m ↦ c * x j m + d) N = c * rangeSeen x N) ∧
    (∀ σ : (Fin K → ℕ → ℝ) → (Fin K → ℕ) → ℝ, σ (fun j m ↦ c * x j m + d) = c • σ x →
      (∀ A, IsIndexRun (scaledIndex b β σ (fun j m ↦ c * x j m + d)) A ↔
        IsIndexRun (scaledIndex b β σ x) A) ∧
      indexArm (scaledIndex b β σ (fun j m ↦ c * x j m + d)) = indexArm (scaledIndex b β σ x)) ∧
    indexArm (scaledIndex b β rangeSeen (fun j m ↦ c * x j m + d)) =
      indexArm (scaledIndex b β rangeSeen x) := by
  have hr : ∀ N, rangeSeen (fun j m ↦ c * x j m + d) N = c * rangeSeen x N := by
    intro N
    unfold rangeSeen
    split_ifs with h
    · rw [sup'_affine h (fun p => x p.1 p.2) hc d, inf'_affine h (fun p => x p.1 p.2) hc d]
      ring
    · simp
  have hgen : ∀ σ : (Fin K → ℕ → ℝ) → (Fin K → ℕ) → ℝ, σ (fun j m ↦ c * x j m + d) = c • σ x →
      (∀ A, IsIndexRun (scaledIndex b β σ (fun j m ↦ c * x j m + d)) A ↔
        IsIndexRun (scaledIndex b β σ x) A) ∧
      indexArm (scaledIndex b β σ (fun j m ↦ c * x j m + d)) =
        indexArm (scaledIndex b β σ x) := by
    intro σ hσ
    have haff : ∀ t N, K ≤ t → (∀ j, N j ≠ 0) → ∃ a e, 0 < a ∧ ∀ j,
        scaledIndex b β σ (fun j m ↦ c * x j m + d) t N j =
          a * scaledIndex b β σ x t N j + e := fun t N _ hN => ⟨c, d, hc, fun j => by
      rw [scaledIndex, scaledIndex, mean_affine x c d N j (hN j), hσ, Pi.smul_apply, smul_eq_mul]
      ring⟩
    exact ⟨isIndexRun_iff_of_affine haff, indexArm_eq_of_affine haff⟩
  refine ⟨hr, hgen, (hgen rangeSeen (funext fun N => ?_)).2⟩
  rw [hr N]
  rfl

end Cslib.MachineLearning.UnitOfRewards
