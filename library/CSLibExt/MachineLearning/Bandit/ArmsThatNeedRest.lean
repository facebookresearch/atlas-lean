/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Arms that need rest

The reward of an arm grows with the time since its last pull: an advertisement tires, a machine
recharges. In which order should the arms be pulled?

There are $K$ arms and one arm $a_t$ is pulled at each round $t = 1, 2, \dots$. The gap $g_t$ is $t$
minus the round of the last pull of $a_t$ before $t$, or $t$ if there is none. The arm $i$ pulled
after a gap $g$ pays $f_i(g)$, where $f_i$ is nondecreasing with nonincreasing increments.

* `lastPull`, `gap`, `pulls`: the last pull of an arm before a round, the gap of a round, and the
  number of pulls of an arm.
* `sum_gaps`: the gaps of one arm add up to its last pull, and the gaps of all the rounds up to $n$
  add up to at most $\sum_{t \le n} \min(t, K)$.
* `take_turns`: when all $K \ge 1$ arms share the reward $f$, every schedule earns at most
  $\sum_{t \le n} f(\min(t, K))$ in $n$ rounds, and taking turns earns exactly this.
* `schedule_bound`: with concave nondecreasing rewards $f_i$ on $[0, \infty)$, every schedule in
  which the arm $i$ is pulled $m_i$ times in $n$ rounds earns at most $\sum_i m_i f_i(n/m_i)$, an
  arm never pulled counting $0$.
* `largest_reward_now_can_be_wrong`: with two arms paying $1$ and $\min(g, 4)/2$, taking at every
  round the arm with the larger current reward, breaking ties in favour of arm $0$, pulls the second
  arm every third round and earns $14$ in $12$ rounds, while pulling it every fourth round earns
  $15$, the most that any schedule earns.

**Reading.** With equal arms, take turns. With different arms the choice of the largest current
reward can come back to an arm too early: it does not count what a pull costs later. Nothing is
claimed on learning the functions $f_i$, on an optimal schedule for different arms in general, or on
random rewards.

## References

* R. Kleinberg and N. Immorlica, *Recharging Bandits*, IEEE Symposium on Foundations of Computer
  Science (FOCS) 2018 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.ArmsThatNeedRest

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Last pull before a round.** Let $I$ be a set of arms and $a_1, a_2, \dots$ a schedule, the arm
$a_s \in I$ being pulled at the round $s \ge 1$. The last pull of the arm $i$ before the round $t$
is the largest $s$ with $1 \le s < t$ and $a_s = i$, and $0$ if there is no such $s$.

Source: introduced here. -/
def lastPull (a : ℕ → ι) (k : ι) (t : ℕ) : ℕ := ((Ico 1 t).filter fun s => a s = k).sup id

/-- **Gap of a round.** For a schedule $a_1, a_2, \dots$ of arms, the gap of the round $t$ is $t$
minus the last pull of the arm $a_t$ before the round $t$: the number of rounds since this arm was
last pulled, or $t$ if it was not pulled before.

Source: introduced here. -/
def gap (a : ℕ → ι) (t : ℕ) : ℕ := t - lastPull a (a t) t

/-- **Number of pulls.** For a schedule $a_1, a_2, \dots$ of arms, the number of pulls of the arm
$i$ in the first $n$ rounds is the number of rounds $1 \le t \le n$ with $a_t = i$.

Source: introduced here. -/
def pulls (a : ℕ → ι) (k : ι) (n : ℕ) : ℕ := ((Icc 1 n).filter fun t => a t = k).card

/-! ### The gaps -/

-- The rounds up to `n + 1`.
private lemma Icc_one_succ (n : ℕ) : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
  ext x
  simp only [mem_Icc, mem_insert]
  omega

omit [Fintype ι] in
-- The last pull before `t` is before `t`.
private lemma lastPull_lt {a : ℕ → ι} {k : ι} {t : ℕ} (ht : 1 ≤ t) : lastPull a k t < t := by
  unfold lastPull
  rcases ((Ico 1 t).filter fun s => a s = k).eq_empty_or_nonempty with h | h
  · rw [h, sup_empty]
    exact ht
  · obtain ⟨s, hs, hsup⟩ := exists_mem_eq_sup _ h id
    rw [hsup]
    simp only [mem_filter, mem_Ico] at hs
    exact hs.1.2

omit [Fintype ι] in
-- The last pull before `t + 1`: the round `t` if the arm was pulled then, the last pull before `t`
-- otherwise.
private lemma lastPull_succ (a : ℕ → ι) (k : ι) {t : ℕ} (ht : 1 ≤ t) :
    lastPull a k (t + 1) = if a t = k then t else lastPull a k t := by
  unfold lastPull
  rw [Nat.Ico_succ_right_eq_insert_Ico ht]
  rw [filter_insert]
  split_ifs with h
  · rw [sup_insert]
    simp only [id]
    have := lastPull_lt (a := a) (k := k) ht
    unfold lastPull at this
    exact max_eq_left this.le
  · rfl

/-- **Every gap of a round $t \ge 1$ lies between $1$ and $t$; the gaps of the pulls of one arm in
the first $n$ rounds add up to its last pull before the round $n + 1$; and the gaps of the first $n$
rounds add up to the sum of these last pulls, which is at most $\sum_{t=1}^{n} \min(t, K)$.** Let
$I$ be a finite set of $K$ arms and $a_1, a_2, \dots$ a schedule, the arm $a_t \in I$ being pulled
at the round $t \ge 1$. The last pull of the arm $i$ before the round $t$ is the largest round $s$
with $1 \le s < t$ and $a_s = i$, or $0$ if there is none, and the gap $g_t$ is $t$ minus the last
pull of $a_t$ before $t$. Let $L_i$ be the last pull of the arm $i$ before the round $n + 1$. Then:

1. $1 \le g_t \le t$ for every round $t \ge 1$;
2. $\sum_{1 \le t \le n,\ a_t = i} g_t = L_i$ for every arm $i$;
3. $\sum_{t=1}^{n} g_t = \sum_i L_i$;
4. $\sum_{t=1}^{n} g_t \le \sum_{t=1}^{n} \min(t, K)$.

Source: derived here. -/
theorem sum_gaps (a : ℕ → ι) (n : ℕ) :
    (∀ t, 1 ≤ t → 1 ≤ gap a t ∧ gap a t ≤ t) ∧
    (∀ k, ∑ t ∈ (Icc 1 n).filter (fun t => a t = k), gap a t = lastPull a k (n + 1)) ∧
    ∑ t ∈ Icc 1 n, gap a t = ∑ k, lastPull a k (n + 1) ∧
    ∑ t ∈ Icc 1 n, gap a t ≤ ∑ t ∈ Icc 1 n, min t (Fintype.card ι) := by
  have hgap : ∀ t, 1 ≤ t → 1 ≤ gap a t ∧ gap a t ≤ t := fun t ht => by
    have := lastPull_lt (a := a) (k := a t) ht
    unfold gap
    omega
  -- the gaps of one arm telescope to its last pull
  have harm : ∀ n, ∀ k, ∑ t ∈ (Icc 1 n).filter (fun t => a t = k), gap a t =
      lastPull a k (n + 1) := by
    intro n
    induction n with
    | zero => intro k; simp [lastPull]
    | succ n ih =>
      intro k
      rw [Icc_one_succ]
      rw [filter_insert, lastPull_succ a k (by omega : 1 ≤ n + 1)]
      split_ifs with h
      · rw [sum_insert (by simp), ih k]
        have hlt := lastPull_lt (a := a) (k := k) (by omega : 1 ≤ n + 1)
        unfold gap
        rw [h]
        omega
      · exact ih k
  have hall : ∑ t ∈ Icc 1 n, gap a t = ∑ k, lastPull a k (n + 1) := by
    rw [← sum_fiberwise (Icc 1 n) a (gap a)]
    exact sum_congr rfl fun k _ => harm n k
  -- the sum of the last pulls of any set of arms is at most that of the latest rounds
  have hset : ∀ n (T : Finset ι), ∑ k ∈ T, lastPull a k (n + 1) ≤
      ∑ j ∈ range T.card, (n - j) := by
    intro n
    induction n with
    | zero => intro T; simp [lastPull]
    | succ n ih =>
      intro T
      have hsplit : ∀ k, lastPull a k (n + 1 + 1) =
          if a (n + 1) = k then n + 1 else lastPull a k (n + 1) :=
        fun k => lastPull_succ a k (by omega)
      by_cases hT : a (n + 1) ∈ T
      · rw [← insert_erase hT, sum_insert (notMem_erase _ _), card_insert_of_notMem
          (notMem_erase _ _), sum_range_succ']
        rw [hsplit]
        simp only [↓reduceIte]
        have h1 : ∑ k ∈ T.erase (a (n + 1)), lastPull a k (n + 1 + 1) =
            ∑ k ∈ T.erase (a (n + 1)), lastPull a k (n + 1) :=
          sum_congr rfl fun k hi => by
            rw [hsplit]
            simp only [(ne_of_mem_erase hi).symm, ↓reduceIte]
        rw [h1]
        have h2 := ih (T.erase (a (n + 1)))
        have h3 : ∑ j ∈ range (T.erase (a (n + 1))).card, (n - j) =
            ∑ j ∈ range (T.erase (a (n + 1))).card, (n + 1 - (j + 1)) :=
          sum_congr rfl fun j _ => by omega
        omega
      · have h1 : ∑ k ∈ T, lastPull a k (n + 1 + 1) = ∑ k ∈ T, lastPull a k (n + 1) :=
          sum_congr rfl fun k hi => by
            have hne : a (n + 1) ≠ k := fun h => hT (h ▸ hi)
            rw [hsplit]
            simp only [hne, ↓reduceIte]
        rw [h1]
        exact (ih T).trans (sum_le_sum fun j _ => by omega)
  -- the sum of the latest rounds is the sum of `min t K`
  have hlatest : ∀ n k, ∑ j ∈ range k, (n - j) = ∑ t ∈ Icc 1 n, min t k := by
    intro n k
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Icc_one_succ]
      rw [sum_insert (by simp), ← ih]
      have : ∑ j ∈ range k, (n + 1 - j) = ∑ j ∈ range k, (n - j) +
          ∑ j ∈ range k, (if j ≤ n then 1 else 0) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => by split_ifs <;> omega
      rw [this, add_comm]
      congr 1
      rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
      have : (range k).filter (fun j => j ≤ n) = range (min (n + 1) k) := by
        ext j
        simp only [mem_filter, mem_range]
        omega
      rw [this, card_range, min_comm]
  refine ⟨hgap, harm n, hall, ?_⟩
  rw [hall, ← hlatest]
  have := hset n univ
  rwa [card_univ] at this

/-! ### Equal arms: take turns -/

/-- **Taking turns.** For a nonempty finite set of $K$ arms numbered $0, \dots, K - 1$, the schedule
that pulls at the round $t \ge 1$ the arm numbered $(t - 1) \bmod K$; at the round $0$ it gives the
arm numbered $0$.

Source: introduced here. -/
def roundRobin [Nonempty ι] (e : Fin (Fintype.card ι) ≃ ι) (t : ℕ) : ι :=
  e ⟨(t - 1) % Fintype.card ι, Nat.mod_lt _ Fintype.card_pos⟩

-- When taking turns, the gap at the round `t ≥ 1` is `min t K`.
private lemma gap_roundRobin [Nonempty ι] (e : Fin (Fintype.card ι) ≃ ι) {t : ℕ} (ht : 1 ≤ t) :
    gap (roundRobin e) t = min t (Fintype.card ι) := by
  have hKpos : 0 < Fintype.card ι := Fintype.card_pos
  -- two rounds `1 ≤ s < t` give the same arm exactly when `K` divides `t - s`
  have hsame : ∀ s, 1 ≤ s → s < t → (roundRobin e s = roundRobin e t ↔
      s + Fintype.card ι ≤ t ∧ (t - 1) % Fintype.card ι = (s - 1) % Fintype.card ι) := by
    intro s hs hst
    unfold roundRobin
    rw [e.apply_eq_iff_eq, Fin.mk.injEq]
    constructor
    · intro h
      refine ⟨?_, h.symm⟩
      have hd : Fintype.card ι ∣ (t - 1) - (s - 1) :=
        Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm)
      have := Nat.le_of_dvd (by omega) hd
      omega
    · exact fun h => h.2.symm
  unfold gap lastPull
  rcases le_or_gt t (Fintype.card ι) with htK | htK
  · -- no earlier pull of the same arm
    have hempty : ((Ico 1 t).filter fun s => roundRobin e s = roundRobin e t) = ∅ := by
      ext s
      simp only [mem_filter, mem_Ico, Finset.notMem_empty, iff_false, not_and]
      intro ⟨hs, hst⟩ h
      have := ((hsame s hs hst).1 h).1
      omega
    rw [hempty, sup_empty, min_eq_left htK]
    rfl
  · -- the last pull of the same arm is `t - K`
    have hmem : t - Fintype.card ι ∈ (Ico 1 t).filter fun s => roundRobin e s = roundRobin e t := by
      simp only [mem_filter, mem_Ico]
      refine ⟨⟨by omega, by omega⟩, (hsame _ (by omega) (by omega)).2 ⟨by omega, ?_⟩⟩
      rw [show t - 1 = (t - Fintype.card ι - 1) + Fintype.card ι * 1 by omega,
        Nat.add_mul_mod_self_left]
    have hle : ((Ico 1 t).filter fun s => roundRobin e s = roundRobin e t).sup id ≤
        t - Fintype.card ι := by
      refine Finset.sup_le fun s hs => ?_
      simp only [mem_filter, mem_Ico] at hs
      have := ((hsame s hs.1.1 hs.1.2).1 hs.2).1
      simp only [id]
      omega
    have hge := le_sup (f := id) hmem
    simp only [id] at hge
    rw [le_antisymm hle hge, min_eq_right htK.le]
    omega

-- For nonincreasing increments, a value below `m` lies under the line of slope `c` through `m`
-- when every increment before `m` is at least `c`.
private lemma le_of_increments_ge {f : ℕ → ℝ} {g m : ℕ} {c : ℝ} (hgm : g ≤ m)
    (hc : ∀ j < m, c ≤ f (j + 1) - f j) : f g ≤ f m + c * ((g : ℝ) - m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hgm
  have htel := sum_range_sub (fun j => f (g + j)) k
  simp only [add_zero] at htel
  have hsum : ∑ _j ∈ range k, c ≤ ∑ j ∈ range k, (f (g + (j + 1)) - f (g + j)) :=
    sum_le_sum fun j hj => by
      rw [← add_assoc]
      exact hc _ (by simp at hj; omega)
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  push_cast
  linarith

-- For nonincreasing increments, a value above `m` lies under the line of slope `c` through `m`
-- when every increment from `m` on is at most `c`.
private lemma le_of_increments_le {f : ℕ → ℝ} {g m : ℕ} {c : ℝ} (hmg : m ≤ g)
    (hc : ∀ j, m ≤ j → f (j + 1) - f j ≤ c) : f g ≤ f m + c * ((g : ℝ) - m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmg
  have htel := sum_range_sub (fun j => f (m + j)) k
  simp only [add_zero] at htel
  have hsum : ∑ j ∈ range k, (f (m + (j + 1)) - f (m + j)) ≤ ∑ _j ∈ range k, c :=
    sum_le_sum fun j _ => by
      rw [← add_assoc]
      exact hc _ (by omega)
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  push_cast
  linarith

/-- **If every arm pays $f(g)$ after a gap $g$, with $f$ nondecreasing with nonincreasing
increments, every schedule earns at most $\sum_{t=1}^{n} f(\min(t, K))$ in the first $n$ rounds, and
taking turns earns this, its gap at the round $t$ being $\min(t, K)$.** Let $I$ be a finite set of
$K$ arms and $a_1, a_2, \dots$ a schedule, the arm $a_t \in I$ being pulled at the round $t \ge 1$.
The last pull of the arm $i$ before the round $t$ is the largest round $s$ with $1 \le s < t$ and
$a_s = i$, or $0$ if there is none, and the gap $g_t$ is $t$ minus the last pull of $a_t$ before
$t$. Assume $K \ge 1$, and let $f : \mathbb{N} \to \mathbb{R}$ be nondecreasing with $f(g + 2) -
f(g + 1) \le f(g + 1) - f(g)$ for every $g$. Taking turns pulls, at the round $t \ge 1$, the arm
numbered $(t - 1) \bmod K$ for a numbering $0, \dots, K - 1$ of the arms. Then for every $n$:

1. $\sum_{t=1}^{n} f(g_t) \le \sum_{t=1}^{n} f(\min(t, K))$ for every schedule;
2. when taking turns, $g_t = \min(t, K)$ for every round $t \ge 1$;
3. when taking turns, $\sum_{t=1}^{n} f(g_t) = \sum_{t=1}^{n} f(\min(t, K))$.

Source: derived here. -/
theorem take_turns [Nonempty ι] (f : ℕ → ℝ) (hmono : Monotone f)
    (hconc : ∀ g, f (g + 2) - f (g + 1) ≤ f (g + 1) - f g) (e : Fin (Fintype.card ι) ≃ ι)
    (n : ℕ) :
    (∀ a : ℕ → ι, ∑ t ∈ Icc 1 n, f (gap a t) ≤ ∑ t ∈ Icc 1 n, f (min t (Fintype.card ι))) ∧
    (∀ t, 1 ≤ t → gap (roundRobin e) t = min t (Fintype.card ι)) ∧
    ∑ t ∈ Icc 1 n, f (gap (roundRobin e) t) = ∑ t ∈ Icc 1 n, f (min t (Fintype.card ι)) := by
  have hKpos : 0 < Fintype.card ι := Fintype.card_pos
  -- the increments do not increase
  have hanti : ∀ k j, k ≤ j → f (j + 1) - f j ≤ f (k + 1) - f k := by
    intro k j hij
    induction hij with
    | refl => exact le_rfl
    | @step m _ ih =>
      have := hconc m
      linarith
  set c := f (Fintype.card ι) - f (Fintype.card ι - 1) with hc
  have hc0 : 0 ≤ c := sub_nonneg.2 (hmono (Nat.sub_le _ 1))
  have hcK : c = f (Fintype.card ι - 1 + 1) - f (Fintype.card ι - 1) := by
    rw [hc, Nat.sub_add_cancel hKpos]
  -- each reward lies under the line of slope `c` through `min t K`
  have hline : ∀ a : ℕ → ι, ∀ t ∈ Icc 1 n,
      f (gap a t) ≤ f (min t (Fintype.card ι)) +
        c * ((gap a t : ℝ) - (min t (Fintype.card ι) : ℕ)) := by
    intro a t ht
    rw [mem_Icc] at ht
    have hg := ((sum_gaps a n).1 t ht.1).2
    rcases le_or_gt (gap a t) (min t (Fintype.card ι)) with h | h
    · refine le_of_increments_ge h fun j hj => ?_
      rw [hcK]
      exact hanti j (Fintype.card ι - 1) (by omega)
    · have hmK : min t (Fintype.card ι) = Fintype.card ι := by
        rcases le_total t (Fintype.card ι) with htK | htK
        · rw [min_eq_left htK] at h; omega
        · exact min_eq_right htK
      rw [hmK] at h ⊢
      refine le_of_increments_le h.le fun j hj => ?_
      rw [hcK]
      exact hanti (Fintype.card ι - 1) j (by omega)
  refine ⟨fun a => ?_, fun t ht => gap_roundRobin e ht, ?_⟩
  · have hsum := sum_le_sum (hline a)
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib] at hsum
    have hgaps : (∑ t ∈ Icc 1 n, (gap a t : ℝ)) ≤
        ∑ t ∈ Icc 1 n, ((min t (Fintype.card ι) : ℕ) : ℝ) := by
      exact_mod_cast (sum_gaps a n).2.2.2
    nlinarith
  · exact sum_congr rfl fun t ht => by rw [gap_roundRobin e (mem_Icc.1 ht).1]

/-! ### Different arms: a bound for every schedule -/

/-- **If the arm $i$ pays $f_i(g)$ after a gap $g$, with $f_i$ concave and nondecreasing on
$[0, \infty)$, every schedule in which the arm $i$ is pulled $m_i$ times in the first $n$ rounds
earns at most $\sum_i m_i f_i(n/m_i)$ in these rounds, an arm never pulled counting $0$.** Let $I$
be a finite set of $K$ arms and $a_1, a_2, \dots$ a schedule, the arm $a_t \in I$ being pulled at
the round $t \ge 1$. The last pull of the arm $i$ before the round $t$ is the largest round $s$ with
$1 \le s < t$ and $a_s = i$, or $0$ if there is none, and the gap $g_t$ is $t$ minus the last pull
of $a_t$ before $t$. For every arm $i$ let $f_i : \mathbb{R} \to \mathbb{R}$ be concave and
nondecreasing on $[0, \infty)$, and let $m_i$ be the number of rounds $1 \le t \le n$ with
$a_t = i$. Then

$$\sum_{t=1}^{n} f_{a_t}(g_t) \le \sum_{i:\ m_i \ge 1} m_i\, f_i\Bigl(\frac{n}{m_i}\Bigr).$$

Source: arms whose reward is a concave nondecreasing function of the time since their last pull, and
an upper bound on every schedule by the concave relaxation in the rates of the pulls, are in R.
Kleinberg and N. Immorlica, *Recharging Bandits*, IEEE Symposium on Foundations of Computer Science
(FOCS) 2018 (not read; unverified). Derived here: this statement, with its proof. -/
theorem schedule_bound (f : ι → ℝ → ℝ) (hconc : ∀ k, ConcaveOn ℝ (Set.Ici 0) (f k))
    (hmono : ∀ k, MonotoneOn (f k) (Set.Ici 0)) (a : ℕ → ι) (n : ℕ) :
    ∑ t ∈ Icc 1 n, f (a t) (gap a t) ≤ ∑ k, (pulls a k n : ℝ) * f k (n / pulls a k n) := by
  rw [← sum_fiberwise (Icc 1 n) a (fun t => f (a t) (gap a t))]
  refine sum_le_sum fun k _ => ?_
  set P := (Icc 1 n).filter fun t => a t = k with hP
  have hcardP : P.card = pulls a k n := rfl
  have hsum : ∑ t ∈ P, f (a t) (gap a t) = ∑ t ∈ P, f k (gap a t) :=
    sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2]
  rw [hsum, ← hcardP]
  rcases Nat.eq_zero_or_pos P.card with h0 | hpos
  · rw [card_eq_zero.1 h0]
    simp
  · have hm : (0 : ℝ) < P.card := by exact_mod_cast hpos
    -- the gaps of the arm add up to its last pull, at most `n`
    have hgaps : (∑ t ∈ P, (gap a t : ℝ)) ≤ n := by
      have h1 := (sum_gaps a n).2.1 k
      have h2 : lastPull a k (n + 1) ≤ n := by
        have := lastPull_lt (a := a) (k := k) (t := n + 1) (by omega)
        omega
      rw [← hP] at h1
      exact_mod_cast h1 ▸ h2
    -- Jensen's inequality with equal weights
    have hjensen := (hconc k).le_map_sum (t := P) (w := fun _ => 1 / (P.card : ℝ))
      (p := fun t => (gap a t : ℝ)) (fun _ _ => by positivity)
      (by rw [sum_const, nsmul_eq_mul]; field_simp)
      (fun t _ => Set.mem_Ici.2 (Nat.cast_nonneg _))
    simp only [smul_eq_mul, ← mul_sum] at hjensen
    have hmean : 1 / (P.card : ℝ) * ∑ t ∈ P, (gap a t : ℝ) ≤ n / P.card := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hgaps hm.le
    have hmono' := hmono k (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by positivity)) hmean
    calc ∑ t ∈ P, f k (gap a t) = (P.card : ℝ) * (1 / P.card * ∑ t ∈ P, f k (gap a t)) := by
          field_simp
      _ ≤ (P.card : ℝ) * f k (n / P.card) :=
          mul_le_mul_of_nonneg_left (hjensen.trans hmono') hm.le

/-! ### The largest reward now can be the wrong choice -/

/-- **Rewards of the example with two arms.** The arm $0$ pays $1$ and the arm $1$ pays $\min(g,
4)/2$ after a gap $g$.

Source: introduced here. -/
noncomputable def exampleReward (k : Fin 2) (g : ℝ) : ℝ := if k = 0 then 1 else min g 4 / 2

/-- **Pulling the second arm periodically.** For natural numbers $p$ and $t$, the arm $1$ when $t$
is divisible by $p$ and the arm $0$ otherwise; for $p = 0$ the arm $1$ is pulled only at $t = 0$.

Source: introduced here. -/
def everyRound (p t : ℕ) : Fin 2 := if t % p = 0 then 1 else 0

omit [Fintype ι] in
-- The last pull before `t` depends only on the rounds before `t`.
private lemma lastPull_congr {a b : ℕ → ι} {k : ι} {t : ℕ}
    (h : ∀ s, 1 ≤ s → s < t → a s = b s) : lastPull a k t = lastPull b k t := by
  unfold lastPull
  congr 1
  exact filter_congr fun s hs => by rw [h s (mem_Ico.1 hs).1 (mem_Ico.1 hs).2]

-- The last pull of the arm `1` before `t` in the periodic schedule.
private lemma lastPull_everyRound {p t : ℕ} :
    lastPull (everyRound p) 1 t = p * ((t - 1) / p) := by
  unfold lastPull
  apply le_antisymm
  · refine Finset.sup_le fun s hs => ?_
    obtain ⟨hs12, h3⟩ := Finset.mem_filter.1 hs
    obtain ⟨h1, h2⟩ := mem_Ico.1 hs12
    simp only [everyRound] at h3
    have h0 : s % p = 0 := by
      by_contra h
      simp [h] at h3
    simp only [id]
    calc s = p * (s / p) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)).symm
      _ ≤ p * ((t - 1) / p) := Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega))
  · rcases Nat.eq_zero_or_pos (p * ((t - 1) / p)) with h | h
    · rw [h]
      exact Nat.zero_le _
    · have hle := Nat.mul_div_le (t - 1) p
      have hmem : p * ((t - 1) / p) ∈ (Ico 1 t).filter fun s => everyRound p s = 1 := by
        refine Finset.mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
        simp [everyRound]
      exact le_sup (f := id) hmem

-- The reward of the round `t ≥ 1` in the periodic schedule, for `p = 3` or `p = 4`.
private lemma reward_everyRound {p t : ℕ} (hp : p = 3 ∨ p = 4) (ht : 1 ≤ t) :
    exampleReward (everyRound p t) (gap (everyRound p) t) =
      if t % p = 0 then min (p : ℝ) 4 / 2 else 1 := by
  by_cases h : t % p = 0
  · have he : everyRound p t = 1 := by simp [everyRound, h]
    have hg : gap (everyRound p) t = p := by
      unfold gap
      rw [he, lastPull_everyRound]
      rcases hp with rfl | rfl <;> omega
    rw [hg, he]
    simp [exampleReward, h]
  · have he : everyRound p t = 0 := by simp [everyRound, h]
    rw [he]
    simp [exampleReward, h]

-- The total reward of the periodic schedule over `n` rounds, for `p = 3` or `p = 4`.
private lemma total_everyRound {p : ℕ} (hp : p = 3 ∨ p = 4) (n : ℕ) :
    ∑ t ∈ Icc 1 n, exampleReward (everyRound p t) (gap (everyRound p) t) =
      n + ((n / p : ℕ) : ℝ) * (min (p : ℝ) 4 / 2 - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Icc_one_succ, sum_insert (by simp), ih, reward_everyRound hp (by omega)]
    by_cases h : (n + 1) % p = 0
    · have hd : (n + 1) / p = n / p + 1 := by rcases hp with rfl | rfl <;> omega
      simp only [h, ↓reduceIte, hd]
      push_cast
      ring
    · have hd : (n + 1) / p = n / p := by rcases hp with rfl | rfl <;> omega
      simp only [h, ↓reduceIte, hd]
      push_cast
      ring

-- The rule of the largest current reward, with the arm `0` at a tie.
private lemma greedy_choice (t : ℕ) (ht : 1 ≤ t) :
    everyRound 3 t = if exampleReward 0 ((t - lastPull (everyRound 3) 0 t : ℕ) : ℝ) <
      exampleReward 1 ((t - lastPull (everyRound 3) 1 t : ℕ) : ℝ) then 1 else 0 := by
  rw [lastPull_everyRound]
  have hg : t - 3 * ((t - 1) / 3) = (t - 1) % 3 + 1 := by omega
  rw [hg]
  simp only [exampleReward, Fin.isValue, ↓reduceIte, everyRound]
  have h3 : (t - 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : (t - 1) % 3 = 0 ∨ (t - 1) % 3 = 1 ∨ (t - 1) % 3 = 2) with h | h | h
  · have : t % 3 ≠ 0 := by omega
    simp only [h, this, ↓reduceIte]
    norm_num
  · have : t % 3 ≠ 0 := by omega
    simp only [h, this, ↓reduceIte]
    norm_num
  · have : t % 3 = 0 := by omega
    simp only [h, this, ↓reduceIte]
    norm_num

/-- **With two arms paying $1$ and $\min(g, 4)/2$ after a gap $g$, taking at every round the arm
with the larger current reward, the first at a tie, pulls the second arm at the rounds divisible by
$3$ and at no other round, and earns $n + \lfloor n/3 \rfloor/2$ in $n$ rounds, while pulling the
second arm at the rounds divisible by $4$ earns $n + \lfloor n/4 \rfloor$; in $12$ rounds these are
$14$ and $15$, and no schedule earns more than $15$.** Take the arms $0$ and $1$; the arm $0$ pays
$f_0(g) = 1$ and the arm $1$ pays $f_1(g) = \min(g, 4)/2$ after a gap $g$. For a schedule $a_1, a_2,
\dots$, let $L_i(t)$ be the last pull of the arm $i$ before the round $t$ (the largest $s$ with $1
\le s < t$ and $a_s = i$, or $0$), and $g_t = t - L_{a_t}(t)$. The rule of the largest current
reward takes, at each round $t \ge 1$, the arm $1$ if $f_0(t - L_0(t)) < f_1(t - L_1(t))$ and the
arm $0$ otherwise. Let $b_t$ be the arm $1$ if $3$ divides $t$ and the arm $0$ otherwise, and $c_t$
the arm $1$ if $4$ divides $t$ and the arm $0$ otherwise. Then:

1. the schedule $b$ follows the rule of the largest current reward at every round $t \ge 1$;
2. every schedule that follows this rule at every round $t \ge 1$ agrees with $b$ at every round
   $t \ge 1$;
3. $b$ earns $n + \lfloor n/3 \rfloor/2$ in the first $n$ rounds, for every $n$;
4. $c$ earns $n + \lfloor n/4 \rfloor$ in the first $n$ rounds, for every $n$;
5. $b$ earns $14$ in the first $12$ rounds;
6. $c$ earns $15$ in the first $12$ rounds;
7. every schedule earns at most $15$ in the first $12$ rounds.

Source: derived here. -/
theorem largest_reward_now_can_be_wrong :
    (∀ t, 1 ≤ t → everyRound 3 t =
      if exampleReward 0 ((t - lastPull (everyRound 3) 0 t : ℕ) : ℝ) <
        exampleReward 1 ((t - lastPull (everyRound 3) 1 t : ℕ) : ℝ) then 1 else 0) ∧
    (∀ a : ℕ → Fin 2, (∀ t, 1 ≤ t → a t =
      if exampleReward 0 ((t - lastPull a 0 t : ℕ) : ℝ) <
        exampleReward 1 ((t - lastPull a 1 t : ℕ) : ℝ) then 1 else 0) →
      ∀ t, 1 ≤ t → a t = everyRound 3 t) ∧
    (∀ n, ∑ t ∈ Icc 1 n, exampleReward (everyRound 3 t) (gap (everyRound 3) t) =
      n + ((n / 3 : ℕ) : ℝ) / 2) ∧
    (∀ n, ∑ t ∈ Icc 1 n, exampleReward (everyRound 4 t) (gap (everyRound 4) t) =
      n + ((n / 4 : ℕ) : ℝ)) ∧
    ∑ t ∈ Icc 1 12, exampleReward (everyRound 3 t) (gap (everyRound 3) t) = 14 ∧
    ∑ t ∈ Icc 1 12, exampleReward (everyRound 4 t) (gap (everyRound 4) t) = 15 ∧
    ∀ a : ℕ → Fin 2, ∑ t ∈ Icc 1 12, exampleReward (a t) (gap a t) ≤ 15 := by
  have h3 : ∀ n, ∑ t ∈ Icc 1 n, exampleReward (everyRound 3 t) (gap (everyRound 3) t) =
      n + ((n / 3 : ℕ) : ℝ) / 2 := fun n => by
    rw [total_everyRound (Or.inl rfl)]
    norm_num
    ring
  have h4 : ∀ n, ∑ t ∈ Icc 1 n, exampleReward (everyRound 4 t) (gap (everyRound 4) t) =
      n + ((n / 4 : ℕ) : ℝ) := fun n => by
    rw [total_everyRound (Or.inr rfl)]
    norm_num
  refine ⟨greedy_choice, fun a ha => ?_, h3, h4, by rw [h3]; norm_num, by rw [h4]; norm_num,
    fun a => ?_⟩
  · -- the rule determines the schedule round after round
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      have hprev : ∀ s, 1 ≤ s → s < t → a s = everyRound 3 s := fun s hs hst => ih s hst hs
      rw [ha t ht, greedy_choice t ht, lastPull_congr (k := 0) hprev,
        lastPull_congr (k := 1) hprev]
  · -- the bound for every schedule
    have hconc : ∀ k, ConcaveOn ℝ (Set.Ici 0) (exampleReward k) := by
      intro k
      refine ⟨convex_Ici 0, fun x _ y _ u v hu hv huv => ?_⟩
      by_cases hi : k = 0
      · simp only [exampleReward, hi, ↓reduceIte, smul_eq_mul]
        linarith
      · simp only [exampleReward, hi, ↓reduceIte, smul_eq_mul]
        have h1 : u * min x 4 + v * min y 4 ≤ u * x + v * y := by
          nlinarith [min_le_left x 4, min_le_left y 4]
        have h2 : u * min x 4 + v * min y 4 ≤ 4 := by
          nlinarith [min_le_right x 4, min_le_right y 4]
        have := le_min h1 h2
        linarith
    have hmono : ∀ k, MonotoneOn (exampleReward k) (Set.Ici 0) := by
      intro k x _ y _ hxy
      by_cases hi : k = 0
      · simp [exampleReward, hi]
      · simp only [exampleReward, hi, ↓reduceIte]
        have := min_le_min_right 4 hxy
        linarith
    refine (schedule_bound exampleReward hconc hmono a 12).trans ?_
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [exampleReward, Fin.isValue, ↓reduceIte, h10, mul_one, Nat.cast_ofNat]
    -- the two numbers of pulls add up to `12`
    have hsum : pulls a 0 12 + pulls a 1 12 = 12 := by
      have := card_eq_sum_card_fiberwise (s := Icc 1 12) (t := univ) (f := a)
        (fun _ _ => mem_univ _)
      rw [Fin.sum_univ_two] at this
      simpa [pulls] using this.symm
    set m := (pulls a 1 12 : ℝ) with hm
    have hm0 : (pulls a 0 12 : ℝ) = 12 - m := by
      rw [hm]
      have : ((pulls a 0 12 + pulls a 1 12 : ℕ) : ℝ) = 12 := by exact_mod_cast hsum
      push_cast at this
      linarith
    rw [hm0]
    have hmnn : 0 ≤ m := Nat.cast_nonneg _
    have hle1 : m * (min (12 / m) 4 / 2) ≤ 2 * m := by
      have := min_le_right (12 / m) 4
      nlinarith
    have hle2 : m * (min (12 / m) 4 / 2) ≤ 6 := by
      rcases hmnn.lt_or_eq with hpos | hzero
      · have := min_le_left (12 / m) 4
        have h12 : m * (12 / m) = 12 := by field_simp
        nlinarith
      · rw [← hzero]
        norm_num
    rcases le_total m 3 with hm3 | hm3
    · linarith
    · linarith

end Cslib.MachineLearning.Bandit.ArmsThatNeedRest
