/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

/-!
# A present-biased agent with one task: naive or sophisticated

A task must be done once, on one of the days $0, \dots, n$, at cost $c_t$ on day $t$, by an agent
who counts the cost of the current day fully and every later cost with weight $\beta$. A naive
agent believes that it will do the task on the cheapest later day if it waits; a sophisticated one
knows that its later selves will be present-biased too. Which of them does the task sooner, and
which pays less?

* `naiveDate`: the first day $\nu$ that is $n$ or has $c_\nu \le \beta c_s$ for every later day
  $s \le n$; ties go to acting now.
* `sophDate`: the day $\tau(t)$ chosen from day $t$ on by backward induction: $\tau(t) = t$ when
  $t < n$ and $c_t \le \beta c_{\tau(t+1)}$, $\tau(t) = \tau(t+1)$ when $t < n$ otherwise, and
  $\tau(t) = n$ when $t \ge n$; ties go to acting now.
* `sophDate_le_naiveDate`: $\tau(0) \le \nu$ for every $\beta$ and all real costs.
* `cost_sophDate_le`: $c_{\tau(0)} \le c_\nu$ when $\beta \le 1$ and $c_t \ge 0$ for $t \le n$.
* `naiveDate_one_eq_and_sophDate_one_eq`: for $\beta = 1$ and all real costs, both agents do the
  task on the first cheapest day $m \le n$.

**Reading.** Knowing that its later selves will put the task off too never makes an agent act later,
whatever $\beta$ and the costs are: when the naive day $\nu$ is before day $n$, its cost is at most
$\beta$ times every later cost, in particular the cost on the day that the later sophisticated
selves would choose, so the sophisticated self of day $\nu$ acts too. When $\beta \le 1$ and the
costs are nonnegative, knowing it never makes the agent pay more. With costs $3, 5, 8, 13$ on days
$0$ to $3$ and $\beta = 1/2$, the naive agent waits until day $3$ and pays $13$, while the
sophisticated one acts on day $1$ and pays $5$, since its self of day $2$ would wait until day $3$;
with $\beta = 1$ both act on day $0$ and pay $3$.

Nothing is claimed for tasks whose costs come later than the day on which they are done, or for a
discount factor between later days.

## References

* T. O'Donoghue and M. Rabin, *Doing it now or later*, American Economic Review 89 (1999).
* R. H. Strotz, *Myopia and inconsistency in dynamic utility maximization*, Review of Economic
  Studies 23 (1956).
-/

@[expose] public section

namespace Domains.Economics.IntertemporalChoice.PresentBiasedTask

/-- **The day on which a naive present-biased agent does a task: the first day $t$ that is the last
day $n$ or has $c_t \le \beta c_s$ for every later day $s \le n$.** A task must be done once, on one
of the days $0, 1, \dots, n$; doing it on day $t$ costs $c_t$ on that day, and on each day the agent
counts that day's cost with weight $1$ and every later cost with weight $\beta$. A naive self on day
$t$ believes that its later selves will do the task on the cheapest later day; for $\beta \ge 0$ it
therefore acts now when $c_t \le \beta c_s$ for every day $s$ with $t < s \le n$, with ties broken
towards acting now. For $\beta < 0$ this condition compares $c_t$ with $\beta$ times the largest
later cost; the definition is this condition for every $\beta$. The value is the least day of this
kind; it exists because the day $n$ is one.

Source: in substance, the naive agent of T. O'Donoghue and M. Rabin, *Doing it now or later*,
American Economic Review 89 (1999). Written here as notation for a task with immediate costs $c_t$.
-/
noncomputable def naiveDate (β : ℝ) (c : ℕ → ℝ) (n : ℕ) : ℕ :=
  sInf {t | t = n ∨ ∀ s, t < s → s ≤ n → c t ≤ β * c s}

/-- **The day on which a sophisticated present-biased agent, choosing from day $t$ on, does a task:
$t$ when $t < n$ and $c_t \le \beta c_{\tau(t+1)}$, the day $\tau(t+1)$ chosen from day $t + 1$ on
otherwise, and the last day $n$ when $t \ge n$.** A task must be done once, on one of the days
$0, 1, \dots, n$; doing it on day $t$ costs $c_t$ on that day, and on each day the agent counts that
day's cost with weight $1$ and every later cost with weight $\beta$. A sophisticated self knows that
its later selves are present-biased as well, so it compares the cost today with $\beta$ times the
cost on the day on which they would do the task, and acts now when the first is at most the second.

Source: in substance, the consistent planning of R. H. Strotz, *Myopia and inconsistency in dynamic
utility maximization*, Review of Economic Studies 23 (1956), and the sophisticated agent of T.
O'Donoghue and M. Rabin, *Doing it now or later*, American Economic Review 89 (1999). Written here
as notation for a task with immediate costs $c_t$. -/
noncomputable def sophDate (β : ℝ) (c : ℕ → ℝ) (n t : ℕ) : ℕ :=
  if t < n then
    (if c t ≤ β * c (sophDate β c n (t + 1)) then t else sophDate β c n (t + 1))
  else n
termination_by n - t

variable {β : ℝ} {c : ℕ → ℝ} {n : ℕ}

/-! ### The two dates -/

-- From the last day on, the task is done on the last day.
private lemma sophDate_of_le {t : ℕ} (h : n ≤ t) : sophDate β c n t = n := by
  rw [sophDate, ite_eq_right (by omega)]

-- Before the last day, self `t` acts now or leaves the task to the next selves.
private lemma sophDate_of_lt {t : ℕ} (h : t < n) :
    sophDate β c n t =
      if c t ≤ β * c (sophDate β c n (t + 1)) then t else sophDate β c n (t + 1) := by
  rw [sophDate, ite_eq_left h]

-- The date chosen from day `t` on lies between `t` and the last day.
private lemma sophDate_mem {t : ℕ} (h : t ≤ n) : t ≤ sophDate β c n t ∧ sophDate β c n t ≤ n := by
  induction h' : n - t generalizing t with
  | zero =>
    rw [sophDate_of_le (by omega)]
    omega
  | succ d ih =>
    have ih' := ih (t := t + 1) (by omega) (by omega)
    rw [sophDate_of_lt (by omega)]
    split_ifs <;> omega

-- The date is nondecreasing in the day from which it is chosen.
private lemma sophDate_monotone : Monotone (sophDate β c n) := by
  refine monotone_nat_of_le_succ fun t => ?_
  by_cases h : t < n
  · rw [sophDate_of_lt h]
    split_ifs
    · exact (sophDate_mem (by omega)).1.trans' (by omega)
    · exact le_rfl
  · rw [sophDate_of_le (by omega), sophDate_of_le (by omega)]

-- The naive self acts on its date.
private lemma naiveDate_mem :
    naiveDate β c n = n ∨ ∀ s, naiveDate β c n < s → s ≤ n →
      c (naiveDate β c n) ≤ β * c s :=
  Nat.sInf_mem (s := {t | t = n ∨ ∀ s, t < s → s ≤ n → c t ≤ β * c s}) ⟨n, Or.inl rfl⟩

-- The naive date is at most the last day.
private lemma naiveDate_le : naiveDate β c n ≤ n :=
  Nat.sInf_le (Or.inl rfl)

-- A sophisticated self acts on the naive date.
private lemma sophDate_naiveDate : sophDate β c n (naiveDate β c n) = naiveDate β c n := by
  rcases naiveDate_mem (β := β) (c := c) (n := n) with h | h
  · rw [h, sophDate_of_le le_rfl]
  · rcases eq_or_lt_of_le (naiveDate_le (β := β) (c := c) (n := n)) with e | hlt
    · rw [e, sophDate_of_le le_rfl]
    · have hm := sophDate_mem (β := β) (c := c) (n := n) (t := naiveDate β c n + 1) (by omega)
      rw [sophDate_of_lt hlt, ite_eq_left (h _ (by omega) hm.2)]

/-! ### Documented results -/

/-- **A sophisticated present-biased agent does a task with immediate costs no later than a naive
one, for every weight $\beta$ and all real costs.** A task must be done once, on one of the days
$0, 1, \dots, n$; doing it on day $t$ costs $c_t$ on that day, and on each day the agent counts that
day's cost with weight $1$ and every later cost with weight $\beta$. The naive agent does it on the
first day $\nu$ that is $n$ or has $c_\nu \le \beta c_s$ for every later day $s \le n$. The
sophisticated agent does it on the day $\tau(0)$ given by backward induction: $\tau(t) = n$ for
$t \ge n$, and for $t < n$, $\tau(t) = t$ when $c_t \le \beta c_{\tau(t+1)}$ and
$\tau(t) = \tau(t+1)$ otherwise. Ties are broken towards acting now for both agents. Then
$\tau(0) \le \nu$.

Source: in substance, that sophisticated agents do a task with immediate costs no later than naive
ones is in T. O'Donoghue and M. Rabin, *Doing it now or later*, American Economic Review 89 (1999).
Derived here: the form for every $\beta$ and all real costs, with its proof. -/
theorem sophDate_le_naiveDate : sophDate β c n 0 ≤ naiveDate β c n :=
  (sophDate_monotone (Nat.zero_le _)).trans_eq sophDate_naiveDate

/-- **A sophisticated present-biased agent with weight $\beta \le 1$ on later costs pays no more for
a task with nonnegative immediate costs than a naive one.** A task must be done once, on one of the
days $0, 1, \dots, n$; doing it on day $t$ costs $c_t$ on that day, and on each day the agent counts
that day's cost with weight $1$ and every later cost with weight $\beta$. The naive agent does it on
the first day $\nu$ that is $n$ or has $c_\nu \le \beta c_s$ for every later day $s \le n$. The
sophisticated agent does it on the day $\tau(0)$ given by backward induction: $\tau(t) = n$ for
$t \ge n$, and for $t < n$, $\tau(t) = t$ when $c_t \le \beta c_{\tau(t+1)}$ and
$\tau(t) = \tau(t+1)$ otherwise. Ties are broken towards acting now for both agents. Let
$\beta \le 1$ and $c_t \ge 0$ for every $t \le n$. Then $c_{\tau(0)} \le c_\nu$.

Source: in substance, the comparison of naive and sophisticated agents with immediate costs is in T.
O'Donoghue and M. Rabin, *Doing it now or later*, American Economic Review 89 (1999). Derived here:
the cost comparison for every $\beta \le 1$ and all nonnegative costs, with its proof. -/
theorem cost_sophDate_le (hβ : β ≤ 1) (hc : ∀ t ≤ n, 0 ≤ c t) :
    c (sophDate β c n 0) ≤ c (naiveDate β c n) := by
  -- each earlier self pays at most what the next selves would pay
  have step : ∀ t < n, c (sophDate β c n t) ≤ c (sophDate β c n (t + 1)) := by
    intro t ht
    have hm := sophDate_mem (β := β) (c := c) (n := n) (t := t + 1) (by omega)
    have h0 := hc _ hm.2
    rw [sophDate_of_lt ht]
    split_ifs with h
    · nlinarith
    · exact le_rfl
  have chain : ∀ u ≤ n, c (sophDate β c n 0) ≤ c (sophDate β c n u) := by
    intro u hu
    induction u with
    | zero => exact le_rfl
    | succ u ih => exact (ih (by omega)).trans (step u (by omega))
  rw [← sophDate_naiveDate (β := β)]
  exact chain _ naiveDate_le

/-- **Without present bias, $\beta = 1$, a naive and a sophisticated agent both do a task with
immediate costs on the first cheapest day.** A task must be done once, on one of the days
$0, 1, \dots, n$; doing it on day $t$ costs $c_t$ on that day, and on each day the agent counts that
day's cost with weight $1$ and every later cost with weight $\beta$. The naive agent does it on the
first day $\nu$ that is $n$ or has $c_\nu \le \beta c_s$ for every later day $s \le n$. The
sophisticated agent does it on the day $\tau(0)$ given by backward induction: $\tau(t) = n$ for
$t \ge n$, and for $t < n$, $\tau(t) = t$ when $c_t \le \beta c_{\tau(t+1)}$ and
$\tau(t) = \tau(t+1)$ otherwise. Ties are broken towards acting now for both agents. Let $\beta = 1$
and let $m \le n$ be the first day of least cost: $c_m \le c_s$ for every $s \le n$ and $c_m < c_s$
for every $s < m$. Then $\nu = m$ and $\tau(0) = m$.

Source: in substance, the naive and the sophisticated agents are those of T. O'Donoghue and M.
Rabin, *Doing it now or later*, American Economic Review 89 (1999). Derived here: the case
$\beta = 1$, with its proof. -/
theorem naiveDate_one_eq_and_sophDate_one_eq {m : ℕ} (hm : m ≤ n) (hmin : ∀ s ≤ n, c m ≤ c s)
    (hfirst : ∀ s < m, c m < c s) : naiveDate 1 c n = m ∧ sophDate 1 c n 0 = m := by
  constructor
  · have mem : m = n ∨ ∀ s, m < s → s ≤ n → c m ≤ 1 * c s :=
      Or.inr fun s _ hs => by rw [one_mul]; exact hmin s hs
    refine le_antisymm (Nat.sInf_le mem) ?_
    by_contra hlt
    push Not at hlt
    rcases naiveDate_mem (β := 1) (c := c) (n := n) with h | h
    · omega
    · have := h m hlt hm
      have := hfirst _ hlt
      linarith
  · have top : sophDate 1 c n m = m := by
      rcases eq_or_lt_of_le hm with e | hlt
      · rw [e, sophDate_of_le le_rfl]
      · have hmem := sophDate_mem (β := 1) (c := c) (n := n) (t := m + 1) (by omega)
        rw [sophDate_of_lt hlt, ite_eq_left (by rw [one_mul]; exact hmin _ hmem.2)]
    have down : ∀ d ≤ m, sophDate 1 c n (m - d) = m := by
      intro d hd
      induction d with
      | zero => simpa using top
      | succ d ih =>
        have ih' := ih (by omega)
        have e : m - (d + 1) + 1 = m - d := by omega
        rw [sophDate_of_lt (by omega), e, ih', ite_eq_right]
        rw [one_mul, not_le]
        exact hfirst _ (by omega)
    simpa using down m le_rfl

end Domains.Economics.IntertemporalChoice.PresentBiasedTask

end
