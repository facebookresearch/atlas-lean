/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-!
# A commitment device for a present-biased agent with one task

A task must be done once, on one of the days $0, \dots, n$, at cost $c_t$ on day $t$, by an agent
who counts the cost of the current day fully and every later cost with weight $\beta$. On day
$0$ it can buy, at a price $\kappa$, a device that fixes the day of the task. Who buys it, up to
which price, and does it lower the cost?

* `weightedCost`, `commitmentValue`: the cost $w(s)$ of day $s$ as seen on day $0$, $c_0$ or
  $\beta c_s$, and $\kappa^* = w(d) - \min_s w(s)$ for the day $d$ chosen without the device.
* `exists_lt_iff_lt_commitmentValue`: for $d \le n$, $\kappa^* \ge 0$, and a device is strictly
  preferred exactly when $\kappa < \kappa^*$.
* `naive_min_eq_and_not_lt`: for $\beta \ge 0$ and $\kappa \ge 0$, a naive agent never strictly
  prefers a device.
* `not_exists_lt_of_beta_eq_one`: for $\beta = 1$ and $\kappa \ge 0$, neither does a
  sophisticated agent.
* `cost_lt_of_lt`: for $0 < \beta \le 1$, nonnegative costs and $\kappa \ge 0$, a strictly
  preferred device fixes a cheaper day when the day $d$ chosen without it is at least $1$, and a
  later day when $d = 0$.

**Reading.** Among agents with $0 \le \beta \le 1$, only a sophisticated agent with present bias,
$\beta < 1$, pays for commitment: for $\beta \ge 0$ a naive agent, and for $\beta = 1$ a
sophisticated one, never strictly prefers a device at a price $\kappa \ge 0$, while for the day
$d \le n$ chosen without the device the self of day $0$ pays any price below
$\kappa^* = w(d) - \min_s w(s)$. Commitment does not lower the cost in every case: with
$0 < \beta \le 1$, nonnegative costs and a price $\kappa \ge 0$, an agent who would act later
commits to a cheaper day, but one who would act now commits only to a later day. With costs
$2, 3, 4$ and $\beta = 1/2$ the sophisticated agent, who acts when indifferent, would act on day $0$
at cost $2$, yet pays any price below $1/2$ to commit to day $1$ at cost $3$; with costs $10, 3, 4$
it would act on day $2$ at cost $4$ and pays any price below $1/2$ to commit to day $1$ at cost $3$.

Nothing is claimed for devices bought after day $0$, for costs that come after the day of the
task, or for a discount factor between later days.

## References

* T. O'Donoghue and M. Rabin, *Doing it now or later*, American Economic Review 89 (1999).
* R. H. Strotz, *Myopia and inconsistency in dynamic utility maximization*, Review of Economic
  Studies 23 (1956).
* D. Laibson, *Golden eggs and hyperbolic discounting*, Quarterly Journal of Economics 112 (1997).
-/

@[expose] public section

namespace Domains.Economics.IntertemporalChoice.CommitmentDevice

open Finset

/-- **How the self of day $0$ counts the cost of doing a task on day $s$: $c_0$ for $s = 0$ and
$\beta c_s$ for $s \ge 1$.** For a real number $\beta$, costs $c$ and a day $s$, the value is $c_0$
if $s = 0$ and $\beta c_s$ otherwise. For $0 \le \beta \le 1$ it stands for the cost of doing the
task on day $s$ as seen on day $0$ by an agent who gives the cost of the current day weight $1$ and
every later cost weight $\beta$.

Source: in substance, the present-biased weights for a task with immediate costs of T. O'Donoghue
and M. Rabin, *Doing it now or later*, American Economic Review 89 (1999); related: D. Laibson,
*Golden eggs and hyperbolic discounting*, Quarterly Journal of Economics 112 (1997). Written here as
notation. -/
noncomputable def weightedCost (β : ℝ) (c : ℕ → ℝ) (s : ℕ) : ℝ := if s = 0 then c 0 else β * c s

/-- **The value of a commitment device to the self of day $0$: the weighted cost of the day $d$ on
which the task would be done without the device, minus the least weighted cost over the days
$0, \dots, n$.** For a real number $\beta$, costs $c$, a last day $n$ and a day $d$, the value is
$w(d) - \min_{0 \le s \le n} w(s)$, where $w(s) = c_0$ for $s = 0$ and $w(s) = \beta c_s$ for
$s \ge 1$. For $d \le n$ it stands for the most that the self of day $0$ pays for the device: the
self of day $0$ strictly prefers to fix the day of the task in advance exactly when the price is
below this value.

Source: in substance, the value of precommitment to a sophisticated agent whose preferences change
over time is in R. H. Strotz, *Myopia and inconsistency in dynamic utility maximization*, Review of
Economic Studies 23 (1956); related: the present-biased weights and illiquid assets as commitment of
D. Laibson, *Golden eggs and hyperbolic discounting*, Quarterly Journal of Economics 112 (1997).
Written here as notation. -/
noncomputable def commitmentValue (β : ℝ) (c : ℕ → ℝ) (n d : ℕ) : ℝ :=
  weightedCost β c d - (range (n + 1)).inf' nonempty_range_add_one (weightedCost β c)

variable {β κ : ℝ} {c : ℕ → ℝ} {n : ℕ}

/-! ### Documented results -/

/-- **A present-biased agent strictly prefers to buy a device that fixes the day of a task exactly
when its price is below the value of commitment $\kappa^* = w(d) - \min_s w(s)$, and
$\kappa^* \ge 0$.** A task must be done once, on one of the days $0, 1, \dots, n$, and doing it on
day $s$ costs $c_s$ on that day. The self of day $0$ counts the cost of doing it on day $s$ as
$w(s) = c_0$ for $s = 0$ and $w(s) = \beta c_s$ for $s \ge 1$. On day $0$ the agent may buy, at a
price $\kappa$ paid on day $0$, a device that fixes the day of the task. Let $d \le n$ be the day on
which the task would be done without the device, for example the day of a sophisticated agent given
by backward induction. Then $\kappa^* = w(d) - \min_{0 \le s \le n} w(s) \ge 0$, and some day
$s \le n$ has $\kappa + w(s) < w(d)$ if and only if $\kappa < \kappa^*$.

Source: in substance, the value of precommitment to a sophisticated agent whose preferences change
over time is in R. H. Strotz, *Myopia and inconsistency in dynamic utility maximization*, Review of
Economic Studies 23 (1956); related: the present-biased weights and illiquid assets as commitment of
D. Laibson, *Golden eggs and hyperbolic discounting*, Quarterly Journal of Economics 112 (1997).
Derived here: the threshold $\kappa^*$, with its proof. -/
theorem exists_lt_iff_lt_commitmentValue {d : ℕ} (hd : d ≤ n) :
    0 ≤ commitmentValue β c n d ∧
      ((∃ s ≤ n, κ + weightedCost β c s < weightedCost β c d) ↔ κ < commitmentValue β c n d) := by
  have hmem : ∀ s, s ≤ n → s ∈ range (n + 1) := fun s hs => mem_range.2 (by omega)
  refine ⟨sub_nonneg.2 (inf'_le _ (hmem d hd)), ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs, h⟩
    have := inf'_le (weightedCost β c) (hmem s hs)
    simp only [commitmentValue]
    linarith
  · intro h
    obtain ⟨s, hs, hmin⟩ := exists_mem_eq_inf' (nonempty_range_add_one (n := n)) (weightedCost β c)
    refine ⟨s, by have := mem_range.1 hs; omega, ?_⟩
    simp only [commitmentValue] at h
    rw [hmin] at h
    linarith

/-- **A naive present-biased agent with $\beta \ge 0$, who expects to do a task on the cheapest
later day if it waits, never strictly prefers a commitment device at a price $\kappa \ge 0$.** A
task must be done once, on one of the days $0, 1, \dots, n$, and doing it on day $s$ costs $c_s$ on
that day. The self of day $0$ counts the cost of doing it on day $s$ as $w(s) = c_0$ for $s = 0$ and
$w(s) = \beta c_s$ for $s \ge 1$. On day $0$ the agent may buy, at a price $\kappa$ paid on day $0$,
a device that fixes the day of the task. Let $\beta \ge 0$ and $\kappa \ge 0$, and let $m$, with
$1 \le m \le n$, be a cheapest later day: $c_m \le c_s$ for every $1 \le s \le n$. The naive self of
day $0$ expects the cost $\min(c_0, \beta c_m)$, as it believes it will do the task now or on day
$m$. Then $\min(c_0, \beta c_m) = \min_{0 \le s \le n} w(s)$, and no day $s \le n$ has
$\kappa + w(s) < \min(c_0, \beta c_m)$.

Source: in substance, the naive agent with a task of immediate costs is that of T. O'Donoghue and M.
Rabin, *Doing it now or later*, American Economic Review 89 (1999), and the value of precommitment
to an agent whose preferences change over time is in R. H. Strotz, *Myopia and inconsistency in
dynamic utility maximization*, Review of Economic Studies 23 (1956). Derived here: the statement,
with its proof. -/
theorem naive_min_eq_and_not_lt (hβ : 0 ≤ β) (hκ : 0 ≤ κ) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hmin : ∀ s, 1 ≤ s → s ≤ n → c m ≤ c s) :
    min (c 0) (β * c m) = (range (n + 1)).inf' nonempty_range_add_one (weightedCost β c) ∧
      ¬ ∃ s ≤ n, κ + weightedCost β c s < min (c 0) (β * c m) := by
  have heq : min (c 0) (β * c m) =
      (range (n + 1)).inf' nonempty_range_add_one (weightedCost β c) := by
    apply le_antisymm
    · refine le_inf' _ _ fun s hs => ?_
      have hs' : s ≤ n := by have := mem_range.1 hs; omega
      rcases Nat.eq_zero_or_pos s with rfl | hpos
      · simp [weightedCost]
      · simp only [weightedCost, Nat.pos_iff_ne_zero.1 hpos, ↓reduceIte]
        exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (hmin s hpos hs') hβ)
    · rcases le_total (c 0) (β * c m) with h | h
      · rw [min_eq_left h]
        exact (inf'_le _ (mem_range.2 (by omega : 0 < n + 1))).trans (by simp [weightedCost])
      · rw [min_eq_right h]
        refine (inf'_le _ (mem_range.2 (by omega : m < n + 1))).trans ?_
        have hm0 : m ≠ 0 := by omega
        simp [weightedCost, hm0]
  refine ⟨heq, ?_⟩
  rintro ⟨s, hs, h⟩
  have := inf'_le (weightedCost β c) (mem_range.2 (by omega : s < n + 1))
  rw [← heq] at this
  linarith

/-- **Without present bias, $\beta = 1$, a sophisticated agent never strictly prefers a device that
fixes the day of a task at a price $\kappa \ge 0$.** A task must be done once, on one of the days
$0, 1, \dots, n$, and doing it on day $s$ costs $c_s$ on that day. The self of day $0$ counts the
cost of doing it on day $s$ as $w(s) = c_0$ for $s = 0$ and $w(s) = \beta c_s$ for $s \ge 1$. On day
$0$ the agent may buy, at a price $\kappa$ paid on day $0$, a device that fixes the day of the task.
Let $\beta = 1$, so that $w(s) = c_s$, and let $\tau$ be the sophisticated agent's days, given by
backward induction: $\tau(t) = n$ for $t \ge n$, and for $t < n$, $\tau(t) = t$ when
$c_t \le c_{\tau(t+1)}$ and $\tau(t) = \tau(t+1)$ otherwise. Let $\kappa \ge 0$. Then no day
$s \le n$ has $\kappa + c_s < c_{\tau(0)}$.

Source: in substance, the sophisticated agent with a task of immediate costs, whose days are given
by backward induction, is that of T. O'Donoghue and M. Rabin, *Doing it now or later*, American
Economic Review 89 (1999), and the value of precommitment to such an agent is in R. H. Strotz,
*Myopia and inconsistency in dynamic utility maximization*, Review of Economic Studies 23 (1956).
Derived here: the statement, with its proof. -/
theorem not_exists_lt_of_beta_eq_one {τ : ℕ → ℕ} (hτn : ∀ t, n ≤ t → τ t = n)
    (hτ : ∀ t, t < n → τ t = if c t ≤ 1 * c (τ (t + 1)) then t else τ (t + 1)) (hκ : 0 ≤ κ) :
    ¬ ∃ s ≤ n, κ + weightedCost 1 c s < weightedCost 1 c (τ 0) := by
  -- without present bias, the date chosen from day `t` on is a cheapest day from `t` on
  have key : ∀ d t, n - t = d → ∀ s, t ≤ s → s ≤ n → c (τ t) ≤ c s := by
    intro d
    induction d with
    | zero =>
      intro t ht s hts hsn
      rw [hτn t (by omega), show s = n by omega]
    | succ d ih =>
      intro t ht s hts hsn
      have ih' := ih (t + 1) (by omega)
      rw [hτ t (by omega)]
      split_ifs with h
      · rcases eq_or_lt_of_le hts with rfl | hlt
        · exact le_rfl
        · rw [one_mul] at h
          exact h.trans (ih' s hlt hsn)
      · rcases eq_or_lt_of_le hts with rfl | hlt
        · rw [one_mul, not_le] at h
          exact h.le
        · exact ih' s hlt hsn
  have hw : ∀ s, weightedCost 1 c s = c s := by
    intro s
    by_cases hs : s = 0
    · subst hs; simp [weightedCost]
    · simp [weightedCost, hs]
  rintro ⟨s, hs, h⟩
  rw [hw, hw] at h
  have := key (n - 0) 0 rfl s (Nat.zero_le s) hs
  linarith

/-- **A present-biased agent with $0 < \beta \le 1$ and nonnegative costs uses a commitment device
bought at a price $\kappa \ge 0$ to do a task on a cheaper day when it would otherwise act later,
and to postpone the task when it would otherwise act now.** A task must be done once, on one of the
days $0, 1, \dots, n$, and doing it on day $s$ costs $c_s$ on that day. The self of day $0$ counts
the cost of doing it on day $s$ as $w(s) = c_0$ for $s = 0$ and $w(s) = \beta c_s$ for $s \ge 1$. On
day $0$ the agent may buy, at a price $\kappa$ paid on day $0$, a device that fixes the day of the
task. Let $0 < \beta \le 1$, $c_t \ge 0$ for every $t \le n$, $\kappa \ge 0$ and $d \le n$, and let
$s$ be a day with $\kappa + w(s) < w(d)$. If $d \ge 1$ then $c_s < c_d$; if $d = 0$ then $s \ge 1$.

Source: in substance, the value of precommitment to a sophisticated agent whose preferences change
over time is in R. H. Strotz, *Myopia and inconsistency in dynamic utility maximization*, Review of
Economic Studies 23 (1956); related: the present-biased weights and illiquid assets as commitment of
D. Laibson, *Golden eggs and hyperbolic discounting*, Quarterly Journal of Economics 112 (1997).
Derived here: the direction of the change in cost, with its proof. -/
theorem cost_lt_of_lt (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : ∀ t ≤ n, 0 ≤ c t) (hκ : 0 ≤ κ)
    {d s : ℕ} (hdn : d ≤ n) (h : κ + weightedCost β c s < weightedCost β c d) :
    (1 ≤ d → c s < c d) ∧ (d = 0 → 1 ≤ s) := by
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · have hd0 : d ≠ 0 := by omega
    simp only [weightedCost, hd0, ↓reduceIte] at h
    have hcd := hc d hdn
    by_cases hs : s = 0
    · subst hs
      simp only [↓reduceIte] at h
      nlinarith
    · simp only [hs, ↓reduceIte] at h
      by_contra hle
      push Not at hle
      nlinarith
  · subst hd
    by_contra hs
    push Not at hs
    have : s = 0 := by omega
    subst this
    linarith

end Domains.Economics.IntertemporalChoice.CommitmentDevice

end
