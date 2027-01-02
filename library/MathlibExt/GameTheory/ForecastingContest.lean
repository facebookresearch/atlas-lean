/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-!
# A contest in which the closest forecast wins: when everyone reports certainty

Forecasters compete for one prize: $n \ge 2$ forecasters, who all believe that an event happens with
probability $p \in [0, 1]$, each report a probability in $[0, 1]$; after the outcome, the
report closest to it, $1$ if the event happens and $0$ otherwise, wins a prize worth $1$, and a tie
is split evenly among the closest reports. Each forecaster maximizes its expected share of the
prize. Everyone reporting the belief $p$ is a Nash equilibrium exactly when $p \in \{0, 1\}$, or
$n = 2$ and $p = 1/2$, and everyone reporting $1$ is a Nash equilibrium exactly when
$p \ge 1 - 1/n$.

* `prize`, `contest`: the share of the prize when the closest report wins and ties are split, and
  the contest as a game, with payoffs the expected shares under the common belief $p$.
* `payoff_update_const`: for $n \ge 2$, a forecaster facing $n - 1$ others at $q$ gets $p$ above
  $q$, $1 - p$ below $q$ and $1/n$ at $q$.
* `isNash_const_iff`: for $n \ge 2$, everyone at $q$ is a Nash equilibrium exactly when $p \le 1/n$
  for $q < 1$ and $1 - p \le 1/n$ for $q > 0$.
* `isNash_const_one_iff`, `isNash_const_zero_iff`: for $n \ge 2$, everyone at $1$ is a Nash
  equilibrium exactly when $p \ge 1 - 1/n$, and everyone at $0$ exactly when $p \le 1/n$.
* `isNash_const_of_mem_Ioo_iff`: for $n \ge 2$ and $0 < q < 1$, everyone at $q$ is a Nash
  equilibrium exactly when $n = 2$ and $p = 1/2$.
* `isNash_truthful_iff`: for $n \ge 2$, everyone reporting $p$ is a Nash equilibrium exactly when
  $p \in \{0, 1\}$, or $n = 2$ and $p = 1/2$.

**Reading.** For ten forecasters who all believe $0.95$, everyone reporting certainty, $1$, is a
Nash equilibrium, since $0.95 \ge 1 - 1/10$. Three forecasters who all believe $0.6$ have no Nash
equilibrium in which they all report the same number: $0.6$ is neither at least $2/3$ nor at most
$1/3$. For two forecasters who believe $0.7$, both reporting $1$ is a Nash equilibrium, and both
reporting $0.7$ is not.

## References

* K. C. Lichtendahl Jr. and R. L. Winkler, *Probability elicitation, scoring rules, and competition
  among forecasters*, Management Science 53 (2007).
* J. Witkowski, R. Freeman, J. W. Vaughan, D. M. Pennock and A. Krause, *Incentive-compatible
  forecasting competitions*, Proceedings of the AAAI Conference on Artificial Intelligence 32
  (2018).
-/

@[expose] public section

namespace MathlibExt.GameTheory.ForecastingContest

open Finset
open scoped unitInterval

variable {n : ℕ}

/-- **The share of a prize worth $1$ that a forecaster gets when the report closest to the outcome
wins and a tie is split evenly among the closest reports.** For an outcome $y$, reports
$r_1, \dots, r_n$ and a forecaster $i$, the share is $1/k$ when the distance $|y - r_i|$ is the
least of the distances $|y - r_j|$, where $k$ is the number of forecasters at that least distance,
and $0$ otherwise. In the first case forecaster $i$ is itself among the $k$, so that
$k \ge 1$.

Source: in substance, the winner-take-all contest of K. C. Lichtendahl Jr. and R. L. Winkler,
*Probability elicitation, scoring rules, and competition among forecasters*, Management Science 53
(2007); written here with ties split evenly. -/
noncomputable def prize (y : ℝ) (r : Fin n → ℝ) (i : Fin n) : ℝ :=
  if ∀ j, |y - r i| ≤ |y - r j| then 1 / (#{j | |y - r j| = |y - r i|} : ℝ) else 0

/-- **The forecasting contest with $n$ forecasters who all believe that the event happens with
probability $p$.** For a natural number $n$ and $p \in [0, 1]$, the game whose players are $n$
forecasters, whose strategies are reports in $[0, 1]$, and in which the payoff of forecaster $i$ at
the reports $r$ is its expected share of the prize, $p$ times its share at the outcome $1$ plus
$1 - p$ times its share at the outcome $0$.

Source: in substance, the winner-take-all contest of K. C. Lichtendahl Jr. and R. L. Winkler,
*Probability elicitation, scoring rules, and competition among forecasters*, Management Science 53
(2007), for forecasters with a common belief. -/
noncomputable def contest (n : ℕ) (p : I) : StrategicGame (Fin n) (fun _ => I) where
  payoff i r := p * prize 1 (fun j => (r j : ℝ)) i + (1 - p) * prize 0 (fun j => (r j : ℝ)) i
  strategy_nonempty _ := inferInstance

-- When every report is the same, every forecaster is among the closest and gets `1/n`.
private lemma prize_const (y q : ℝ) (i : Fin n) : prize y (fun _ => q) i = 1 / n := by
  unfold prize
  simp

-- A forecaster alone at its report is the only closest one when it is nearer.
private lemma prize_update_of_ne (hn : 2 ≤ n) {y q t : ℝ} (hne : |y - q| ≠ |y - t|) (i : Fin n) :
    prize y (Function.update (fun _ => q) i t) i = if |y - t| ≤ |y - q| then 1 else 0 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have hf : ({j | |y - Function.update (fun _ => q) i t j| =
      |y - Function.update (fun _ => q) i t i|} : Finset (Fin n)) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Function.update_self]
    constructor
    · intro h
      by_contra hj
      rw [Function.update_of_ne hj] at h
      exact hne h
    · rintro rfl
      simp
  have key : (∀ j, |y - t| ≤ |y - Function.update (fun _ => q) i t j|) ↔ |y - t| ≤ |y - q| := by
    constructor
    · intro hall
      obtain ⟨j, hj⟩ := exists_ne i
      have := hall j
      rwa [Function.update_of_ne hj] at this
    · intro h j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]; exact h
  unfold prize
  rw [hf, Finset.card_singleton, Nat.cast_one, div_one, Function.update_self]
  simp only [key]

-- The real values of a profile of reports with one forecaster moved.
private lemma coe_update (q t : I) (i : Fin n) :
    (fun j => ((Function.update (fun _ => q) i t j : I) : ℝ)) =
      Function.update (fun _ => (q : ℝ)) i (t : ℝ) :=
  Function.comp_update (fun x : I => (x : ℝ)) (fun _ => q) i t

/-- **In the contest with $n \ge 2$ forecasters who all believe $p$, a forecaster facing $n - 1$
others at the report $q$ gets $p$ above $q$, $1 - p$ below $q$, and $1/n$ at $q$.** Let $n \ge 2$
forecasters, who all believe that an event happens with probability $p \in [0, 1]$, each report a
probability in $[0, 1]$; after the outcome, the report closest to it, $1$ if the event happens and
$0$ otherwise, wins a prize worth $1$, and a tie is split evenly among the closest reports. Each
forecaster's payoff is its expected share of the prize under the common belief $p$. Let every other
forecaster report $q \in [0, 1]$ and forecaster $i$ report $t \in [0, 1]$. Then the payoff of $i$ is
$p$ if $q < t$, $1 - p$ if $t < q$, and $1/n$ if $t = q$.

Source: derived here. -/
theorem payoff_update_const (hn : 2 ≤ n) (p q t : I) (i : Fin n) :
    (contest n p).payoff i (Function.update (fun _ => q) i t) =
      if (q : ℝ) < t then (p : ℝ) else if (t : ℝ) < q then 1 - (p : ℝ) else 1 / (n : ℝ) := by
  rcases eq_or_ne t q with rfl | hne
  · have h : Function.update (fun _ => t) i t = fun _ => t := Function.update_eq_self_iff.2 rfl
    simp only [contest, h, prize_const, lt_irrefl, ite_false]
    ring
  · have hne' : (t : ℝ) ≠ q := fun h => hne (Subtype.ext h)
    have hq0 : (0 : ℝ) ≤ q := q.2.1
    have hq1 : (q : ℝ) ≤ 1 := q.2.2
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have e1 : |(1 : ℝ) - q| ≠ |(1 : ℝ) - t| := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      intro h; exact hne' (by linarith)
    have e0 : |(0 : ℝ) - q| ≠ |(0 : ℝ) - t| := by
      rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg hq0, abs_of_nonneg ht0]
      exact Ne.symm hne'
    simp only [contest, coe_update, prize_update_of_ne hn e1, prize_update_of_ne hn e0]
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - q),
      zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg hq0, abs_of_nonneg ht0]
    rcases lt_or_gt_of_ne hne' with h | h <;> split_ifs <;> linarith

/-- **In the contest with $n \ge 2$ forecasters who all believe $p$, everyone reporting $q$ is a
Nash equilibrium exactly when $p \le 1/n$ for $q < 1$ and $1 - p \le 1/n$ for $q > 0$.** Let
$n \ge 2$ forecasters, who all believe that an event happens with probability $p \in [0, 1]$, each
report a probability in $[0, 1]$; after the outcome, the report closest to it, $1$ if the event
happens and $0$ otherwise, wins a prize worth $1$, and a tie is split evenly among the closest
reports. Each forecaster's payoff is its expected share of the prize under the common belief $p$.
For $q \in [0, 1]$, the profile in which every forecaster reports $q$ is a Nash equilibrium if and
only if $p \le 1/n$ when $q < 1$, and $1 - p \le 1/n$ when $q > 0$.

Source: derived here. -/
theorem isNash_const_iff (hn : 2 ≤ n) (p q : I) :
    (contest n p).IsNash (fun _ => q) ↔
      ((q : ℝ) < 1 → (p : ℝ) ≤ 1 / n) ∧ (0 < (q : ℝ) → 1 - (p : ℝ) ≤ 1 / n) := by
  have hconst : ∀ i, (contest n p).payoff i (fun _ => q) = 1 / n := fun i => by
    have h := payoff_update_const hn p q q i
    rw [Function.update_eq_self_iff.2 rfl] at h
    simpa using h
  have hi : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i⟩ := hi
  rw [StrategicGame.isNash_iff_update_le]
  constructor
  · intro h
    refine ⟨fun hq1 => ?_, fun hq0 => ?_⟩
    · have := h i 1
      rw [payoff_update_const hn, hconst, Set.Icc.coe_one] at this
      simpa [hq1] using this
    · have := h i 0
      rw [payoff_update_const hn, hconst, Set.Icc.coe_zero] at this
      simpa [not_lt.2 q.2.1, hq0] using this
  · rintro ⟨h1, h2⟩ j t
    rw [payoff_update_const hn, hconst]
    split_ifs with ha hb
    · exact h1 (lt_of_lt_of_le ha t.2.2)
    · exact h2 (lt_of_le_of_lt t.2.1 hb)
    · exact le_rfl

/-- **In the contest with $n \ge 2$ forecasters who all believe $p$, everyone reporting $1$ is a
Nash equilibrium exactly when $p \ge 1 - 1/n$.** Let $n \ge 2$ forecasters, who all believe that an
event happens with probability $p \in [0, 1]$, each report a probability in $[0, 1]$; after the
outcome, the report closest to it, $1$ if the event happens and $0$ otherwise, wins a prize worth
$1$, and a tie is split evenly among the closest reports. Each forecaster's payoff is its expected
share of the prize under the common belief $p$. The profile in which every forecaster reports $1$ is
a Nash equilibrium if and only if $p \ge 1 - 1/n$.

Source: in substance, the exaggerated reports of forecasters in winner-take-all contests in K. C.
Lichtendahl Jr. and R. L. Winkler, *Probability elicitation, scoring rules, and competition among
forecasters*, Management Science 53 (2007). Derived here: the condition. -/
theorem isNash_const_one_iff (hn : 2 ≤ n) (p : I) :
    (contest n p).IsNash (fun _ => 1) ↔ 1 - 1 / (n : ℝ) ≤ p := by
  rw [isNash_const_iff hn, Set.Icc.coe_one]
  constructor
  · rintro ⟨-, h⟩; linarith [h one_pos]
  · intro h; exact ⟨fun h1 => absurd h1 (lt_irrefl _), fun _ => by linarith⟩

/-- **In the contest with $n \ge 2$ forecasters who all believe $p$, everyone reporting $0$ is a
Nash equilibrium exactly when $p \le 1/n$.** Let $n \ge 2$ forecasters, who all believe that an
event happens with probability $p \in [0, 1]$, each report a probability in $[0, 1]$; after the
outcome, the report closest to it, $1$ if the event happens and $0$ otherwise, wins a prize worth
$1$, and a tie is split evenly among the closest reports. Each forecaster's payoff is its expected
share of the prize under the common belief $p$. The profile in which every forecaster reports $0$ is
a Nash equilibrium if and only if $p \le 1/n$.

Source: derived here. -/
theorem isNash_const_zero_iff (hn : 2 ≤ n) (p : I) :
    (contest n p).IsNash (fun _ => 0) ↔ (p : ℝ) ≤ 1 / n := by
  rw [isNash_const_iff hn, Set.Icc.coe_zero]
  constructor
  · rintro ⟨h, -⟩; exact h one_pos
  · intro h; exact ⟨fun _ => h, fun h0 => absurd h0 (lt_irrefl _)⟩

/-- **In the contest with $n \ge 2$ forecasters who all believe $p$, everyone reporting the same
$q \in (0, 1)$ is a Nash equilibrium exactly when $n = 2$ and $p = 1/2$.** Let $n \ge 2$
forecasters, who all believe that an event happens with probability $p \in [0, 1]$, each report a
probability in $[0, 1]$; after the outcome, the report closest to it, $1$ if the event happens and
$0$ otherwise, wins a prize worth $1$, and a tie is split evenly among the closest reports. Each
forecaster's payoff is its expected share of the prize under the common belief $p$. For $0 < q < 1$,
the profile in which every forecaster reports $q$ is a Nash equilibrium if and only if $n = 2$ and
$p = 1/2$.

Source: derived here. -/
theorem isNash_const_of_mem_Ioo_iff (hn : 2 ≤ n) (p q : I) (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) : (contest n p).IsNash (fun _ => q) ↔ n = 2 ∧ (p : ℝ) = 1 / 2 := by
  rw [isNash_const_iff hn]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · rintro ⟨h1, h2⟩
    have a := h1 hq1
    have b := h2 hq0
    have h2n : (1 : ℝ) ≤ 2 / n := by
      have : (2 : ℝ) / n = 1 / n + 1 / n := by ring
      linarith
    rw [le_div_iff₀ (by linarith)] at h2n
    have hn2 : (n : ℝ) = 2 := by linarith
    have : n = 2 := by exact_mod_cast hn2
    refine ⟨this, ?_⟩
    rw [hn2] at a b
    linarith
  · rintro ⟨rfl, hp⟩
    refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> push_cast <;> linarith

/-- **In the contest with $n \ge 2$ forecasters who all believe $p$, everyone reporting the belief
$p$ is a Nash equilibrium exactly when $p \in \{0, 1\}$, or $n = 2$ and $p = 1/2$.** Let $n \ge 2$
forecasters, who all believe that an event happens with probability $p \in [0, 1]$, each report a
probability in $[0, 1]$; after the outcome, the report closest to it, $1$ if the event happens and
$0$ otherwise, wins a prize worth $1$, and a tie is split evenly among the closest reports. Each
forecaster's payoff is its expected share of the prize under the common belief $p$. The profile in
which every forecaster reports $p$ is a Nash equilibrium if and only if $p = 0$, $p = 1$, or $n = 2$
and $p = 1/2$.

Source: in substance, that winner-take-all contests do not elicit the forecasters' beliefs, J.
Witkowski, R. Freeman, J. W. Vaughan, D. M. Pennock and A. Krause, *Incentive-compatible forecasting
competitions*, Proceedings of the AAAI Conference on Artificial Intelligence 32 (2018). Derived
here: the condition for this contest. -/
theorem isNash_truthful_iff (hn : 2 ≤ n) (p : I) :
    (contest n p).IsNash (fun _ => p) ↔
      (p : ℝ) = 0 ∨ (p : ℝ) = 1 ∨ (n = 2 ∧ (p : ℝ) = 1 / 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hinv : (0 : ℝ) < 1 / n := by positivity
  rcases eq_or_lt_of_le p.2.1 with h0 | h0
  · rw [isNash_const_iff hn, ← h0]
    simp only [true_or, iff_true]
    exact ⟨fun _ => hinv.le, fun h => absurd h (lt_irrefl _)⟩
  rcases eq_or_lt_of_le p.2.2 with h1 | h1
  · rw [isNash_const_iff hn, h1]
    simp only [true_or, or_true, iff_true]
    exact ⟨fun h => absurd h (lt_irrefl _), fun _ => by linarith⟩
  rw [isNash_const_of_mem_Ioo_iff hn p p h0 h1]
  constructor
  · intro h; exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · linarith
    · linarith
    · exact h

end MathlibExt.GameTheory.ForecastingContest
