/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.RepeatedPrisonersDilemma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Tit-for-tat never wins a match of a prisoner's dilemma with S ≤ T

In a repeated prisoner's dilemma with $n$ rounds and real payoffs $T$, $R$, $P$, $S$, tit-for-tat
cooperates first and then copies the opponent's previous action. Against an arbitrary sequence of
the opponent's actions, how does its total compare with the opponent's?

* `titForTat`: tit-for-tat against a sequence of the opponent's actions.
* `sum_stage_sub_sum_stage`: for every real payoffs, every sequence and every $n$, the opponent's
  total minus that of tit-for-tat is $T - S$ when the opponent defected in round $n - 1$, and $0$
  otherwise.
* `sum_stage_le`: for $S \le T$, tit-for-tat never scores more than its opponent.
* `sum_stage_lt_iff`: for $S < T$, it scores strictly less exactly when the opponent defected in
  the last round.

**Reading.** For every real payoffs with $S \le T$, every number of rounds and every opponent,
adaptive or random, tit-for-tat never has the larger total in a match: the opponent's total is
larger by exactly $T - S$ when the opponent defects in the last round, and equal otherwise. Yet it
can collect the highest total in a tournament: with the payoffs $(T, R, P, S) = (5, 3, 1, 0)$ and
$10$ rounds, a round robin of two copies of tit-for-tat and one player who defects in every round
gives $39$, $39$ and $28$, since tit-for-tat gets $30$ against its copy and $9$ against the
defector, who gets $14$ in each of its matches.

Nothing is claimed for discounted payoffs, for errors in the actions, or for tournaments other
than the example in the tests.

## References

* R. Axelrod, *The Evolution of Cooperation*, Basic Books (1984).
* R. Axelrod, *Effective choice in the prisoner's dilemma*, Journal of Conflict Resolution 24
  (1980).
-/

@[expose] public section

namespace MathlibExt.GameTheory.TitForTatNeverWins

open Finset MathlibExt.GameTheory.RepeatedPrisonersDilemma

/-- **Tit-for-tat against a sequence of actions.** For a sequence $o_0, o_1, \dots$ of the
opponent's actions, with $\mathsf{true}$ for cooperate, tit-for-tat cooperates in round $0$ and
plays the opponent's previous action $o_{t-1}$ in round $t \ge 1$.

Source: in substance, the strategy of R. Axelrod, *Effective choice in the prisoner's dilemma*,
Journal of Conflict Resolution 24 (1980). Written here for a sequence of the opponent's actions. -/
def titForTat (o : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | t + 1 => o t

/-! ### Documented results -/

/-- **In $n$ rounds of a prisoner's dilemma with any real payoffs, the opponent's total minus the
total of tit-for-tat is $T - S$ if tit-for-tat would defect in round $n$, and $0$ otherwise, for
every sequence of the opponent's actions.** Two players play $n$ rounds of a game with two actions,
cooperate and defect, and real payoffs: $R$ to both for mutual cooperation, $P$ to both for mutual
defection, and $T$ to a defector against a cooperator, who gets $S$. The opponent plays an arbitrary
sequence $o_0, o_1, \dots$ of actions, so that every opponent, adaptive or random, is covered play
by play, and tit-for-tat cooperates in round $0$ and plays $o_{t-1}$ in round $t \ge 1$. Then the
opponent's total over the rounds $0, \dots, n - 1$ minus that of tit-for-tat is $T - S$ when the
opponent defected in round $n - 1$, and $0$ when it cooperated there or when $n = 0$. In a round
with equal actions both get the same payoff, and the rounds in which only one player defects are the
switches of the sequence $\mathsf{true}, o_0, \dots, o_{n-1}$ from cooperate to defect, which give
the opponent $T - S$ more, and back, which give it $T - S$ less.

Source: in substance, that tit-for-tat never scores more than its opponent is in R. Axelrod, *The
Evolution of Cooperation*, Basic Books (1984). Derived here: the exact difference for every sequence
and every real payoffs, with its proof. -/
theorem sum_stage_sub_sum_stage (g : Payoffs) (o : ℕ → Bool) (n : ℕ) :
    ∑ t ∈ range n, g.stage (o t) (titForTat o t) - ∑ t ∈ range n, g.stage (titForTat o t) (o t) =
      if titForTat o n then 0 else g.temptation - g.sucker := by
  induction n with
  | zero => simp [titForTat]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have h : ∑ t ∈ range n, g.stage (o t) (titForTat o t) + g.stage (o n) (titForTat o n) -
        (∑ t ∈ range n, g.stage (titForTat o t) (o t) + g.stage (titForTat o n) (o n)) =
        (∑ t ∈ range n, g.stage (o t) (titForTat o t) -
          ∑ t ∈ range n, g.stage (titForTat o t) (o t)) +
        (g.stage (o n) (titForTat o n) - g.stage (titForTat o n) (o n)) := by ring
    rw [h, ih]
    change _ = if o n then 0 else g.temptation - g.sucker
    cases hn : titForTat o n <;> cases o n <;> simp [Payoffs.stage]

/-- **In $n$ rounds of a prisoner's dilemma with $S \le T$, tit-for-tat never scores more than its
opponent, for every sequence of the opponent's actions.** Two players play $n$ rounds of a game with
two actions, cooperate and defect, and real payoffs: $R$ to both for mutual cooperation, $P$ to both
for mutual defection, and $T$ to a defector against a cooperator, who gets $S$. The opponent plays
an arbitrary sequence $o_0, o_1, \dots$ of actions, so that every opponent, adaptive or random, is
covered play by play, and tit-for-tat cooperates in round $0$ and plays $o_{t-1}$ in round
$t \ge 1$. Let $S \le T$. Then the total of tit-for-tat over the rounds $0, \dots, n - 1$ is at most
the opponent's.

Source: in substance, R. Axelrod, *The Evolution of Cooperation*, Basic Books (1984). Derived here:
the statement for every sequence, with its proof. -/
theorem sum_stage_le (g : Payoffs) (h : g.sucker ≤ g.temptation) (o : ℕ → Bool) (n : ℕ) :
    ∑ t ∈ range n, g.stage (titForTat o t) (o t) ≤
      ∑ t ∈ range n, g.stage (o t) (titForTat o t) := by
  have := sum_stage_sub_sum_stage g o n
  split_ifs at this <;> linarith

/-- **In $n$ rounds of a prisoner's dilemma with $S < T$, tit-for-tat scores strictly less than its
opponent exactly when the opponent defected in the last round.** Two players play $n$ rounds of a
game with two actions, cooperate and defect, and real payoffs: $R$ to both for mutual cooperation,
$P$ to both for mutual defection, and $T$ to a defector against a cooperator, who gets $S$. The
opponent plays an arbitrary sequence $o_0, o_1, \dots$ of actions, so that every opponent, adaptive
or random, is covered play by play, and tit-for-tat cooperates in round $0$ and plays $o_{t-1}$ in
round $t \ge 1$. Let $S < T$. Then the total of tit-for-tat over the rounds $0, \dots, n - 1$ is
strictly smaller than the opponent's if and only if tit-for-tat would defect in round $n$: $n \ge 1$
and $o_{n-1}$ is a defection; otherwise the two totals are equal.

Source: in substance, R. Axelrod, *The Evolution of Cooperation*, Basic Books (1984). Derived here:
the statement, with its proof. -/
theorem sum_stage_lt_iff (g : Payoffs) (h : g.sucker < g.temptation) (o : ℕ → Bool) (n : ℕ) :
    ∑ t ∈ range n, g.stage (titForTat o t) (o t) <
        ∑ t ∈ range n, g.stage (o t) (titForTat o t) ↔ titForTat o n = false := by
  have := sum_stage_sub_sum_stage g o n
  cases hn : titForTat o n <;> rw [hn] at this <;> simp at this ⊢ <;> linarith

end MathlibExt.GameTheory.TitForTatNeverWins

end
