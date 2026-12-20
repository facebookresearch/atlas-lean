/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Obedience in a cyclic contest with costly ties -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CyclicDelaySignals

open Finset

/-- **Payoff in the cyclic three-action contest.** Actions are numbered modulo three. Winning
pays one, losing pays zero, and equal actions cost each player the specified real penalty.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 7.4, p. 147, uses the penalty one.
The extension to a variable tie cost is defined here. -/
def gain (d : ℝ) (i j : Fin 3) : ℝ :=
  if i=j then -d else if i=j + 1 then 1 else 0

/-- **Cyclic signal probabilities.** Divide each of the real orbit masses for ties, row wins
and column wins equally among its three ordered action pairs. This gives a probability law
when the masses are nonnegative and their sum is one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 7.4, p. 147, displays one balanced
no-tie law. The full orbit-mass parametrization is defined here. -/
def law (s w l : ℝ) (i j : Fin 3) : ℝ :=
  (if i=j then s else if i=j + 1 then w else l) / 3

/-- **Obedience of a cyclic recommendation.** In a three-action game numbered modulo three,
an action beats its predecessor for payoff one; a loss pays zero and a tie pays $-d$.
The device gives real weights $s,w,l$ to ties, row wins and column wins, split uniformly
within each orbit as in `law`. Obedience compares each recommended action to each fixed
replacement for either player, without dividing by the weight of the signal; it checks these
incentive inequalities only. When the weights are nonnegative and sum to one, they are the
probabilities of ties, row wins and column wins.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 7.4, p. 147, asks about a specific device
for tie penalty one. The three-parameter cyclic family and general penalty are defined here. -/
def Obedient (d s w l : ℝ) : Prop :=
  (∀ i k, 0 ≤ ∑ j, law s w l i j * (gain d i j - gain d k j)) ∧
  (∀ j k, 0 ≤ ∑ i, law s w l i j * (gain d j i - gain d k i))

/-- **Obedience polygon.** For a rotation-invariant device with tie mass $s$, row-win mass
$w$ and column-win mass $l$, let $d$ be the tie cost. Its obedience constraints reduce to
four tests. Against a one-step change in either direction the incentive depends only on
which player is recommended the action, not its label. The algebraic equivalence does not
require normalization; to get probabilities take nonnegative masses summing to one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 7.4, p. 147, asks whether the symmetric
no-tie device is a correlated equilibrium at $d=1$. The complete region is derived here. -/
theorem region (d s w l : ℝ) : Obedient d s w l ↔
    (1 + d) * s ≤ w + d * l ∧ l + d * s ≤ (1 + d) * w ∧
    (1 + d) * s ≤ l + d * w ∧ w + d * s ≤ (1 + d) * l := by
  constructor
  · rintro ⟨a, b⟩; have h1 := a 0 1; have h2 := a 0 2
    have h3 := b 0 1; have h4 := b 0 2
    norm_num [Fin.sum_univ_three, law, gain] at h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c, e⟩; constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_three, law, gain] <;> linarith

/-- **Maximum tie probability.** Let the tie cost $d$ be positive and let real weights
$s,w,l$ summing to one satisfy `Obedient`. Then $s\le 1/3$, with $s=1/3$ exactly when
$w=l=1/3$, and the weights $1/3,1/3,1/3$ satisfy `Obedient`. When the weights are also
nonnegative, they are the probabilities of a cyclic correlated equilibrium, so its tie
probability is at most $1/3$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 7.4, p. 147, poses the unit-cost instance.
This extremal tie probability and its equality criterion for every positive cost are proved here. -/
theorem tie_bound (d s w l : ℝ) (hd : 0 < d) (h : Obedient d s w l)
    (mass : s + w + l = 1) : s ≤ 1 / 3 ∧ (s = 1 / 3 ↔ w = 1 / 3 ∧ l = 1 / 3) ∧
      Obedient d (1 / 3) (1 / 3) (1 / 3) := by
  obtain ⟨A, B, C, D⟩ := (region ..).1 h
  have le : s ≤ 1 / 3 := by
    by_contra! bad; nlinarith only [A, C, mass,
      mul_pos (by linarith : 0 < 1 + d) (by linarith : 0 < 3 * s - 1),
      congrArg (fun z : ℝ => d * z) mass]
  refine ⟨le,⟨?_, ?_⟩, (region ..).2 (by refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)⟩
  · intro hs; have sum : w + l=2 / 3 := by linarith
    have hmul := congrArg (fun z : ℝ => d * z) sum
    have smul := congrArg (fun z : ℝ => d * z) hs
    have pair : w=l := by
      rcases lt_trichotomy w l with lt | eq | lt
      · nlinarith only [B, sum, hmul, smul, mul_pos hd (sub_pos.mpr lt), lt]
      · exact eq
      · nlinarith only [D, sum, hmul, smul, mul_pos hd (sub_pos.mpr lt), lt]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨a, b⟩; linarith

/-- **Efficient payoff divisions.** With tie cost $d>0$, take the rotation-invariant device
with no ties in which each row-winning pair gets $w/3$ and each column-winning pair gets
$(1-w)/3$, for $0\le w\le1$. This device is obedient exactly for $1/(2+d)≤w≤(1+d)/(2+d)$.
The row and column win probabilities $w$ and $1-w$ are also the players' expected payoffs,
because a win pays one and a loss zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 7.4, p. 147, asks about the balanced
no-tie recommendation at unit cost. All attainable asymmetric splits are identified here. -/
theorem efficient (d w : ℝ) (hd : 0 < d) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    Obedient d 0 w (1 - w) ↔ w ∈ Set.Icc (1 / (2 + d)) ((1 + d) / (2 + d)) := by
  have den : 0 < 2 + d := by linarith
  rw [region, Set.mem_Icc, div_le_iff₀ den, le_div_iff₀ den]; constructor
  · rintro ⟨_, a, _, b⟩; constructor <;> linarith
  · rintro ⟨a, b⟩; refine ⟨?_, by linarith, ?_, by linarith⟩
    · nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hw.2), hw.1]
    · nlinarith [mul_nonneg hd.le hw.1, hw.2]

end MathlibExt.GameTheory.CyclicDelaySignals
