/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic

/-! # A qualification cliff when scores against the bottom team are discarded -/

@[expose] public section
namespace MathlibExt.GameTheory.DiscardedOpponentJump

/-- **Four-team score-difference table with a variable final match.** Rows and
columns list the leader, the contender and two opponents in that order. An entry
is the row team's points scored minus points conceded against the column team;
a draw contributes zero. For a scale $L$ put $R=3L+5$. The contender's margin
against the last-named team is $z$; every other match stays fixed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns choice
from a profile. The score table and qualification convention are specified here. -/
def table (L z : ℤ) : Fin 4 → Fin 4 → ℤ :=
  let R := 3 * L + 5
  ![![0,-(L + 2), R + L, R],![L + 2, 0,-L, z],![-(R + L), L, 0, 0],![-R,-z, 0, 0]]

/-- **A single conceded scoring point can raise a runner-up's qualifying margin without bound.**
Use integer $L≥2$ and let the integer final-match margin $z$ range from $-L$ to $L$.
Rank teams by the sum of their three match margins. For the cross-group comparison
remove the runner-up's result against the bottom team, dropping the last-named
opponent when the two bottom totals tie. The leader and runner-up are strictly first
and second throughout. Against any required score $h$ from three through $L+1$,
qualifying is equivalent to losing with $h-L-2≤z<0$. A one-point defeat uniquely
maximizes the qualifying margin, which exceeds the margin after a draw by $L-1$;
every outright win gives the same qualifying score as a draw. A weak tie with the
outside score suffices. This is a score-difference group, not a win-count ranking.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns choice
rules. The qualifying jump under removal of one opponent is derived here. -/
theorem standings (L : ℤ) (large : 2 ≤ L) :
    let sum := fun z i => table L z i 0 + table L z i 1 + table L z i 2 + table L z i 3
    let bottom := fun z => if sum z 3≤sum z 2 then (3 : Fin 4) else 2
    let score := fun z => sum z 1 - table L z 1 (bottom z)
    (∀ z i j, table L z i j= -table L z j i) ∧
      (∀ z ∈ Set.Icc (-L) L, sum z 0>sum z 1 ∧ sum z 1>sum z 2 ∧ sum z 1>sum z 3 ∧
        (∀ h ∈ Set.Icc 3 (L + 1), h≤score z ↔ h - L - 2≤z ∧ z<0) ∧
          score z≤score (-1) ∧ (score z=score (-1) ↔ z= -1) ∧ (0≤z → score z=score 0)) ∧
      score (-1) - score 0=L - 1 := by
  intro sum bottom score
  have values z : sum z 0=6 * L + 8 ∧ sum z 1=2 + z ∧
      sum z 2= -(3 * L + 5) ∧ sum z 3= -(3 * L + 5) - z := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [sum, table] <;> ring
  have rule z : score z=if 0≤z then 2 else L + 2 + z := by
    obtain ⟨_, q, a, b⟩ := values z; dsimp only [score, bottom]; rw [q, a, b]
    by_cases hz : 0≤z
    · simp only [show -(3 * L + 5) - z≤ -(3 * L + 5) by omega, hz,↓reduceIte]; norm_num [table]
    · simp only [show ¬ -(3 * L + 5) - z≤ -(3 * L + 5) by omega, hz,↓reduceIte]
      norm_num [table]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro z i j; fin_cases i <;> fin_cases j <;> norm_num [table]
  · intro z hz; obtain ⟨p, q, a, b⟩ := values z
    rw [p, q, a, b, rule z, rule (-1), rule 0]; obtain ⟨lo, hi⟩ := hz
    norm_num; split_ifs <;> refine ⟨by omega, by omega, by omega, ?_, ?_⟩ <;>
      omega
  · rw [rule, rule]; norm_num; ring

end MathlibExt.GameTheory.DiscardedOpponentJump
