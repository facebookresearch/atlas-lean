/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # How many winners can increasing a tied contest's credit reveal? -/

@[expose] public section
namespace MathlibExt.GameTheory.IntermediateTieCredit

/-- **Wins and ties on a strict-ballot profile with eight candidates.** Each listed
ordered pair generates two complete ballots: its two names, then all other names in
increasing order; and those other names in reverse order, then the same ordered pair.
Every resulting ballot has weight one. The record of a name counts strict majority
wins and tied contests against *other* names. A voter's ballot itself has no ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns voting
from preference profiles. The electorate and head-to-head records are defined here. -/
def record (i : Fin 8) : ℕ × ℕ :=
  let V := List.finRange 8
  let edges : List (Fin 8 × Fin 8) :=
    [(1, 0), (3, 0), (0, 5), (0, 6), (7, 0), (5, 1), (1, 6), (7, 1), (2, 6),
    (4, 3), (3, 5), (6, 3), (3, 7), (4, 5), (6, 4), (4, 7), (6, 5), (6, 7)]
  let tally := fun a b => (edges.map fun (j, k) =>
    let rest := V.filter (fun z => z≠j && z≠k)
    let l := j::k::rest; let r := rest.reverse++[j, k]
    (if l.idxOf a<l.idxOf b then 1 else 0) + (if r.idxOf a<r.idxOf b then 1 else 0)).sum
  ((V.filter fun j => tally j i<tally i j).length,
   (V.filter fun j => i≠j && tally i j=tally j i).length)

/-- **An intermediate tie credit elects a name that loses under both endpoint rules.**
Give a majority win one point, a tie $t$ points and a loss zero, with $0≤t≤1$.
Candidate six alone wins for $t<1/3$, four alone for $1/3<t<2/3$, and two alone for
$t>2/3$. At each boundary both neighboring winners tie and nobody else wins. In
particular the intermediate winner cannot be obtained by resolving a tie at either
endpoint: both endpoint winners are strict on the same unchanged ballots.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes a voting
rule. The two switches and the intervening unique winner are proved here. -/
theorem switches (t : ℝ) (credit : t ∈ Set.Icc 0 1) :
    let score := fun i => ((record i).1 : ℝ) + (record i).2 * t
    ∀ i : Fin 8, (∀ j, score j ≤ score i) ↔
      (i=6 ∧ 3 * t ≤ 1) ∨ (i=4 ∧ 1 ≤ 3 * t ∧ 3 * t ≤ 2) ∨ (i=2 ∧ 2 ≤ 3 * t) := by
  intro score
  let R : Fin 8 → ℕ × ℕ := ![(2, 2), (2, 3), (1, 6), (3, 2), (3, 3), (1, 2), (4, 0), (2, 2)]
  have table : record=R := by funext i; fin_cases i <;> decide +kernel
  obtain ⟨lo, hi⟩ := credit
  intro i; constructor
  · intro h; have a := h 6; have b := h 4; have c := h 2
    fin_cases i <;> dsimp only [score] at a b c <;> rw [table] at a b c <;>
      norm_num [R] at a <;> norm_num [R] at b <;> norm_num [R] at c <;>
      norm_num <;> first | constructor <;> linarith | linarith
  · rintro (⟨rfl, h⟩|⟨rfl, h, k⟩|⟨rfl, h⟩) j <;> dsimp only [score] <;> rw [table] <;>
      fin_cases j <;> norm_num [R] <;> linarith

end MathlibExt.GameTheory.IntermediateTieCredit
