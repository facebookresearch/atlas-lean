/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.FinRange
import Mathlib.Tactic

/-! # Strict disagreement between strongest paths and locked pairs -/

@[expose] public section
namespace MathlibExt.GameTheory.BeatpathLockSeparation

/-- **Winning margins of a ranked electorate.** For each ordered pair, list its two
names first and the remaining names in increasing order; a second ballot lists the
remaining names in reverse order followed by the pair. Use both ballots for each of
$21,01,32,02,13,30$ with respective multiplicities $6,5,4,3,2,1$. The margin for $i$
over $j$ is the positive part of its supporting vote count minus the reverse count:
the natural subtraction truncates at zero. All ballots are complete strict orders.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes profile
aggregation. The ballots and pairwise margin experiment are defined here. -/
def victory (i j : Fin 4) : ℕ :=
  let rows : List (Fin 4 × Fin 4 × ℕ) :=
    [(2, 1, 6), (0, 1, 5), (3, 2, 4), (0, 2, 3), (1, 3, 2), (3, 0, 1)]
  let votes := fun a b : Fin 4 => (rows.map fun (x, y, n) =>
    let rest := (List.finRange 4).filter fun z => z≠x && z≠y
    let first := x::y::rest; let second := rest.reverse++[x, y]
    n * ((if first.idxOf a<first.idxOf b then 1 else 0)+
       (if second.idxOf a<second.idxOf b then 1 else 0))).sum
  votes i j - votes j i

/-- **The two unique winners disagree without any equal victory margins.** Strongest
paths compare the greatest bottleneck margins in the two directions, admitting every
intermediate candidate. Ranked pairs instead scans the strict descending list of
victories, locking an edge unless it would close a directed cycle. A candidate with no
locked incoming edge wins. Zero alone wins the path comparisons, while three alone
wins the locking rule. The margin of three over zero is two votes, strictly smaller
than every other positive margin. In the opposite direction, zero has a bottleneck
path of strength four to three; that indirect comparison is not a locked path.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns voting
rules on rankings. The strict separation of these two rules is proved here. -/
theorem separation :
    let V := List.finRange 4
    let paths := fun (g : Fin 4 → Fin 4 → ℕ) => V.foldl (fun f k i j =>
      max (f i j) (min (f i k) (f k j))) g
    let edges : List (Fin 4 × Fin 4) := [(2, 1), (0, 1), (3, 2), (0, 2), (1, 3), (3, 0)]
    let adj := fun (m : ℕ) (i j : Fin 4) => if m.testBit (4 * i.val + j.val) then 1 else 0
    let locked := edges.foldl (fun m (i, j) =>
      if paths (adj m) j i=0 then m + 2 ^ (4 * i.val + j.val) else m) 0
    (∀ i j, victory i j>0 ↔ (i, j) ∈ edges) ∧
      edges.Pairwise (fun e f => victory f.1 f.2 < victory e.1 e.2) ∧
      (∀ i : Fin 4, (∀ j, paths victory j i ≤ paths victory i j) ↔ i=0) ∧
      (∀ i : Fin 4, (∀ j, adj locked j i=0) ↔ i=3) ∧
      victory 3 0=2 ∧ paths victory 0 3=4 ∧ paths (adj locked) 0 3=0 := by
  intro V paths edges adj locked
  let m : Fin 4 → Fin 4 → ℕ := ![![0, 10, 6, 0],![0, 0, 0, 4],![0, 12, 0, 0],![2, 0, 8, 0]]
  have table : victory=m := by funext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  rw [table]; dsimp only [V, paths, edges, adj, locked, m]; decide +kernel

end MathlibExt.GameTheory.BeatpathLockSeparation
