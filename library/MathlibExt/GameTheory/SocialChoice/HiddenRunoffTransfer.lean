/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # What can be lost when runoff ballots are summarized -/

@[expose] public section
namespace MathlibExt.GameTheory.HiddenRunoffTransfer

/-- **Weighted count of ballots having a given property.** Names are $A,B,C,D$ in order;
a rank vector lists their positions, starting with zero. Fixed blocs of sizes $3m,3m,4m$
rank them $BCAD,CBAD,DABC$. Start with another $2m$ ballots of order $ABCD$ and the same
number of reverse ballots. Replace $u$ such pairs with $ACBD$ and its reverse, so the
intended range is $0≤u≤2m$. The signed arithmetic for counts is only used in this range.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, treats voters'
rankings as input. The paired ballot rearrangement is defined here. -/
def count (m u : ℕ) (f : (Fin 4 → Fin 4) → ℤ) :=
  3 * (m:ℤ) * (f ![2, 0, 1, 3]+f ![2, 1, 0, 3]) + 4 * m * f ![1, 2, 3, 0]+
    (2 * m - u) * (f ![0, 1, 2, 3]+f ![3, 2, 1, 0]) + u * (f ![0, 2, 1, 3]+f ![3, 1, 2, 0])

/-- **Identical rank counts and majority margins need not identify the runoff winner.**
For positive $m$, throughout this family the count in every position and the tally for every
ordered
pair of names agree with their values at $u=0$. Moreover $B$ strictly beats every rival
head-to-head. Nevertheless after $A$ is eliminated the second elimination switches
from $C$ to $B$ as $u$ passes $m$, and those eliminations give different strict winners.
At $u=m$ the two are tied for last in that round. At either extreme there is no tie for
elimination or for the final win. Neither such a tie nor uncertainty about the Condorcet
winner explains the disagreement.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns aggregation;
the elimination procedure appears with Figure 13.7. The summary ambiguity is proved here. -/
theorem fiber (m u : ℕ) (size : 0 < m) (live : u ≤ 2 * m) :
    let rank := fun t (i j : Fin 4) => count m t fun r => if r i=j then 1 else 0
    let pair := fun t (i j : Fin 4) => count m t fun r => if r i<r j then 1 else 0
    let first := fun (S : List (Fin 4)) i => count m u fun r =>
      if i ∈ S ∧ ∀ j ∈ S, r i≤r j then 1 else 0
    let all := first [0, 1, 2, 3]; let mid := first [1, 2, 3]
    (∀ i j, rank u i j=rank 0 i j ∧ pair u i j=pair 0 i j) ∧
      (∀ i : Fin 4, i≠1 → pair u i 1<pair u 1 i) ∧
      (∀ i : Fin 4, i≠0 → all 0<all i) ∧ mid 1<mid 3 ∧ mid 2<mid 3 ∧
      (mid 2<mid 1 ↔ u<m) ∧ (mid 1=mid 2 ↔ u=m) ∧ (mid 1<mid 2 ↔ m<u) ∧
      first [1, 3] 3<first [1, 3] 1 ∧ first [2, 3] 3<first [2, 3] 2 := by
  intro rank pair first all mid
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [rank, pair, count] <;> omega
  · intro i ne; fin_cases i <;> first | exact (ne rfl).elim | norm_num [pair, count]; omega
  · intro i ne; fin_cases i <;> first | exact (ne rfl).elim | norm_num [all, first, count]; omega
  · norm_num [mid, first, count]; omega

end MathlibExt.GameTheory.HiddenRunoffTransfer
