/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.Strips.ChineseRings
import Mathlib.Tactic.NormNum

/-!
# Tests for the Chinese rings as a STRIPS task

The examples check that the task with $3$ rings has $6$ operators, that putting ring $2$ on is
applicable when only ring $1$ is on and not applicable when only rings $0$ and $1$ are on, evaluate
the Gray rank of the state where only ring $1$ of $3$ is on ($3$) and of the full state ($5$),
compute the least number of moves from all on to all off for $9$ rings ($341$) and for no ring
($0$), and give the least length $|5 - 3| = 2$ of the plans from all on to the state where only ring
$1$ is on, for $3$ rings. No example assumes a hypothesis.
-/

namespace CSLibExtTest.Planning.Strips.ChineseRings

open Cslib.Planning.Strips Cslib.Planning.Strips.ChineseRings

/-- The task with $3$ rings has $6$ operators. -/
example : (chineseRings 3).ops.length = 6 := by
  decide

/-- With $3$ rings, ring $2$ can be put on when only ring $1$ is on, and not when only rings $0$
and $1$ are on. -/
example : (ringOp (2 : Fin 3) true).applicable {1} ∧
    ¬ (ringOp (2 : Fin 3) true).applicable {0, 1} := by
  unfold Operator.applicable
  decide

/-- With $3$ rings, the Gray rank of the state where only ring $1$ is on is $3$, and that of the
state with every ring on is $5$. -/
example : grayRank ({1} : Finset (Fin 3)) = 3 ∧ grayRank (Finset.univ : Finset (Fin 3)) = 5 := by
  decide

/-- For $9$ rings, every plan from all rings on to all rings off has at least $341$ moves, and some
plan has exactly $341$ moves. -/
example : (∀ plan t, (chineseRings 9).IsGoalState t →
      (chineseRings 9).Executes (chineseRings 9).init plan t → 341 ≤ plan.length) ∧
    ∃ plan t, (chineseRings 9).IsGoalState t ∧
      (chineseRings 9).Executes (chineseRings 9).init plan t ∧ plan.length = 341 :=
  chineseRings_all_off 9

/-- With no ring, the shortest plans from all rings on to all rings off have $0$ moves. -/
example : (∀ plan t, (chineseRings 0).IsGoalState t →
      (chineseRings 0).Executes (chineseRings 0).init plan t → 0 ≤ plan.length) ∧
    ∃ plan t, (chineseRings 0).IsGoalState t ∧
      (chineseRings 0).Executes (chineseRings 0).init plan t ∧ plan.length = 0 :=
  chineseRings_all_off 0

/-- With $3$ rings, the shortest plans from all rings on to the state where only ring $1$ is on
have $2$ moves. -/
example : (∀ plan, (chineseRings 3).Executes Finset.univ plan {1} → 2 ≤ plan.length) ∧
    ∃ plan, (chineseRings 3).Executes Finset.univ plan {1} ∧ plan.length = 2 := by
  obtain ⟨h1, h2⟩ := chineseRings_plans 3 Finset.univ {1}
  have hr : ((grayRank (Finset.univ : Finset (Fin 3)) : ℤ) - grayRank ({1} : Finset (Fin 3))).natAbs
      = 2 := by
    rw [show grayRank (Finset.univ : Finset (Fin 3)) = 5 by decide,
      show grayRank ({1} : Finset (Fin 3)) = 3 by decide]
    rfl
  rw [hr] at h1 h2
  exact ⟨h1, h2⟩

end CSLibExtTest.Planning.Strips.ChineseRings
