/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.CSP.NQueens
import Mathlib.Tactic

/-! # Tests for placing n queens that do not attack each other

* the placements for $n = 6$ and $n = 8$, column by column;
* the placements for $n = 4, 8, 9, 14$, checked square by square by `decide`, independently of
  `column_spec`;
* $8$ queens exist, and $3$ queens on the $3 \times 3$ board do not.

Every hypothesis of the theorems is proved for these examples. -/

namespace CSLibExtTest.Algorithms.Lean.NQueens

open Cslib.Algorithms.Lean.NQueens MetaMathlibExt.Complexity.NPComplete.NQueensCompletion

/-- For $n = 6$ the queens of the rows $0$ to $5$ stand in the columns $1, 3, 5, 0, 2, 4$. -/
example : (List.range 6).map (column 6) = [1, 3, 5, 0, 2, 4] := by decide

/-- For $n = 8$ the queens of the rows $0$ to $7$ stand in the columns $3, 5, 7, 1, 6, 0, 2, 4$. -/
example : (List.range 8).map (column 8) = [3, 5, 7, 1, 6, 0, 2, 4] := by decide

/-- For $n = 4, 8, 9, 14$, no two queens of the placement attack each other. -/
example : ∀ n ∈ [4, 8, 9, 14], ∀ r < n, ∀ r' < n, r ≠ r' →
    ¬ Attacks (column n r, r) (column n r', r') := by
  unfold Attacks; decide

/-- $8$ queens, no two attacking each other, exist on the $8 \times 8$ board. -/
example : ∃ S : Finset (ℕ × ℕ), S.card = 8 ∧ (∀ q ∈ S, q.1 < 8 ∧ q.2 < 8) ∧
    ∀ q ∈ S, ∀ q' ∈ S, ¬ Attacks q q' :=
  (exists_iff 8).2 ⟨by norm_num, by norm_num⟩

/-- $3$ queens, no two attacking each other, do not exist on the $3 \times 3$ board. -/
example : ¬ ∃ S : Finset (ℕ × ℕ), S.card = 3 ∧ (∀ q ∈ S, q.1 < 3 ∧ q.2 < 3) ∧
    ∀ q ∈ S, ∀ q' ∈ S, ¬ Attacks q q' :=
  fun h => ((exists_iff 3).1 h).2 rfl

end CSLibExtTest.Algorithms.Lean.NQueens
