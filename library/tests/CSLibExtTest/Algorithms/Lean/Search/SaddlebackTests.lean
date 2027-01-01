/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Search.Saddleback
import Mathlib.Tactic

/-! # Tests for searching a matrix with sorted rows and columns

The $3 \times 3$ matrix with the rows $1, 2, 3$, then $2, 4, 6$, then $3, 6, 9$:

* saddleback search finds $6$ and reports that $5$ does not occur, with at most $5$ comparisons;
* $5$ comparisons is its worst case over the sorted $3 \times 3$ integer matrices, by the lower
  bound applied to saddleback search itself.

Every hypothesis of the theorems is proved for these examples. -/

namespace CSLibExtTest.Algorithms.Lean.Saddleback

open Cslib Cslib.Algorithms.Lean.Saddleback

-- the matrix with the rows `1, 2, 3`, then `2, 4, 6`, then `3, 6, 9`
private def M : Fin 3 → Fin 3 → ℤ := fun i j => (i + 1 : ℤ) * (j + 1)

private lemma M_row : ∀ i, Monotone (M i) := by
  intro i j j' h
  have : (j : ℤ) ≤ j' := by exact_mod_cast h
  simp only [M]; nlinarith [i.isLt]

private lemma M_col : ∀ j, Monotone fun i => M i j := by
  intro j i i' h
  have : (i : ℤ) ≤ i' := by exact_mod_cast h
  simp only [M]; nlinarith [j.isLt]

/-- Saddleback search finds $6$ with at most $5$ comparisons. -/
example : (saddleback 3 3).eval (oracle M 6) = true ∧
    (saddleback 3 3).countQueries (oracle M 6) ≤ 5 := by
  refine ⟨?_, (countQueries_saddleback M 6).1⟩
  rw [eval_saddleback M_row M_col]
  decide

/-- Saddleback search reports that $5$ does not occur, with at most $5$ comparisons. -/
example : (saddleback 3 3).eval (oracle M 5) = false ∧
    (saddleback 3 3).countQueries (oracle M 5) ≤ 5 := by
  refine ⟨?_, (countQueries_saddleback M 5).1⟩
  rw [eval_saddleback M_row M_col]
  decide

/-- On the sorted $3 \times 3$ integer matrices, the worst case of saddleback search is exactly
$5$ comparisons. -/
example : ∃ A : Fin 3 → Fin 3 → ℤ, (∀ i, Monotone (A i)) ∧ (∀ j, Monotone fun i => A i j) ∧
    ∃ x, (saddleback 3 3).countQueries (oracle A x) = 5 := by
  obtain ⟨A, hr, hc, x, hx⟩ := exists_le_countQueries (saddleback 3 3)
    fun A hr hc x => eval_saddleback hr hc x
  exact ⟨A, hr, hc, x, le_antisymm (countQueries_saddleback A x).1 hx⟩

end CSLibExtTest.Algorithms.Lean.Saddleback
