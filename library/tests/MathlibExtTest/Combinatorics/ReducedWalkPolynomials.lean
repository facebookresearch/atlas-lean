/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ReducedWalkPolynomials
import Mathlib.Tactic

/-! # Return counts on the triangle and the exceptional two-step subtraction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.5, Problem 4.4(1)–(2), p. 123, treats ordinary returns.
The examples separate ordinary, reduced and cyclically reduced walks; the positive-length
count matrices of the triangle have period three rather than the growth of ordinary powers. -/

open Matrix Finset MathlibExt.Combinatorics.ReducedWalk

private abbrev triangle := SimpleGraph.completeGraph (Fin 3)
private abbrev A := triangle.adjMatrix ℤ
private abbrev N (r : ℕ) := MathlibExt.Combinatorics.ReducedWalk.count triangle ℤ r
private lemma reg : triangle.IsRegularOfDegree 2 := by intro i; fin_cases i <;> decide +kernel

example : (A ^ 2) 0 0 = 2 ∧ N 2 0 0 = 0 ∧ (A ^ 2 - (1 : Matrix (Fin 3) (Fin 3) ℤ)) 0 0 = 1 := by
  decide +kernel

example : accepts triangle 0 2 none 0 ![1, 0] = false ∧
    accepts triangle 0 3 none 0 ![1, 2, 0] = true ∧ N 3 0 0 = 2 := by decide +kernel

private lemma small : N 1 = A ∧ N 2 = A ∧ N 3 = 2 • (1 : Matrix _ _ ℤ) := by
  decide +kernel

private lemma recurrence (n : ℕ) : N (n + 3) = A * N (n + 2) - N (n + 1) := by
  simpa using (regular triangle ℤ reg).2 n

-- For every positive length adding a complete turn around the triangle preserves the counts.
example (n : ℕ) : N (n + 4) = N (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · rw [recurrence 1, small.2.2, small.2.1, small.1]; decide +kernel
    · rw [recurrence 2, ih 0 (by decide), small.1, small.2.2, small.2.1]
      decide +kernel
    · rw [recurrence (n + 3), ih (n + 1) (by omega), ih n (by omega), ← recurrence n]

example (u : Fin 3) (n : ℕ) : ∑ v, N (n + 1) u v = 2 := by
  simpa using row_sum triangle ℤ reg n u

-- The seam is not tested: the first and last traversed edges may be reverses of each other.
example : accepts (SimpleGraph.completeGraph (Fin 4)) 0 5 none 0 ![1, 2, 3, 1, 0] := by
  decide +kernel

example : (poly ℤ 2 0).eval (-1) = 1 ∧ (poly ℤ 2 2).eval (-1) = -1 ∧
    (poly ℤ 2 3).eval (-1) = 2 := by norm_num [poly]
