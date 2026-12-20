/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Fib.Basic
public import MathlibExt.Combinatorics.Enumerative.NColorCompositionAllowedRecurrence

/-!
# Fibonacci numbers from compositions with colors 3 and 4

Write `c n` for `ccoAllowed 3 n`. Adding `c (k + 3)` to both sides of the recurrence
`c (k + 5) = c (k + 4) + c (k + 2) + c (k + 1)` gives the Fibonacci recurrence for
`c (k + 3) + c (k + 1)`.
-/

set_option autoImplicit false

namespace MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

/-- **Fibonacci identity for n-color compositions with colors 3 and 4.** For a natural number
$m$, let $\operatorname{cco}_{3,4}(m)$ be the number of $n$-color compositions of $m$ in which
every part has color $3$ or $4$, and let $F_k$ be the Fibonacci numbers with $F_0 = 0$ and
$F_1 = 1$. Then for every natural number $n \ge 3$,
$\operatorname{cco}_{3,4}(n) + \operatorname{cco}_{3,4}(n-2) = F_{n-1}$.

Here the parts form an ordered list of positive integers summing to $m$, and the color of a
part cannot exceed its size.

Source: [Brian Hopkins and Hua Wang, *Allowing or Prohibiting Two Consecutive Colors in
n-Color Compositions* (Proposition 10)][hopkins2024allowing] (not read; unverified). -/
public theorem ccoAllowed_three_add (n : ℕ) (hn : 3 ≤ n) :
    ccoAllowed 3 n + ccoAllowed 3 (n - 2) = Nat.fib (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  change ccoAllowed 3 (k + 3) + ccoAllowed 3 (k + 1) = Nat.fib (k + 2)
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [ccoAllowed_eq_sum 3 3 (by decide) (by decide),
      ccoAllowed_eq_sum 3 1 (by decide) (by decide)]
    decide
  | one =>
    rw [ccoAllowed_eq_sum 3 4 (by decide) (by decide),
      ccoAllowed_eq_sum 3 2 (by decide) (by decide)]
    decide
  | more k ih₀ ih₁ =>
    have h : ccoAllowed 3 (k + 5) =
        ccoAllowed 3 (k + 4) + ccoAllowed 3 (k + 2) + ccoAllowed 3 (k + 1) := by
      apply Int.natCast_inj.mp
      rw [Nat.cast_add, Nat.cast_add]
      simp only [← ccoAllowedZ_natCast]
      rw [ccoAllowedZ_recurrence 3 (by decide) _ (by omega)]
      congr 3 <;> omega
    rw [Nat.fib_add_two, ← ih₀, ← ih₁, h]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    ac_rfl

end MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted
