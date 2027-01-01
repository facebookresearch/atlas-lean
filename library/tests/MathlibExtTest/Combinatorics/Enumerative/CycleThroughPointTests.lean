/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CycleThroughPoint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for the cycle through a given point of a random permutation

* Of the $6$ permutations of $3$ points, $2$ fix the point $0$, $2$ put it in a cycle of length $2$
  and $2$ in a cycle of length $3$.
* For $10$ points the mean length of the cycle through a given point is $11/2$.
* For $10$ points the expected number of points in cycles of length $7$ is $1$.

The examples have no hypothesis.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.CycleThroughPoint

open Equiv Finset Function MathlibExt.Combinatorics.Enumerative.CycleThroughPoint

/-- Of the $6$ permutations of $3$ points, $2$ fix the point $0$, $2$ put it in a cycle of length
$2$ and $2$ in a cycle of length $3$. -/
example : (#{σ : Perm (Fin 3) | minimalPeriod σ 0 = 1} : ℝ) = 2 ∧
    (#{σ : Perm (Fin 3) | minimalPeriod σ 0 = 2} : ℝ) = 2 ∧
    (#{σ : Perm (Fin 3) | minimalPeriod σ 0 = 3} : ℝ) = 2 := by
  have h : ∀ k, 1 ≤ k → k ≤ 3 → (#{σ : Perm (Fin 3) | minimalPeriod σ 0 = k} : ℝ) = 2 := by
    intro k hk hk3
    have := card_minimalPeriod_eq_div (0 : Fin 3) hk hk3
    rw [div_eq_div_iff (by positivity) (by norm_num)] at this
    norm_num [Nat.factorial] at this
    linarith
  exact ⟨h 1 le_rfl (by norm_num), h 2 (by norm_num) (by norm_num), h 3 (by norm_num) le_rfl⟩

/-- For $10$ points the mean length of the cycle through a given point is $11/2$. -/
example : (∑ σ : Perm (Fin 10), (minimalPeriod σ 0 : ℝ)) / (10 : ℕ).factorial = 11 / 2 := by
  rw [sum_minimalPeriod_div (by norm_num)]
  norm_num

/-- For $10$ points the expected number of points in cycles of length $7$ is $1$. -/
example : (∑ σ : Perm (Fin 10), (#{y | minimalPeriod σ y = 7} : ℝ)) / (10 : ℕ).factorial = 1 :=
  sum_card_minimalPeriod_eq_div (by norm_num) (by norm_num)

end MathlibExtTest.Combinatorics.Enumerative.CycleThroughPoint
