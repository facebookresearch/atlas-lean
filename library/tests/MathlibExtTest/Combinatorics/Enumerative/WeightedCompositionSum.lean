/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WeightedCompositionSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for weighted sums over compositions

The first values follow from the empty composition and the split by the first part. Unit weights
count compositions, and weights equal to one on parts `1` and `2` and zero elsewhere satisfy
the recurrence with `a = b = 0`, which is then the Fibonacci recurrence.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.WeightedCompositionSum

open MetaMathlibExt.WeightedComposition

-- The only composition of `1` is `(1)`.
example (w : ℕ → ℤ) : compositionSum w 1 = w 1 := by
  rw [compositionSum_succ]
  simp [compositionSum_zero]

-- The compositions of `2` are `(2)` and `(1, 1)`.
example (w : ℕ → ℤ) : compositionSum w 2 = w 2 + w 1 ^ 2 := by
  have h1 : compositionSum w 1 = w 1 := by
    rw [compositionSum_succ]
    simp [compositionSum_zero]
  rw [compositionSum_succ]
  simp [Finset.sum_range_succ, compositionSum_zero, h1]
  ring

-- Unit weights count compositions: from the recurrence with `a = 1` and `b = 0`, there are
-- `8` compositions of `4`.
example : compositionSum (fun _ => (1 : ℤ)) 4 = 8 := by
  have h1 : compositionSum (fun _ => (1 : ℤ)) 1 = 1 := by
    rw [compositionSum_succ]
    simp [compositionSum_zero]
  have h2 : compositionSum (fun _ => (1 : ℤ)) 2 = 2 := by
    rw [compositionSum_succ]
    simp [Finset.sum_range_succ, compositionSum_zero, h1]
  have hrec (k : ℕ) := compositionSum_recurrence (fun _ => (1 : ℤ)) 1 0
    (fun _ _ => by ring) k
  have h3 := hrec 0
  have h4 := hrec 1
  norm_num at h3 h4
  rw [h4, h3, h2]
  norm_num

-- Weights `1` on the parts `1` and `2` and `0` on larger parts satisfy the hypothesis with
-- `a = b = 0`; the sums, which count the compositions into ones and twos, then satisfy the
-- Fibonacci recurrence.
example (k : ℕ) :
    compositionSum (fun j => if j = 1 ∨ j = 2 then (1 : ℤ) else 0) (k + 3) =
      compositionSum (fun j => if j = 1 ∨ j = 2 then (1 : ℤ) else 0) (k + 2) +
        compositionSum (fun j => if j = 1 ∨ j = 2 then (1 : ℤ) else 0) (k + 1) := by
  have h := compositionSum_recurrence
    (fun j => if j = 1 ∨ j = 2 then (1 : ℤ) else 0) 0 0
    (fun j hj => by
      simp
      omega) k
  simpa using h

-- The product over the list of parts is the product over the parts' positions.
example (w : ℕ → ℚ) (n : ℕ) :
    compositionSum w n = ∑ c : Composition n, ∏ i : Fin c.length, w (c.blocksFun i) :=
  Finset.sum_congr rfl fun c _ => by simpa using prod_map_mul_pow w 1 c

end MathlibExtTest.Combinatorics.Enumerative.WeightedCompositionSum
