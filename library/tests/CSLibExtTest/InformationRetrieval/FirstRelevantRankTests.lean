/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationRetrieval.FirstRelevantRank
import Mathlib.Tactic.NormNum

/-!
# Tests for the first relevant document in a random ranking

* In a shuffled deck of $52$ cards with $4$ aces, the first ace comes at the position $53/5$ on
  average.
* With all $N$ documents relevant, the first relevant document is at the rank $1$ on average.
* With one relevant document, a random ranking has the mean reciprocal rank $3/4$ for $N = 2$ and
  $7381/25200$ for $N = 10$.

The examples have no hypothesis.
-/

namespace CSLibExtTest.InformationRetrieval.FirstRelevantRank

open Finset Cslib.InformationRetrieval
open scoped BigOperators

/-- In a shuffled deck of $52$ cards with $4$ aces, the first ace comes at the position $53/5$ on
average. -/
example : 𝔼 π : Equiv.Perm (Fin 52), (firstRelevantRank (fun d : Fin 52 => d < 4) π : ℝ) =
    53 / 5 := by
  have h : #({d | d < 4} : Finset (Fin 52)) = 4 := by decide
  rw [expect_firstRelevantRank, h]
  norm_num

/-- With all $N$ documents relevant, the first relevant document is at the rank $1$ on average. -/
example {N : ℕ} :
    𝔼 π : Equiv.Perm (Fin N), (firstRelevantRank (fun _ : Fin N => True) π : ℝ) = 1 := by
  have h : #({d | True} : Finset (Fin N)) = N := by simp
  rw [expect_firstRelevantRank, h]
  exact div_self (by positivity)

/-- With one relevant document, a random ranking of $2$ documents has the mean reciprocal rank
$3/4$, and a random ranking of $10$ documents has the mean reciprocal rank $7381/25200$. -/
example : 𝔼 π : Equiv.Perm (Fin 2), 1 / (firstRelevantRank (· = (0 : Fin 2)) π : ℝ) = 3 / 4 ∧
    𝔼 π : Equiv.Perm (Fin 10), 1 / (firstRelevantRank (· = (0 : Fin 10)) π : ℝ) =
      7381 / 25200 := by
  rw [expect_inv_firstRelevantRank, expect_inv_firstRelevantRank]
  constructor <;> norm_num [harmonic, Finset.sum_range_succ]

end CSLibExtTest.InformationRetrieval.FirstRelevantRank
