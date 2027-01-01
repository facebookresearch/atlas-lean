/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Search.HeavyCoin
import Mathlib.Tactic

/-! # Tests for finding the heavier coin with a balance

* $\lceil \log_3 n \rceil$ is $3$ for $12$ and $27$ coins and $4$ for $28$ coins;
* among $12$ coins, ternary search finds the heavier coin, with at most $3$ weighings for every
  position, and its worst case is exactly $3$ weighings, by the lower bound applied to ternary
  search itself.

Every hypothesis of the theorems is proved for these examples. -/

namespace CSLibExtTest.Algorithms.Lean.HeavyCoin

open Cslib Cslib.Algorithms.Lean.HeavyCoin

/-- $\lceil \log_3 n \rceil$ is $3$ for $12$ and $27$ coins and $4$ for $28$ coins. -/
example : Nat.clog 3 12 = 3 ∧ Nat.clog 3 27 = 3 ∧ Nat.clog 3 28 = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Among $12$ coins, ternary search finds the heavier coin $7$ with at most $3$ weighings. -/
example : (find 12).eval (oracle 1 7) = 7 ∧ (find 12).countQueries (oracle 1 7) ≤ 3 := by
  refine ⟨eval_find one_pos 7, ?_⟩
  have h := countQueries_find (n := 12) 1 7
  have h3 : Nat.clog 3 12 = 3 := by decide
  omega

/-- Among $12$ coins, the worst case of ternary search is exactly $3$ weighings. -/
example : ∃ c : Fin 12, (find 12).countQueries (oracle 1 c) = 3 := by
  obtain ⟨c, hc⟩ := exists_le_countQueries (by norm_num) (find 12)
    fun c => eval_find (δ := 1) one_pos c
  have h3 : Nat.clog 3 12 = 3 := by decide
  exact ⟨c, le_antisymm (h3 ▸ countQueries_find 1 c) (h3 ▸ hc)⟩

end CSLibExtTest.Algorithms.Lean.HeavyCoin
