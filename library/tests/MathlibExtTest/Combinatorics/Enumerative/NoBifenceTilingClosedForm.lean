/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.NoBifenceTilingClosedForm

namespace MetaMathlibExt

open Finset

-- Counting by enumeration (all weights `1`): the boards of sizes `0` to `5` have
-- `1, 1, 3, 6, 13, 28` tilings with no bifence.
example : (List.range 6).map (noBifenceTilingSum (1 : ℕ) 1) = [1, 1, 3, 6, 13, 28] := by decide

-- The closed formula gives the same count at `n = 5`, where its last term
-- `binom(4, 3)`, with `i = ⌊10/3⌋ = 3`, is nonzero.
example : noBifenceTilingSum (1 : ℚ) 1 5 = 28 := by
  rw [noBifenceTilingSum_eq_sum_choose one_ne_zero one_ne_zero]
  norm_num [sum_range_succ, Nat.choose]

-- Weighted enumeration with the distinct weights `a = 3`, `b = 5` over `ℕ`. The three-cell board
-- has the empty tiling, four tilings with one fence and the tiling `{0, 3}`, of total weight
-- `a⁴b² + 4a³b + a² = 2574`; the four-cell board gives `(ab)⁴ + 6(ab)³ + 6(ab)² = 72225`.
example : noBifenceTilingSum (3 : ℕ) 5 3 = 2574 := by decide
example : noBifenceTilingSum (3 : ℕ) 5 4 = 72225 := by decide

-- For nonzero `a` and `b` in any field, the closed formula gives those weight polynomials; on the
-- odd board the factor `a / b` turns `(ab)³ + 4(ab)² + ab` into `a⁴b² + 4a³b + a²`.
example {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    noBifenceTilingSum a b 3 = a ^ 4 * b ^ 2 + 4 * a ^ 3 * b + a ^ 2 := by
  rw [noBifenceTilingSum_eq_sum_choose ha hb]
  simp [sum_range_succ]
  field_simp

example {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    noBifenceTilingSum a b 4 = (a * b) ^ 4 + 6 * (a * b) ^ 3 + 6 * (a * b) ^ 2 := by
  rw [noBifenceTilingSum_eq_sum_choose ha hb]
  simp [sum_range_succ, Nat.choose]

end MetaMathlibExt
