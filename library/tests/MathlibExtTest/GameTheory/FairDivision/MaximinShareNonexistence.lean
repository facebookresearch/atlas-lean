/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.MaximinShareNonexistence
import Mathlib.Tactic.NormNum

/-!
# Tests for the nonexistence of maximin share allocations

* The allocation giving the rows of the nine goods to the agents `0`, `1` and `2` gives agent `1`
  the value `26 + 4 + 9 = 39`, less than her maximin share `40`: both agents `1` and `2` value the
  third row most, as in the sanity check of Feige, Sapir and Tauber.
* Two agents valuing five goods always have an allocation giving both their maximin shares.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible.MaximinShareNonexistenceTests

/-- The rows to the agents `0`, `1` and `2`. -/
def rows : Fin 9 → Fin 3 := ![0, 0, 0, 1, 1, 1, 2, 2, 2]

theorem value_rows_one : value nineGoodsValuation rows 1 = 39 := by
  have hb : bundle rows 1 = {3, 4, 5} := by decide
  rw [value, hb, bundleValue]
  simp [nineGoodsValuation, nineGoodsValues]
  norm_num

example : value nineGoodsValuation rows 1 < maximinShare nineGoodsValuation 1 := by
  rw [maximinShare_allocation_not_exists_nineGoods.2.1 1, value_rows_one]
  norm_num

example : ∃ i, value nineGoodsValuation rows i ≤ 39 / 40 * maximinShare nineGoodsValuation i :=
  (maximinShare_allocation_not_exists_nineGoods.2.2.1 rows).imp fun _ h => h.2

example (w : Fin 2 → Fin 5 → ℝ) : ∃ A : Fin 5 → Fin 2, ∀ i, maximinShare w i ≤ value w A i :=
  (exists_maximinShare_allocation_of_shared_valuation w).2 (by simp)

end MathlibExt.GameTheory.FairDivision.Indivisible.MaximinShareNonexistenceTests
