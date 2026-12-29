/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OeisA93456
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for OEIS A093456

The first products agree with the OEIS. The product for block 3 divides the one for block 4, the
product for block 9 does not divide the one for block 10, and such failures have no last index.

Source: A. Murthy, OEIS A093456 (2004), <https://oeis.org/A093456>.
-/

namespace MathlibExtTest.NumberTheory.OeisA93456

open MathlibExt.NumberTheory.OeisA93456Wanted

example : triangularCompositeProduct 1 = 1 ∧ triangularCompositeProduct 2 = 1 ∧
    triangularCompositeProduct 3 = 24 ∧ triangularCompositeProduct 4 = 720 ∧
    triangularCompositeProduct 5 = 2520 ∧ triangularCompositeProduct 6 = 120960 := by
  decide +kernel

example : triangularCompositeProduct 3 ∣ triangularCompositeProduct 4 := by
  decide +kernel

/-- Block 9 is `37, …, 45` and contains `38 = 2 * 19`; block 10 is `46, …, 55`. -/
example : ¬ triangularCompositeProduct 9 ∣ triangularCompositeProduct 10 :=
  not_triangularCompositeProduct_dvd_succ (p := 19) (by norm_num) le_rfl (by decide) (by decide)

example (N : ℕ) : ∃ n > N, ¬ triangularCompositeProduct (n - 1) ∣ triangularCompositeProduct n := by
  by_contra! h
  exact finite_adjacent_composite_product_nondivisibility_refuted
    ((Set.finite_Iic N).subset fun n hn => not_lt.mp fun hlt => hn.2 (h n hlt))

end MathlibExtTest.NumberTheory.OeisA93456
