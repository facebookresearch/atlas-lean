/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.UnitSumFreeMaxSize

/-!
# Tests of the asymptotic for largest unit-sum-free subsets (Erdős Problem 300)

The statement is proved under its name. In a small case, `{2, 3}` has no subset with reciprocal
sum `1`, while `{2, 3, 6}` has one, since `1/2 + 1/3 + 1/6 = 1`.
-/

namespace MathlibExtTest.NumberTheory.UnitSumFreeMaxSize

open MathlibExt.NumberTheory.UnitSumFreeMaxSizeErdosProblem300Wanted

/-- The statement is proved and available under its name. -/
example : maxUnitSumFreeSizeAsymptotic :=
  maxUnitSumFreeSizeAsymptotic_holds

/-- `{2, 3}` is unit-sum-free. -/
example : ∀ S ⊆ ({2, 3} : Finset ℕ), ∑ n ∈ S, (1 : ℚ) / n ≠ 1 := by
  decide +kernel

/-- `{2, 3, 6}` is not unit-sum-free: `1/2 + 1/3 + 1/6 = 1`. -/
example : ∃ S ⊆ ({2, 3, 6} : Finset ℕ), ∑ n ∈ S, (1 : ℚ) / n = 1 :=
  ⟨{2, 3, 6}, subset_rfl, by decide +kernel⟩

end MathlibExtTest.NumberTheory.UnitSumFreeMaxSize
