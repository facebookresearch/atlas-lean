/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GeneratorsGrowthRate

/-!
# Tests for the growth rate of a generating family

* The growth rate is the limit superior of the `n`-th roots of the ball sizes.
-/

namespace GeneratorsGrowthRateTest

open MathlibExt.GroupTheory.JustInfiniteIntermediateGrowthBranchKourovka15Problem17Wanted

example {G : Type*} [Group G] {k : ℕ} (P : Group.Generators G (Fin k)) :
    growthRate P = Filter.limsup
      (fun n : ℕ => (Nat.card {g : G // P.wordLength g ≤ n} : ℝ) ^ ((1 : ℝ) / n)) Filter.atTop :=
  rfl

end GeneratorsGrowthRateTest
