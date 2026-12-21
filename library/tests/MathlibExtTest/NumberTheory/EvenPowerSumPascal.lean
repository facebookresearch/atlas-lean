/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPowerSumPascal

open MetaMathlibExt Finset

example (a : ℕ) :
    2 * (∑ j ∈ (range 4).filter Even, ((4 : ℕ).choose j : ℤ) * ∑ i ∈ range a, ((i:ℤ)+1)^j) =
      ((a:ℤ)+1)^4 - (a:ℤ)^4 - 1 := symmetric_pascal_even_power_sum a 4 (by decide) (by decide)
