/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA179537WeightedSumDivisibilityHolds

open MathlibExt.NumberTheory.OeisA179537Wanted

example : (3 : ℤ) ∣ ∑ k ∈ Finset.range 3, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k) :=
  weightedSumDivisibility_holds 3 (by decide)

example : (6 : ℤ) ∣ ∑ k ∈ Finset.range 6, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k) :=
  weightedSumDivisibility_holds 6 (by decide)

example : (8 : ℤ) ∣ ∑ k ∈ Finset.range 8, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k) :=
  weightedSumDivisibility_holds 8 (by decide)
