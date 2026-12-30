/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.PrimePrimeCounting

/-! # Tests for the asymptotic `π(π(x)) ~ x / (log x)²` of the iterated prime-counting function -/

namespace MathlibExtTest.NumberTheory.PrimeCounting.PrimePrimeCounting

open Filter Topology

-- The statement, in the form of the first part of the wanted statement on this page.
example : Asymptotics.IsEquivalent Filter.atTop
    (fun x : ℝ => (Nat.primeCounting (Nat.primeCounting ⌊x⌋₊) : ℝ))
    (fun x : ℝ => x / ((Real.log x) ^ 2)) :=
  MetaMathlibExt.primeCounting_primeCounting_isEquivalent

-- The function counted: there are four primes up to `10`, and two primes up to `4`.
example : Nat.primeCounting (Nat.primeCounting ⌊(10 : ℝ)⌋₊) = 2 := by
  rw [show ⌊(10 : ℝ)⌋₊ = 10 by norm_num]
  decide

-- The ratio of `π(π(x))` to `x / (log x)²` tends to `1`.
example : Tendsto (fun x : ℝ => (Nat.primeCounting (Nat.primeCounting ⌊x⌋₊) : ℝ) /
    (x / Real.log x ^ 2)) atTop (𝓝 1) := by
  have hz : ∀ᶠ x : ℝ in atTop, x / Real.log x ^ 2 ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (div_pos (by linarith) (pow_pos (Real.log_pos hx) 2)).ne'
  exact (Asymptotics.isEquivalent_iff_tendsto_one hz).mp
    MetaMathlibExt.primeCounting_primeCounting_isEquivalent

-- In particular `π(π(x)) = O(x / (log x)²)`.
example : Asymptotics.IsBigO Filter.atTop
    (fun x : ℝ => (Nat.primeCounting (Nat.primeCounting ⌊x⌋₊) : ℝ))
    (fun x : ℝ => x / (Real.log x) ^ 2) :=
  MetaMathlibExt.primeCounting_primeCounting_isEquivalent.isBigO

end MathlibExtTest.NumberTheory.PrimeCounting.PrimePrimeCounting
