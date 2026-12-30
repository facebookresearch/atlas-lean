/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclicNumberGapsCyclicNumbersMomentIsEquivalentMeanPow

/-!
# Moments of the cyclic numbers

The zeroth moment tends to one. The second moment is asymptotic to four thirds of
the squared mean.
-/

open MetaMathlibExt Asymptotics Filter

namespace MathlibExtTest.NumberTheory.CyclicNumberGapsCyclicNumbersMomentIsEquivalentMeanPow

example :
    IsEquivalent atTop
      (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n, (Nat.nth IsCyclicNumber (i - 1) : ℝ) ^ 0) / n)
      (fun _ => (1 : ℝ)) := by
  simpa only [pow_zero, Nat.cast_zero, add_zero, div_one, mul_one] using
    cyclicNumbers_moment_isEquivalent_mean_pow 0

example :
    let c : ℕ → ℝ := fun n => (Nat.nth IsCyclicNumber (n - 1) : ℝ)
    IsEquivalent atTop (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n, c i ^ 2) / n)
      (fun n => (4 : ℝ) / 3 * ((∑ i ∈ Finset.Icc 1 n, c i) / n) ^ 2) := by
  simpa only [Nat.cast_ofNat, show (2 : ℝ) ^ 2 = 4 by norm_num,
    show (1 : ℝ) + 2 = 3 by norm_num] using cyclicNumbers_moment_isEquivalent_mean_pow 2

end MathlibExtTest.NumberTheory.CyclicNumberGapsCyclicNumbersMomentIsEquivalentMeanPow
