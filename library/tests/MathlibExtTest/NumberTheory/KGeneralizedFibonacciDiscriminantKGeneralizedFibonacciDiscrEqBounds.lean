/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KGeneralizedFibonacciDiscriminantKGeneralizedFibonacciDiscrEqBounds

namespace MathlibExtTest.NumberTheory
namespace KGeneralizedFibonacciDiscriminantKGeneralizedFibonacciDiscrEqBounds

open MetaMathlibExt

variable (k : ℕ) (F : ℤ → ℤ)
variable (hzero : ∀ t : ℤ, 2 - (k : ℤ) ≤ t → t < 1 → F t = 0) (hone : F 1 = 1)
variable (hrec : ∀ t : ℤ, 1 < t → F t = ∑ i ∈ Finset.range k, F (t - 1 - (i : ℤ)))

example (hk : 2 * 10 ^ 16 ≤ k) (n : ℕ) :
    F n * ((k : ℤ) - 1) ^ 2 ≠ 2 ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1) := by
  intro h
  have hk₀ : 100 < k := by omega
  exact (not_lt_of_ge hk) (kGeneralizedFibonacci_discr_eq_bounds k hk₀ F hzero hone hrec n h).1

example (hk : 100 < k) (n : ℕ) (hn : 15 * 10 ^ 17 ≤ n) :
    F n * ((k : ℤ) - 1) ^ 2 ≠ 2 ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1) := by
  intro h
  have hb := (kGeneralizedFibonacci_discr_eq_bounds k hk F hzero hone hrec n h).2
  omega

end KGeneralizedFibonacciDiscriminantKGeneralizedFibonacciDiscrEqBounds
end MathlibExtTest.NumberTheory
