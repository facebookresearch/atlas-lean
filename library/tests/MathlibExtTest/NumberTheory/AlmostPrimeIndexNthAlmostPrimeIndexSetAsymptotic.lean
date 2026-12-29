/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AlmostPrimeIndexNthAlmostPrimeIndexSetAsymptotic

/-!
# One and two levels of almost prime indexing
-/

open Filter Asymptotics MetaMathlibExt Real

example :
    (fun n : ℕ => (Nat.nth (· ∈ almostPrimeIndexSet 1 []) (n - 1) : ℝ) - n * log n)
      =O[atTop] fun n : ℕ => n * log n / log (log n) := by
  simpa using nth_almostPrimeIndexSet_asymptotic (k := 1) (ks := []) (by simp)

example :
    (fun n : ℕ => (Nat.nth (· ∈ almostPrimeIndexSet 3 [1]) (n - 1) : ℝ) -
      n * log n ^ 2 * (2 / log (log n) ^ 2))
      =O[atTop] fun n : ℕ => n * log n ^ 2 * (2 / log (log n) ^ 2) / log (log n) := by
  have h := nth_almostPrimeIndexSet_asymptotic (k := 3) (ks := [1]) (by simp)
  norm_num [Nat.factorial] at h
  exact h
