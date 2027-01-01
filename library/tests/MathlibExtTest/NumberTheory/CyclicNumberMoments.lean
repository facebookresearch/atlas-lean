/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclicNumberMoments

open Asymptotics Filter MetaMathlibExt

-- The zeroth moment is asymptotic to one, whichever moment it is compared with.
example (j : ℕ) (hj : 1 ≤ j) :
    let c : ℕ → ℝ := fun n ↦ Nat.nth IsCyclicNumber (n - 1)
    (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, c i ^ 0) / n) ~[atTop] fun _ ↦ (1 : ℝ) := by
  simpa using cyclicNumbers_moment_isEquivalent_moment_rpow j 0 hj

-- The exponent `k / j` need not be an integer: the mean in terms of the second moment.
example :
    let c : ℕ → ℝ := fun n ↦ Nat.nth IsCyclicNumber (n - 1)
    (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, c i) / n) ~[atTop]
      fun n ↦ √3 / 2 * √((∑ i ∈ Finset.Icc 1 n, c i ^ 2) / n) := by
  have h := cyclicNumbers_moment_isEquivalent_moment_rpow 2 1 one_le_two
  norm_num at h
  simpa [Real.sqrt_eq_rpow] using h
