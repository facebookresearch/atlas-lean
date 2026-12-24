/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SumsOfCyclicNumbers

open Asymptotics Filter MetaMathlibExt

-- The mean estimate uses one-based indexing of cyclic numbers.
example :
    let c : ℕ → ℝ := fun n ↦ Nat.nth IsCyclicNumber (n - 1)
    (fun n : ℕ ↦ ∑ i ∈ Finset.Icc 1 n, c i) ~[atTop] (fun n : ℕ ↦ n * c n / 2) := by
  simpa [one_add_one_eq_two] using (sum_pow_cyclicNumbers_isEquivalent 1 le_rfl).1

-- Compose all three real-cutoff comparisons for the second moment.
open Classical in
example :
    let γ := Real.eulerMascheroniConstant
    let L := fun x : ℝ ↦ Real.log (Real.log (Real.log x))
    (fun x : ℝ ↦ ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsCyclicNumber, (m : ℝ) ^ 2) ~[atTop]
      (fun x ↦ x ^ 3 / (3 * Real.exp γ * L x) * (1 - γ / L x)) := by
  obtain ⟨_, _, hsum, hlast, hcount⟩ := sum_pow_cyclicNumbers_isEquivalent 2 (by decide)
  convert (hsum.trans hlast).trans hcount using 1; norm_num
