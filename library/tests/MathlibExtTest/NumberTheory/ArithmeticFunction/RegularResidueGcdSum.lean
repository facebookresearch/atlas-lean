/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.RegularResidueGcdSum

open scoped Classical in
example : (∑ a ∈ (Finset.range 4).filter (fun a : ℕ => ∃ x : ℤ, (a : ℤ)^2 * x ≡ a [ZMOD 4]),
    Nat.gcd 4 a) = 6 := by
  apply (Nat.sum_gcd_regular_residues (n := 4) (hn := by decide)).trans
  decide

open scoped Classical in
example : (∑ a ∈ (Finset.range 0).filter (fun a : ℕ => ∃ x : ℤ, (a : ℤ)^2 * x ≡ a [ZMOD 0]),
    Nat.gcd 0 a) = 0 :=
  (Nat.sum_gcd_regular_residues_eq_sum_unitaryDivisors (n := 0)).trans (by simp)

#print axioms Nat.sum_gcd_regular_residues
#print axioms Nat.sum_gcd_regular_residues_eq_sum_unitaryDivisors
