/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoTriangularRepresentations

-- The two orders of 6+0 and the diagonal 3+3 all contribute.
example : (Nat.card {p : ℕ × ℕ // Nat.polygonalNumber 3 p.1 + Nat.polygonalNumber 3 p.2 = 6} : ℤ)
    = 3 := by rw [Nat.card_two_triangular_eq_divisor_difference]; decide +kernel

-- At zero there is exactly the pair (0,0).
example : (Nat.card {p : ℕ × ℕ // Nat.polygonalNumber 3 p.1 + Nat.polygonalNumber 3 p.2 = 0} : ℤ)
    = 1 := by rw [Nat.card_two_triangular_eq_divisor_difference]; decide +kernel
