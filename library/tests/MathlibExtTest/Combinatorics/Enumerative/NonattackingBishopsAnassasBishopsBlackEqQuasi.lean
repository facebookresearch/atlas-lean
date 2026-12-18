/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassasBishopsBlackEqQuasi

/-!
# Tests for the black-bishop quasi-polynomial

These tests evaluate the two parity constituents on nonempty boards with two bishops and
check an impossible bishop count.

## References

* Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
  Journal of Integer Sequences 28 (2025), Article 25.8.6, Theorem 10 (`jis-2025-25.8.6-thm-10`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.NonattackingBishopsAnassasBishopsBlackEqQuasi

open Finset MetaMathlibExt

example : (∑ d ∈ range 5, bishopColorQuasiCoeff 2 d 0 * (4 : ℂ) ^ d) = 14 := by
  have h : bishopsBlack 4 2 = 14 := by
    rw [bishopsBlack_eq_sum]
    decide
  simpa [h] using (bishopsBlack_eq_quasi 4 2).symm

example : (∑ d ∈ range 5, bishopColorQuasiCoeff 2 d 1 * (5 : ℂ) ^ d) = 38 := by
  have h : bishopsBlack 5 2 = 38 := by
    rw [bishopsBlack_eq_sum]
    decide
  simpa [h] using (bishopsBlack_eq_quasi 5 2).symm

example : (∑ d ∈ range 7, bishopColorQuasiCoeff 3 d 1 * (3 : ℂ) ^ d) = 0 := by
  have h : bishopsBlack 3 3 = 0 := by
    rw [bishopsBlack_eq_sum]
    decide
  simpa [h] using (bishopsBlack_eq_quasi 3 3).symm

end MathlibExtTest.Combinatorics.Enumerative.NonattackingBishopsAnassasBishopsBlackEqQuasi
