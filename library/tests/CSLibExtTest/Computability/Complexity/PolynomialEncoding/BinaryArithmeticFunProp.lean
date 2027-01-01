/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmeticFunProp

/-! Tests for binary arithmetic in polynomial time. -/

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

-- Arithmetic and comparisons on binary numbers.
example : IsPolyTime fun q : ℕ × ℕ => (q.1 + q.2) * q.1 ^ 3 - 1 := by fun_prop

example : IsPolyTime fun q : ℕ × ℕ => decide (q.1 < q.2) || decide (q.1 = q.2 + 1) := by
  fun_prop

example : IsPolyTime fun q : ℕ × ℕ => Nat.pair q.1 q.2 := by fun_prop

-- Lengths and indexing with binary results and indices.
example : IsPolyTime fun l : List Bool => l.getD (l.length - 1) false := by fun_prop

-- Ranges of polynomially bounded numbers.
example : IsPolyTime fun l : List Bool => List.range (l.length + 2) :=
  isPolyTime_range_of_le (by fun_prop) (Polynomial.X + 2) (fun l => by
    have := length_le_encode_list l
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega)

example : (Computability.encodeNat 5).length ≤ 5 := length_encodeNat_le_self 5
