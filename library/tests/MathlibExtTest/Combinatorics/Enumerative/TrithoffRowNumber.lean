/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TrithoffRowNumber

/-! # Tests for row numbers of the Trithoff array -/

namespace MetaMathlibExt.trithoff_row_number_eq

private def firstColumn (m : ℕ) : Prop :=
  0 < m ∧ ∃ w, IsTribonacciRepr w m ∧ w.getD 0 0 = 1

-- The empty prefix gives the first row, at index zero.
example : Nat.nth firstColumn 0 = 1 ∧ 1 = 1 + 0 :=
  trithoff_row_number_eq [] 1 (by unfold IsTribonacciRepr; decide)

-- The padded word 01101 represents 12. Its nonzero U-weights are 2 and 3.
example : Nat.nth firstColumn 5 = 12 ∧ 6 = 1 + (2 + 3) :=
  trithoff_row_number_eq [0, 1, 1, 0] 12 (by unfold IsTribonacciRepr; decide)

-- Row 7 has first entry 14 and a tail divisible by 2. Check the library's digit values.
example : (List.range 3).map (fun j =>
    tribonacciValue (List.replicate j 0 ++ [1, 0, 0, 0, 1])) = [14, 26, 48] := by decide

-- Row 10 supplies a second modulus and a different first-column representation.
example : (List.range 3).map (fun j =>
    tribonacciValue (List.replicate j 0 ++ [1, 0, 0, 1, 1])) = [21, 39, 72] := by decide

private theorem row_seven_repr : IsTribonacciRepr [1, 0, 0, 0, 1] (Nat.nth firstColumn 6) := by
  have hw : IsTribonacciRepr [1, 0, 0, 0, 1] 14 := by unfold IsTribonacciRepr; decide
  have hr := (trithoff_row_number_eq [0, 0, 0, 1] 14 hw).1
  have hv : tribonacciValue [0, 0, 0, 1] = 7 := by decide
  rw [hv] at hr
  rw [show Nat.nth firstColumn 6 = 14 from hr]
  exact hw

private theorem row_ten_repr : IsTribonacciRepr [1, 0, 0, 1, 1] (Nat.nth firstColumn 9) := by
  have hw : IsTribonacciRepr [1, 0, 0, 1, 1] 21 := by unfold IsTribonacciRepr; decide
  have hr := (trithoff_row_number_eq [0, 0, 1, 1] 21 hw).1
  have hv : tribonacciValue [0, 0, 1, 1] = 11 := by decide
  rw [hv] at hr
  rw [show Nat.nth firstColumn 9 = 21 from hr]
  exact hw

attribute [local irreducible] IsExtraTrib IsTribonacciRepr tribonacciValue

example (S : ℤ → ℤ) (hS : IsExtraTrib S) (hn : ∀ k, (2 : ℤ) ∣ S k) (k₀ : ℤ)
    (hrow : ∀ j : ℕ, S (k₀ + j) = tribonacciValue (List.replicate j 0 ++ [1, 0, 0, 0, 1])) :
    Nat.ModEq 2 (6 + 1) 1 :=
  extraTrib_row_number_modEq_one S hS 2 hn 6 [1, 0, 0, 0, 1] row_seven_repr k₀ hrow

example (S : ℤ → ℤ) (hS : IsExtraTrib S) (hn : ∀ k, (3 : ℤ) ∣ S k) (k₀ : ℤ)
    (hrow : ∀ j : ℕ, S (k₀ + j) = tribonacciValue (List.replicate j 0 ++ [1, 0, 0, 1, 1])) :
    Nat.ModEq 3 (9 + 1) 1 :=
  extraTrib_row_number_modEq_one S hS 3 hn 9 [1, 0, 0, 1, 1] row_ten_repr k₀ hrow

end MetaMathlibExt.trithoff_row_number_eq
