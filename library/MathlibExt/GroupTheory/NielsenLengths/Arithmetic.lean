/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.GroupTheory.NielsenLengths.Packing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Summing packed integer evaluations

Shift the positive and negative parts as naturals and subtract their
totals once. This computes the same integer as evaluation in base
`2 ^ 96`. Store it with the absolute coefficient sum. The resulting
pairs add across list boundaries, so each chunk can be checked separately.
-/

@[expose] public section

namespace MathlibExt.NielsenLengths.Packing

/-- Sum the nonnegative parts (`true`) or the magnitudes of the negative
parts (`false`) after shifting each by 96 bits per unit of its key. -/
def shifted (t : List (ℤ × ℕ)) (s : Bool) : ℕ :=
  (t.map fun a => (if s then a.1.toNat else (-a.1).toNat) <<< (96 * a.2)).sum

/-- Compute the integer evaluation and total mass together. -/
def summary (t : List (ℤ × ℕ)) : ℤ × ℕ :=
  ((shifted t true : ℤ) - (shifted t false : ℤ), mass t)

/-- Subtracting the separately shifted positive and negative parts agrees
with the integer code. -/
theorem summary_fst (t : List (ℤ × ℕ)) : (summary t).1 = code t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    have e : (a.1.toNat : ℤ) - ((-a.1).toNat : ℤ) = a.1 := by omega
    simp only [summary, shifted, code, List.map_cons, List.sum_cons, Bool.false_eq_true,
      ↓reduceIte, Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, one_mul] at ih ⊢
    rw [← ih]
    linear_combination (2 ^ (96 * a.2) : ℕ) * e

/-- Packed summaries add componentwise under concatenation. -/
theorem summary_append (s t : List (ℤ × ℕ)) :
    summary (s ++ t) = summary s + summary t := by
  apply Prod.ext
  · simp only [Prod.fst_add, summary_fst, code, List.map_append, List.sum_append]
  · simp [summary, mass]

/-- Verify a packed summary using two summaries computed on either side
of a cut, even if the cut is past the end of the list. -/
theorem split_summary (t : List (ℤ × ℕ)) (n : ℕ) (p q : ℤ × ℕ)
    (hp : summary (t.take n) = p) (hq : summary (t.drop n) = q) :
    summary t = p + q := by
  rw [← hp, ← hq, ← summary_append, List.take_append_drop]

/-- Suppose a list has summary `p`, with the same code as the residual
list `(c,0) :: r`, and their combined mass is below the base. If key zero
has value zero and all values are bounded by sixteen in absolute value,
the original sum is at most sixteen times the mass of `r`. -/
theorem residual_bound (f : ℕ → ℝ) (zero : f 0 = 0) (bound : ∀ i, |f i| ≤ 16)
    (t : List (ℤ × ℕ)) (c : ℤ) (r : List (ℤ × ℕ)) (p : ℤ × ℕ)
    (hp : summary t = p) (eq : p.1 = (summary ((c,0) :: r)).1)
    (small : p.2 + mass ((c,0) :: r) < 2 ^ 96) :
    value f t ≤ (mass r : ℝ) * 16 := by
  rw [← hp, summary_fst, summary_fst] at eq
  rw [← hp] at small
  rw [equal _ _ eq small, show value f ((c,0) :: r) = value f r by simp [value, zero]]
  exact (le_abs_self _).trans (Packing.bound r f bound)

end MathlibExt.NielsenLengths.Packing
