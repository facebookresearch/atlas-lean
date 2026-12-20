/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KnuthOldSumSumGammaBinomShiftOfBinomialPolyIdentity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the dual shifted central binomial transform

The examples apply `MetaMathlibExt.sum_gammaBinom_shift_of_binomial_poly_identity'`
to the linear and quadratic binomial expansions with nonzero parameters.
They check the alternating signs, the powers of two, and the reciprocal factors
against the nonzero values `-3` and `6`.

## References

Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and
Related Sums*, INTEGERS 26 (2026), Article A19 (preprint arXiv:2412.00040, whose
Theorems 1-26 carry the same statements under a different numbering).
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace KnuthOldSumSumGammaBinomShiftOfBinomialPolyIdentity

open Complex Finset MetaMathlibExt

example :
    ∑ k ∈ Icc (0 : ℕ) 1,
      (-1 : ℂ) ^ k * 2 ^ (2 * k) * gammaBinom (2 * (2 - (k : ℂ)) + 2)
        ((2 * (2 - (k : ℂ)) + 2) / 2) * (gammaBinom (2 - (k : ℂ) + 2) 1)⁻¹ = -3 := by
  have hP (t : ℂ) :
      ∑ _ ∈ Icc (0 : ℕ) 0, (1 : ℂ) * (1 + t) ^ (1 : ℕ) =
        ∑ k ∈ Icc (0 : ℕ) 1, (1 : ℂ) * t ^ k := by
    rw [show Icc (0 : ℕ) 1 = {0, 1} by decide]
    simp
  have h := sum_gammaBinom_shift_of_binomial_poly_identity' 0 0 0 1
    (fun _ => 1) (fun _ => 1) (fun _ => 1) id hP 2 2 (by norm_num)
    (by intro j hj; norm_num)
    (by
      intro j hj
      have hj' : j = 0 ∨ j = 1 := by
        simpa [show Icc (0 : ℕ) 1 = {0, 1} by decide] using hj
      rcases hj' with rfl | rfl <;> norm_num)
  have h21 : gammaBinom 2 1 = (2 : ℂ) := by simpa [Nat.choose] using gammaBinom_natCast 2 1
  have h42 : gammaBinom 4 2 = (6 : ℂ) := by simpa [Nat.choose] using gammaBinom_natCast 4 2
  convert h using 1 <;> norm_num [h21, h42]

example :
    ∑ k ∈ Icc (0 : ℕ) 2,
      (-1 : ℂ) ^ k * (2 : ℕ).choose k * 2 ^ (2 * k) *
        gammaBinom (2 * (3 - (k : ℂ)) + 2) ((2 * (3 - (k : ℂ)) + 2) / 2) *
        (gammaBinom (3 - (k : ℂ) + 2) 1)⁻¹ = 6 := by
  have hP (t : ℂ) :
      ∑ _ ∈ Icc (0 : ℕ) 0, (1 : ℂ) * (1 + t) ^ (2 : ℕ) =
        ∑ k ∈ Icc (0 : ℕ) 2, ((2 : ℕ).choose k : ℂ) * t ^ k := by
    rw [show Icc (0 : ℕ) 2 = {0, 1, 2} by decide]
    norm_num [sum_insert, sum_singleton]
    ring
  have h := sum_gammaBinom_shift_of_binomial_poly_identity' 0 0 0 2
    (fun _ => 1) (fun k => (2 : ℕ).choose k) (fun _ => 2) id hP 3 2
    (by norm_num)
    (by intro j hj; norm_num)
    (by
      intro j hj
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by
        simpa [show Icc (0 : ℕ) 2 = {0, 1, 2} by decide] using hj
      rcases hj' with rfl | rfl | rfl <;> norm_num)
  have h21 : gammaBinom 2 1 = (2 : ℂ) := by simpa [Nat.choose] using gammaBinom_natCast 2 1
  have h42 : gammaBinom 4 2 = (6 : ℂ) := by simpa [Nat.choose] using gammaBinom_natCast 4 2
  have h63 : gammaBinom 6 3 = (20 : ℂ) := by simpa [Nat.choose] using gammaBinom_natCast 6 3
  have h53 : gammaBinom 5 3 = (10 : ℂ) := by simpa [Nat.choose] using gammaBinom_natCast 5 3
  convert h using 1 <;> norm_num [h21, h42, h63, h53]

end KnuthOldSumSumGammaBinomShiftOfBinomialPolyIdentity
end MathlibExtTest.Combinatorics.Enumerative
