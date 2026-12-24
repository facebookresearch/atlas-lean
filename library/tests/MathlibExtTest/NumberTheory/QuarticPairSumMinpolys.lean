/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuarticPairSumMinpolys

open Polynomial IntermediateField
open scoped IntermediateField

/-- In a splitting field of the quartic over `ℚ`, the exported conclusions give both rational
minimal polynomials and the relative degree `2` for a pair sum. -/
example (a b c d : (X ^ 4 + 8 * X + 12 : ℚ[X]).SplittingField) (different : [a, b, c, d].Nodup)
    (factor : (X - C a) * (X - C b) * (X - C c) * (X - C d) = X ^ 4 + 8 * X + 12) :
    minpoly ℚ (a + c) = X ^ 6 - 48 * X ^ 2 - 64 ∧ minpoly ℚ ((a + c) ^ 2) = X ^ 3 - 48 * X - 64 ∧
      relfinrank ℚ⟮(a + c) ^ 2⟯ ℚ⟮a + c⟯ = 2 :=
  (quartic_eight_twelve_pair_sum_minpolys a b c d different factor).2.2.2.2 (a + c) (by simp)

/-- The pairing boundary: complementary pair sums are distinct but have equal squares, and the
three representative squares are pairwise distinct. -/
example (a b c d : (X ^ 4 + 8 * X + 12 : ℚ[X]).SplittingField) (different : [a, b, c, d].Nodup)
    (factor : (X - C a) * (X - C b) * (X - C c) * (X - C d) = X ^ 4 + 8 * X + 12) :
    a + b ≠ c + d ∧ (a + b) ^ 2 = (c + d) ^ 2 ∧
      (a + b) ^ 2 ≠ (a + c) ^ 2 ∧ (a + b) ^ 2 ≠ (a + d) ^ 2 ∧ (a + c) ^ 2 ≠ (a + d) ^ 2 := by
  obtain ⟨nodup, sq1, sq2, sq3, -⟩ :=
    quartic_eight_twelve_pair_sum_minpolys a b c d different factor
  have h3 := congrArg (fun f => f.coeff 3) factor
  have expanded : (X - C a) * (X - C b) * (X - C c) * (X - C d) =
      X ^ 4 - C (a + b + c + d) * X ^ 3 +
        C (a * b + a * c + a * d + b * c + b * d + c * d) * X ^ 2 -
        C (a * b * c + a * b * d + a * c * d + b * c * d) * X + C (a * b * c * d) := by
    simp only [map_add, map_mul]; ring
  simp only [expanded, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow,
    coeff_C, coeff_ofNat_mul, coeff_X] at h3
  norm_num at h3
  have total : a + b + c + d = 0 := by linear_combination -h3
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at different nodup
  obtain ⟨⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := different
  refine ⟨nodup.1.2.2.2.2, by rw [show c + d = -(a + b) by linear_combination total]; ring,
    ?_, ?_, ?_⟩
  · intro e
    have : (a - d) * (b - c) = 0 := by linear_combination sq2 - sq1 + e
    rcases mul_eq_zero.mp this with h | h
    · exact ad (sub_eq_zero.mp h)
    · exact bc (sub_eq_zero.mp h)
  · intro e
    have : (a - c) * (b - d) = 0 := by linear_combination sq3 - sq1 + e
    rcases mul_eq_zero.mp this with h | h
    · exact ac (sub_eq_zero.mp h)
    · exact bd (sub_eq_zero.mp h)
  · intro e
    have : (a - b) * (c - d) = 0 := by linear_combination sq3 - sq2 + e
    rcases mul_eq_zero.mp this with h | h
    · exact ab (sub_eq_zero.mp h)
    · exact cd (sub_eq_zero.mp h)

#print axioms IntermediateField.quartic_eight_twelve_pair_sum_minpolys
