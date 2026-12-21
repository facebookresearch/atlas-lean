/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TrinomialAlternatingResidues
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MetaMathlibExt Polynomial
open scoped BigOperators

private noncomputable def scaledResidueSum (m n x : ℕ) : ℤ :=
  (m : ℤ) * ∑ k ∈ Finset.range (2 * n + 1),
    (trinomialCoefficient n (m * k + x) : ℤ) * (-1) ^ (k + x)

-- At row zero, the central and adjacent clauses still apply.
example : scaledResidueSum 3 0 0 = 3 ∧ scaledResidueSum 3 0 1 = 0 ∧
    scaledResidueSum 5 0 0 = 5 ∧ scaledResidueSum 5 0 4 = 0 := by
  have h₁ := (trinomialCoefficient_alternating_sums_mod_three_five 0 0).1 (by decide)
  have h₂ := (trinomialCoefficient_alternating_sums_mod_three_five 0 1).1 (by decide)
  have h₃ := ((trinomialCoefficient_alternating_sums_mod_three_five 0 0).2 (by decide)).1
    (by decide)
  have h₄ := ((trinomialCoefficient_alternating_sums_mod_three_five 0 4).2 (by decide)).2.1
    (Or.inl (by decide))
  exact ⟨by simpa [scaledResidueSum, Nat.ModEq] using h₁,
    by simpa [scaledResidueSum, Nat.ModEq] using h₂,
    by simpa [scaledResidueSum, lucasNumber] using h₃,
    by simpa [scaledResidueSum, lucasNumber] using h₄⟩

-- The first positive row uses `L₁` in the distance-two clause, in both directions.
example : scaledResidueSum 3 1 1 = -3 ∧ scaledResidueSum 5 1 1 = -5 ∧
    scaledResidueSum 5 1 3 = 0 ∧ scaledResidueSum 5 1 4 = 0 := by
  have h₁ := (trinomialCoefficient_alternating_sums_mod_three_five 1 1).1 (by decide)
  have h₂ := ((trinomialCoefficient_alternating_sums_mod_three_five 1 1).2 (by decide)).1
    (by decide)
  have h₃ := ((trinomialCoefficient_alternating_sums_mod_three_five 1 3).2 (by decide)).2.2
    (by decide) (Or.inr (by decide))
  have h₄ := ((trinomialCoefficient_alternating_sums_mod_three_five 1 4).2 (by decide)).2.2
    (by decide) (Or.inl (by decide))
  exact ⟨by simpa [scaledResidueSum, Nat.ModEq] using h₁,
    by simpa [scaledResidueSum, lucasNumber] using h₂,
    by simpa [scaledResidueSum, lucasNumber] using h₃,
    by simpa [scaledResidueSum, lucasNumber] using h₄⟩

-- Row three crosses both moduli. Exercise both mod-3 cases and every mod-5 residue.
example : scaledResidueSum 3 3 0 = -15 ∧ scaledResidueSum 3 3 2 = 9 ∧
    scaledResidueSum 5 3 3 = -35 ∧ scaledResidueSum 5 3 2 = 30 ∧
    scaledResidueSum 5 3 4 = 30 ∧ scaledResidueSum 5 3 1 = -10 ∧
    scaledResidueSum 5 3 0 = -10 := by
  have h₁ := (trinomialCoefficient_alternating_sums_mod_three_five 3 0).1 (by decide)
  have h₂ := (trinomialCoefficient_alternating_sums_mod_three_five 3 2).1 (by decide)
  have h₃ := ((trinomialCoefficient_alternating_sums_mod_three_five 3 3).2 (by decide)).1
    (by decide)
  have h₄ := ((trinomialCoefficient_alternating_sums_mod_three_five 3 2).2 (by decide)).2.1
    (Or.inl (by decide))
  have h₅ := ((trinomialCoefficient_alternating_sums_mod_three_five 3 4).2 (by decide)).2.1
    (Or.inr (by decide))
  have h₆ := ((trinomialCoefficient_alternating_sums_mod_three_five 3 1).2 (by decide)).2.2
    (by decide) (Or.inl (by decide))
  have h₇ := ((trinomialCoefficient_alternating_sums_mod_three_five 3 0).2 (by decide)).2.2
    (by decide) (Or.inr (by decide))
  exact ⟨by simpa [scaledResidueSum, Nat.ModEq] using h₁,
    by simpa [scaledResidueSum, Nat.ModEq] using h₂,
    by simpa [scaledResidueSum, lucasNumber] using h₃,
    by simpa [scaledResidueSum, lucasNumber] using h₄,
    by simpa [scaledResidueSum, lucasNumber] using h₅,
    by simpa [scaledResidueSum, lucasNumber] using h₆,
    by simpa [scaledResidueSum, lucasNumber] using h₇⟩

private lemma rowThree (j : ℕ) : trinomialCoefficient 3 j =
    (1 + C 3 * X + C 6 * X ^ 2 + C 7 * X ^ 3 + C 6 * X ^ 4 + C 3 * X ^ 5 +
      X ^ 6 : Polynomial ℕ).coeff j :=
  congrArg (fun p : Polynomial ℕ ↦ p.coeff j) (by simp only [map_ofNat]; ring)

-- Independent polynomial checks: columns 3 and 6 wrap to 0 mod 3, and column 6 wraps
-- to 1 mod 5. The exponent in the latter sum has opposite parity for the two retained terms.
example : scaledResidueSum 3 3 0 = -15 ∧ scaledResidueSum 5 3 1 = -10 := by
  norm_num [scaledResidueSum, Finset.sum_range_succ, rowThree, coeff_C_mul, coeff_X,
    coeff_X_pow, coeff_one]

-- At `n = 0`, truncating `2*n - 1` to zero would make the unqualified formula false.
example : scaledResidueSum 5 0 2 ≠ (-1) ^ (0 : ℕ) * lucasNumber (2 * 0 - 1) + 1 := by
  norm_num [scaledResidueSum, trinomialCoefficient, coeff_one, lucasNumber]
