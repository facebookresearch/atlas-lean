/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.KroneckerFormSums

/-!
# Examples of the six unweighted class number formulas

The two exceptional unit groups contribute corrections. The first example also has
an odd conductor greater than one. The final check counts forms directly.
-/

open MetaMathlibExt

example : (unweightedHurwitzClassNumber (-36) : ℚ) = 3 := by
  have h := unweightedHurwitzClassNumber_neg_four_mul_eq_classNumber 9 0 1 3
    rfl (by decide) squarefree_one (by decide)
  refine (h.1 (by decide) rfl).trans ?_
  decide +kernel

example : (unweightedHurwitzClassNumber (-12) : ℚ) = 2 := by
  have h := unweightedHurwitzClassNumber_neg_four_mul_eq_classNumber 3 0 3 1
    rfl (by decide) Nat.prime_three.squarefree (by decide)
  refine (h.2.1 (by decide) rfl).trans ?_
  decide +kernel

example : (unweightedHurwitzClassNumber (-20) : ℚ) = 2 := by
  have h := unweightedHurwitzClassNumber_neg_four_mul_eq_classNumber 5 0 5 1
    rfl (by decide) (show Nat.Prime 5 by decide).squarefree (by decide)
  refine (h.2.2.1 (by decide) (by decide) rfl).trans ?_
  decide +kernel

example : (unweightedHurwitzClassNumber (-44) : ℚ) = 4 := by
  have h := unweightedHurwitzClassNumber_neg_four_mul_eq_classNumber 11 0 11 1
    rfl (by decide) (show Nat.Prime 11 by decide).squarefree (by decide)
  refine (h.2.2.2.1 (by decide) (by decide) rfl).trans ?_
  decide +kernel

example : (unweightedHurwitzClassNumber (-28) : ℚ) = 2 := by
  have h := unweightedHurwitzClassNumber_neg_four_mul_eq_classNumber 7 0 7 1
    rfl (by decide) (show Nat.Prime 7 by decide).squarefree (by decide)
  refine (h.2.2.2.2.1 (by decide) rfl).trans ?_
  decide +kernel

example : (unweightedHurwitzClassNumber (-32) : ℚ) = 3 := by
  have h := unweightedHurwitzClassNumber_neg_four_mul_eq_classNumber 8 3 1 1
    rfl (by decide) squarefree_one (by decide)
  refine (h.2.2.2.2.2 (by decide)).trans ?_
  decide +kernel

example : unweightedHurwitzClassNumber (-36) = 3 ∧ unweightedHurwitzClassNumber 0 = 0 := by
  decide +kernel

-- Direct counts in the six cases of Kronecker's weighted sums.
-- An odd square factor contributes the local multiplier at 3.
example : kroneckerClassMultiplier (-4) 3 = 5 ∧ kroneckerFOdd 9 = 5 / 2 ∧
    kroneckerFEven 9 = 0 := by decide +kernel

-- The even part includes a multiple of the hexagonal form, with weight 1/3.
example : kroneckerFOdd 12 = 2 ∧ kroneckerFEven 12 = 4 / 3 := by decide +kernel

example : kroneckerFOdd 5 = 2 ∧ kroneckerFEven 5 = 0 := by decide +kernel

-- For odd discriminants, the residues 3 and 7 of g modulo 8 give different parity splits.
example : kroneckerFOdd 11 = 3 ∧ kroneckerFEven 11 = 1 := by decide +kernel

example : kroneckerFOdd 7 = 1 ∧ kroneckerFEven 7 = 1 := by decide +kernel

example : kroneckerFOdd 8 = 2 ∧ kroneckerFEven 8 = 1 := by decide +kernel
