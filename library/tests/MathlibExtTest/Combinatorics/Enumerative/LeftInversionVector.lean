/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.LeftInversionVector
import Mathlib.Tactic.NormNum

/-!
# Tests for left inversion vectors

The left inversion counts of the transposition of two letters and of the reversal of three letters,
the sum of the products of the left inversion counts over the permutations of two letters, and the
law of that product on two letters.
-/

namespace MetaMathlibExt.LeftInversionVector.Tests

open MetaMathlibExt.LeftInversionVector

/-- The transposition of two letters has left inversion counts `1` and `2`. -/
example : leftInversion (Equiv.swap (0 : Fin 2) 1) 0 = 1 ∧
    leftInversion (Equiv.swap (0 : Fin 2) 1) 1 = 2 := by
  simp only [leftInversion_def]
  decide

/-- The reversal of three letters has left inversion counts `1, 2, 3`, with product `6`. -/
example : leftInversion (Fin.revPerm : Equiv.Perm (Fin 3)) 0 = 1 ∧
    leftInversion (Fin.revPerm : Equiv.Perm (Fin 3)) 1 = 2 ∧
    leftInversion (Fin.revPerm : Equiv.Perm (Fin 3)) 2 = 3 ∧
    leftInversionProd (Fin.revPerm : Equiv.Perm (Fin 3)) = 6 := by
  simp only [leftInversionProd_def, leftInversion_def]
  decide

/-- The products of the left inversion counts of the permutations of two letters add up to
`3! · 2! / 2² = 3`. -/
example : ∑ σ : Equiv.Perm (Fin 2), leftInversionProd σ = 3 := by
  have h := sum_leftInversionProd_mul_two_pow (n := 2)
  norm_num [Nat.factorial] at h
  omega

/-- The law of the product on two letters is `U₂ * U₁`. -/
example : leftInversionProdLaw 2 = uniformLaw 2 * uniformLaw 1 := by
  rw [leftInversionProdLaw_succ, leftInversionProdLaw_one]

end MetaMathlibExt.LeftInversionVector.Tests
