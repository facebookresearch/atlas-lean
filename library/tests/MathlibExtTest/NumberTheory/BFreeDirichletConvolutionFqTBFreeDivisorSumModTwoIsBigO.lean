/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumModTwoIsBigO
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the two-fold divisor sum in an arithmetic progression

Over the field of three elements, the squarefree two-fold divisor sums of the two reduced
classes modulo `-X` differ by `O(3 ^ (3 N / 4))`.
-/

open Polynomial Filter Asymptotics MetaMathlibExt

namespace MathlibExtTest.NumberTheory.BFreeDivisorSumModTwo

private instance fact_prime_three : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem kappaMin_const (k : ℕ) :
    kappaMin (fun _ : (ZMod 3)[X] => k) = k := by
  let : Nonempty {P : (ZMod 3)[X] // P.Monic ∧ Irreducible P} :=
    ⟨⟨X, monic_X, irreducible_X⟩⟩
  exact ciInf_const

-- The main term does not depend on the class, so it cancels in the difference.
private theorem squarefree_class_difference :
    (fun N : ℕ => (bFreeDivisorSumMod (fun _ : (ZMod 3)[X] => 2) 2 N 1 (-X) : ℝ) -
        bFreeDivisorSumMod (fun _ : (ZMod 3)[X] => 2) 2 N (-1) (-X))
      =O[atTop] fun N : ℕ => (3 : ℝ) ^ ((3 / 4 : ℝ) * N) := by
  have hm : (-(X : (ZMod 3)[X])) ≠ 0 := neg_ne_zero.mpr X_ne_zero
  have ha₁ : IsCoprime (1 : (ZMod 3)[X]) (-X) := isCoprime_one_left
  have ha₂ : IsCoprime (-1 : (ZMod 3)[X]) (-X) := ha₁.neg_left
  have h₁ := bFreeDivisorSumMod_two_isBigO (fun _ : (ZMod 3)[X] => 2)
    (fun _ _ _ => le_rfl) hm ha₁ (ε := 1 / 4) (by norm_num)
  have h₂ := bFreeDivisorSumMod_two_isBigO (fun _ : (ZMod 3)[X] => 2)
    (fun _ _ _ => le_rfl) hm ha₂ (ε := 1 / 4) (by norm_num)
  simpa only [sub_sub_sub_cancel_right, ZMod.card, kappaMin_const, Nat.cast_ofNat,
    show 1 / (2 : ℝ) + 1 / 4 = 3 / 4 by norm_num] using h₁.sub h₂

end MathlibExtTest.NumberTheory.BFreeDivisorSumModTwo
