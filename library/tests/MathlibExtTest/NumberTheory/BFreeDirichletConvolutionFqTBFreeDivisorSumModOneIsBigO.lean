/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumModOneIsBigO
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the B-free count in an arithmetic progression

We specialize the estimate to squarefree polynomials in the class of one modulo `X²`
and compare two distinct reduced classes modulo `-X` over the field of three elements.
-/

open Polynomial Filter Asymptotics MetaMathlibExt

namespace MathlibExtTest.NumberTheory.BFreeDivisorSumMod

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem kappaMin_const (k : ℕ) :
    kappaMin (fun _ : (ZMod 3)[X] => k) = k := by
  let : Nonempty {P : (ZMod 3)[X] // P.Monic ∧ Irreducible P} :=
    ⟨⟨X, monic_X, irreducible_X⟩⟩
  exact ciInf_const

private theorem squarefree_mod_X_sq :
    (fun N : ℕ => (bFreeDivisorSumMod (fun _ : (ZMod 3)[X] => 2) 1 N 1 (X ^ 2) : ℝ) -
        (3 : ℝ) ^ N / 6 *
          ∏' P : {P : (ZMod 3)[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ X ^ 2},
            (1 - 1 / fqNorm P.val ^ 2))
      =O[atTop] fun N : ℕ => (3 : ℝ) ^ ((3 / 4 : ℝ) * N) := by
  have hm : (X : (ZMod 3)[X]) ^ 2 ≠ 0 := pow_ne_zero _ X_ne_zero
  have h := bFreeDivisorSumMod_one_isBigO (fun _ : (ZMod 3)[X] => 2)
    (fun _ _ _ => le_rfl) hm isCoprime_one_left (ε := 1 / 4) (by norm_num)
  have hnorm : fqNorm ((X : (ZMod 3)[X]) ^ 2) = 9 := by
    norm_num [fqNorm, hm, natDegree_pow, ZMod.card]
  simpa only [ZMod.card, kappaMin_const, Nat.cast_ofNat, hnorm,
    show (1 - 1 / (3 : ℝ)) * 9 = 6 by norm_num,
    show 1 / (2 : ℝ) + 1 / 4 = 3 / 4 by norm_num] using h

private theorem cubefree_class_difference :
    (fun N : ℕ => (bFreeDivisorSumMod (fun _ : (ZMod 3)[X] => 3) 1 N 1 (-X) : ℝ) -
        bFreeDivisorSumMod (fun _ : (ZMod 3)[X] => 3) 1 N (-1) (-X))
      =O[atTop] fun N : ℕ => (3 : ℝ) ^ ((11 / 12 : ℝ) * N) := by
  have hm : (-(X : (ZMod 3)[X])) ≠ 0 := neg_ne_zero.mpr X_ne_zero
  have ha₁ : IsCoprime (1 : (ZMod 3)[X]) (-X) := isCoprime_one_left
  have ha₂ : IsCoprime (-1 : (ZMod 3)[X]) (-X) := ha₁.neg_left
  have h₁ := bFreeDivisorSumMod_one_isBigO (fun _ : (ZMod 3)[X] => 3)
    (fun _ _ _ => by norm_num) hm ha₁ (ε := 7 / 12) (by norm_num)
  have h₂ := bFreeDivisorSumMod_one_isBigO (fun _ : (ZMod 3)[X] => 3)
    (fun _ _ _ => by norm_num) hm ha₂ (ε := 7 / 12) (by norm_num)
  simpa only [sub_sub_sub_cancel_right, ZMod.card, kappaMin_const, Nat.cast_ofNat,
    show 1 / (3 : ℝ) + 7 / 12 = 11 / 12 by norm_num] using h₁.sub h₂

end MathlibExtTest.NumberTheory.BFreeDivisorSumMod
