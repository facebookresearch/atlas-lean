/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Signatures.MLDSA.Decompositions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Cslib.Crypto.Signatures.MLDSA

-- At radix four, 2 is the included half-radix tie and 3 rounds to 4 with remainder -1.
example : power2Round 2 (2 : ZMod 17) = (0, 2) := by
  apply power2Round_eq_iff.mpr
  norm_num [Set.mem_Ioc, show (2 : ZMod 17).val = 2 by decide]

private lemma round_three : power2Round 2 (3 : ZMod 17) = (1, -1) := by
  apply power2Round_eq_iff.mpr
  norm_num [Set.mem_Ioc, show (3 : ZMod 17).val = 3 by decide]

-- Power2Round starts from the least nonnegative representative and does not wrap its high part.
private lemma round_neg_one : power2Round 2 (-1 : ZMod 17) = (4, 0) := by
  apply power2Round_eq_iff.mpr
  norm_num [Set.mem_Ioc, show (-1 : ZMod 17).val = 16 by decide]

example : power2Round 0 (-1 : ZMod 17) = (16, 0) := by
  apply power2Round_eq_iff.mpr
  norm_num [Set.mem_Ioc, show (-1 : ZMod 17).val = 16 by decide]

private lemma decompose_zero : decompose 4 (0 : ZMod 17) = (0, 0) := by
  rw [decompose_eq_of_parts (hi := 0) (lo := 0)] <;> norm_num [Set.mem_Ioc, ZMod.val_zero]

example : decompose 4 (2 : ZMod 17) = (0, 2) := by
  rw [decompose_eq_of_parts (hi := 0) (lo := 2)] <;>
    norm_num [Set.mem_Ioc, show (2 : ZMod 17).val = 2 by decide]

private lemma decompose_three : decompose 4 (3 : ZMod 17) = (1, -1) := by
  rw [decompose_eq_of_parts (hi := 1) (lo := -1)] <;>
    norm_num [Set.mem_Ioc, show (3 : ZMod 17).val = 3 by decide]

-- 14 ties between 12 and 16 and rounds to 12; 15 rounds to 16 and wraps to (0, -2).
private lemma decompose_fourteen : decompose 4 (14 : ZMod 17) = (3, 2) := by
  rw [decompose_eq_of_parts (hi := 3) (lo := 2)] <;>
    norm_num [Set.mem_Ioc, show (14 : ZMod 17).val = 14 by decide]

example : decompose 4 (15 : ZMod 17) = (0, -2) := by
  rw [decompose_eq_of_parts (hi := 4) (lo := -1)] <;>
    norm_num [Set.mem_Ioc, show (15 : ZMod 17).val = 15 by decide]

private lemma decompose_neg_one : decompose 4 (-1 : ZMod 17) = (0, -1) := by
  rw [decompose_eq_of_parts (hi := 4) (lo := 0)] <;>
    norm_num [Set.mem_Ioc, show (-1 : ZMod 17).val = 16 by decide]

-- At the minimum allowed bucket count, 10 = 2 * 6 - 2 wraps to (0, -3).
example : decompose 6 (10 : ZMod 13) = (0, -3) := by
  rw [decompose_eq_of_parts (hi := 2) (lo := -2)] <;>
    norm_num [Set.mem_Ioc, show (10 : ZMod 13).val = 10 by decide]

open Polynomial

private noncomputable def fixture : (ZMod 17)[X] := X ^ 256 + monomial 255 3

private lemma fixture_modulus_monic : (X ^ 256 + 1 : (ZMod 17)[X]).Monic := by
  simpa only [C_1] using monic_X_pow_add_C (n := 256) (1 : ZMod 17) (by decide)

private lemma fixture_modulus_degree : (X ^ 256 + 1 : (ZMod 17)[X]).degree = (256 : ℕ) := by
  have : Fact (1 < 17) := ⟨by decide⟩
  simpa only [C_1] using degree_X_pow_add_C (n := 256) (by decide) (1 : ZMod 17)

-- In the quotient, X^256 becomes -1, without changing the degree-255 term.
private lemma fixture_remainder : fixture %ₘ (X ^ 256 + 1) = monomial 255 3 - 1 := by
  have : Fact (1 < 17) := ⟨by decide⟩
  have hsmall : (monomial 255 (3 : ZMod 17) - 1 : (ZMod 17)[X]).degree < (256 : ℕ) := by
    refine (degree_lt_iff_coeff_zero _ _).2 fun j hj ↦ ?_
    have h255 : 255 ≠ j := by omega
    have h0 : j ≠ 0 := by omega
    simp only [coeff_sub, coeff_monomial_apply, coeff_one, h255, h0, ite_false, sub_zero]
  have hsplit : fixture = (X ^ 256 + 1) + (monomial 255 3 - 1) := by
    rw [fixture]
    ring
  rw [hsplit, add_modByMonic, modByMonic_self fixture_modulus_monic, zero_add,
    (modByMonic_eq_self_iff fixture_modulus_monic).2 (fixture_modulus_degree ▸ hsmall)]

example : power2RoundCoeffs 2 (AdjoinRoot.mk _ fixture) 0 = (4, 0) ∧
    power2RoundCoeffs 2 (AdjoinRoot.mk _ fixture) 255 = (1, -1) := by
  rw [power2RoundCoeffs_mk_apply, power2RoundCoeffs_mk_apply, fixture_remainder]
  norm_num [coeff_sub, coeff_monomial, coeff_one, round_neg_one, round_three]

-- The high/low projections are checked both at a wraparound and a different nonzero coefficient.
example : (decomposeCoeffs 4 (AdjoinRoot.mk _ fixture) 0).1 = 0 ∧
    (decomposeCoeffs 4 (AdjoinRoot.mk _ fixture) 0).2 = -1 ∧
    decomposeCoeffs 4 (AdjoinRoot.mk _ fixture) 255 = (1, -1) := by
  simp only [decomposeCoeffs_mk_apply, fixture_remainder]
  norm_num [coeff_sub, coeff_monomial, coeff_one, decompose_neg_one, decompose_three]

private noncomputable def mixed : Fin 2 → (ZMod 17)[X] := ![fixture, C 14]

private lemma constant_remainder : (C (14 : ZMod 17)) %ₘ (X ^ 256 + 1) = C 14 := by
  have : Fact (1 < 17) := ⟨by decide⟩
  apply (modByMonic_eq_self_iff fixture_modulus_monic).2
  rw [fixture_modulus_degree]
  exact (degree_C_le.trans_lt (by decide))

example : power2RoundVector 2 (fun i ↦ AdjoinRoot.mk _ (mixed i)) 0 255 = (1, -1) ∧
    power2RoundVector 2 (fun i ↦ AdjoinRoot.mk _ (mixed i)) 1 0 = (3, 2) := by
  simp only [power2RoundVector_mk_apply]
  change power2Round 2 ((fixture %ₘ (X ^ 256 + 1)).coeff (255 : Fin 256)) = _ ∧
    power2Round 2 (((C (14 : ZMod 17)) %ₘ (X ^ 256 + 1)).coeff 0) = _
  rw [fixture_remainder, constant_remainder]
  constructor
  · norm_num [coeff_sub, coeff_monomial, coeff_one, round_three]
  · rw [coeff_C_zero]
    apply power2Round_eq_iff.mpr
    norm_num [Set.mem_Ioc, show (14 : ZMod 17).val = 14 by decide]

-- One constant wraps and the other is a positive tie. Degree 255 is zero in the second entry.
example : decomposeVector 4 (fun i ↦ AdjoinRoot.mk _ (mixed i)) 0 0 = (0, -1) ∧
    decomposeVector 4 (fun i ↦ AdjoinRoot.mk _ (mixed i)) 1 0 = (3, 2) ∧
    decomposeVector 4 (fun i ↦ AdjoinRoot.mk _ (mixed i)) 1 255 = (0, 0) := by
  simp only [decomposeVector_mk_apply]
  change decompose 4 ((fixture %ₘ (X ^ 256 + 1)).coeff 0) = _ ∧
    decompose 4 (((C (14 : ZMod 17)) %ₘ (X ^ 256 + 1)).coeff 0) = _ ∧
    decompose 4 (((C (14 : ZMod 17)) %ₘ (X ^ 256 + 1)).coeff (255 : Fin 256)) = _
  rw [fixture_remainder, constant_remainder]
  norm_num [coeff_sub, coeff_monomial, coeff_one, coeff_C, decompose_neg_one, decompose_fourteen,
    decompose_zero]

-- Client use: the second standardized radix gives 16 buckets; the output reconstructs modulo q.
example (r : ZMod 8380417) :
    let b := decompose 523776 r
    (0 ≤ b.1 ∧ b.1 < 16) ∧ (-523776 ≤ b.2 * 2 ∧ b.2 * 2 ≤ 523776) ∧
      ((b.1 * 523776 + b.2 : ℤ) : ZMod 8380417) = r := by
  have h := decompose_spec (α := 523776) ⟨261888, by decide⟩ (by decide) (by decide) r
  norm_num at h ⊢
  exact h

end Cslib.Crypto.Signatures.MLDSA
