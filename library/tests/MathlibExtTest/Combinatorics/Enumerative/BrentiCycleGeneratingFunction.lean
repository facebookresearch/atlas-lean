/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.BrentiCycleGeneratingFunction
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.IntervalCases

/-! # Adding cycle weights and a four-letter specialization -/

open Finset PowerSeries MetaMathlibExt

private noncomputable abbrev A {R : Type*} [CommRing R] [Algebra ℚ R] (x q : R) :=
  permExcedanceCycleEGF (fun _ _ ↦ True) x q

-- Use an actual logarithm of the full series: its constant coefficient is one.
private lemma mark_add {R : Type*} [CommRing R] [Algebra ℚ R] (x a b : R) :
    A x (a + b) = A x a * A x b := by
  let F := A x 1
  have hF : constantCoeff F = 1 := by
    rw [← coeff_zero_eq_constantCoeff]; exact coeff_zero_permExcedanceCycleEGF_true x 1
  let L := logOf F
  have hL₀ : constantCoeff L = 0 := constantCoeff_logOf hF
  have hd : HasSubst (F - 1) := HasSubst.of_constantCoeff_zero' (by simp [hF])
  have hL : subst L (exp R) = F := by
    rw [show L = subst (F - 1) (log R) from rfl, ← subst_comp_subst_apply HasSubst.log hd,
      subst_exp_log, subst_add hd, subst_X hd, ← coe_substAlgHom hd (R := R), map_one]
    ring
  have hs := HasSubst.of_constantCoeff_zero' hL₀
  have eval (q : R) : A x q = subst L (rescale q (exp R)) := by
    unfold A
    rw [permEGF_q_eq_pow x q L hL₀ hL, rescale_eq_subst, subst_comp_subst_apply
      (HasSubst.of_constantCoeff_zero' (by simp [smul_eq_C_mul])) hs,
      subst_smul hs, subst_X hs, smul_eq_C_mul]
  rw [eval (a + b), eval a, eval b, ← subst_mul hs, exp_mul_exp_eq_exp_add]

-- Opposite cycle weights cancel, even over a rational algebra that is not a domain.
example {R : Type*} [CommRing R] [Algebra ℚ R] (x q : R) : A x (-q) * A x q = 1 := by
  have hu : IsUnit (A x 1) := isUnit_iff_constantCoeff.mpr (by
    rw [← coeff_zero_eq_constantCoeff, coeff_zero_permExcedanceCycleEGF_true]; exact isUnit_one)
  have hz : A x 0 = 1 := hu.mul_right_cancel (by simpa using (mark_add x 0 1).symm)
  rw [← mark_add, neg_add_cancel, hz]

-- Two cycle colors split the labels into two independent permutation classes. Check the
-- resulting convolution at n = 4, giving each excedance weight three.
private lemma single_coeff (n : ℕ) : coeff n (A (3 : ℚ) 1) =
    (∑ σ : Equiv.Perm (Fin n), (3 : ℕ) ^ excedanceCount n σ : ℕ) / (n.factorial : ℚ) := by
  rw [coeff_permExcedanceCycleEGF]; push_cast
  simp [div_eq_mul_inv, mul_comm]

example : coeff 4 (A (3 : ℚ) 2) = 74 / 3 := by
  rw [show (2 : ℚ) = 1 + 1 by norm_num, mark_add, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have e (n : ℕ) (h : n ≤ 4) : (∑ σ : Equiv.Perm (Fin n), 3 ^ excedanceCount n σ) =
      ([1, 1, 4, 22, 160] : List ℕ).getD n 0 := by interval_cases n <;> decide
  norm_num [single_coeff, e, Nat.factorial, show excedanceCount 0 1 = 0 by decide,
    show excedanceCount 1 1 = 0 by decide]
