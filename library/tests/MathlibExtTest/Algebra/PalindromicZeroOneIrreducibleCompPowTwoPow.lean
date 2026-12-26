/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.PalindromicZeroOneIrreducibleCompPowTwoPow
import MathlibExt.NumberTheory.Digits.Cohn
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.ComputeDegree

/-! # A five-term reciprocal polynomial outside the cyclotomic family -/

public section

open Polynomial MathlibExt.Algebra.PalindromicZeroOneWanted

namespace MathlibExtTest.PalindromicZeroOne

private noncomputable def q : ℤ[X] := 1 + X + X ^ 3 + X ^ 5 + X ^ 6

private theorem q_coeff (i : ℕ) :
    q.coeff i = if i ∈ ({0, 1, 3, 5, 6} : Finset ℕ) then 1 else 0 := by
  simp only [q, coeff_add, coeff_one, coeff_X, coeff_X_pow, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs <;> omega

private theorem q_zeroOne : IsZeroOnePoly q := by
  intro i
  rw [q_coeff]
  split <;> simp

private theorem q_small : q.support.card < 15 := by
  have hs : q.support = {0, 1, 3, 5, 6} := by
    ext i
    rw [mem_support_iff, q_coeff]
    split <;> simp_all
  rw [hs]
  decide

private theorem q_reciprocal : IsReciprocalPoly q := by
  have hd : q.natDegree = 6 := by unfold q; compute_degree!
  unfold IsReciprocalPoly
  ext i
  rw [coeff_reverse, hd]
  rcases le_or_gt i 6 with hi | hi
  · rw [revAt_le hi, q_coeff, q_coeff]
    interval_cases i <;> decide
  · rw [revAt_eq_self_of_lt hi]

-- Reading the binary digits of the prime 107 gives precisely q.
private theorem q_irreducible : Irreducible q := by
  have hd : Nat.digits 2 107 = [1, 1, 0, 1, 0, 1, 1] := by decide
  have h := MetaMathlibExt.cohn_criterion 2 107 (by decide) (by decide)
  rw [hd] at h
  convert h using 1
  simp [q, Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial]

-- At -1 the value is -1; at 0 it is 1. A root strictly between them is not a root of unity.
private theorem q_noncyclotomic : IsNoncyclotomic q := by
  let p := q.map (Int.castRingHom ℝ)
  have ha : p.eval (-1) = -1 := by norm_num [p, q]
  have hb : p.eval 0 = 1 := by norm_num [p, q]
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 0 by norm_num)
    p.continuous.continuousOn (show (0 : ℝ) ∈ Set.Icc (p.eval (-1)) (p.eval 0) by
      rw [ha, hb]; constructor <;> norm_num)
  have hr' : |r| < 1 := by
    have hne : r ≠ -1 := by rintro rfl; linarith
    rw [abs_of_nonpos hr.2]
    linarith [hr.1.lt_of_ne (Ne.symm hne)]
  intro n hn hq
  have hd : cyclotomic n ℤ ∣ X ^ n - 1 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hn]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl _, hn.ne'⟩)
  have hdiv : p ∣ (X : ℝ[X]) ^ n - 1 := by
    obtain ⟨a, ha⟩ := hd
    refine ⟨a.map (Int.castRingHom ℝ), ?_⟩
    simpa [p, hq, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul] using
      congrArg (Polynomial.map (Int.castRingHom ℝ)) ha
  obtain ⟨a, he⟩ := hdiv
  have hh := congrArg (Polynomial.eval r) he
  change p.eval r = 0 at hz
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_mul, hz, zero_mul] at hh
  have hone : r ^ n = 1 := by linarith
  have hab := congrArg abs hone
  rw [abs_pow, abs_one] at hab
  exact (ne_of_lt (pow_lt_one₀ (abs_nonneg _) hr' (by omega))) hab

example : Irreducible (q.comp (X ^ 8)) :=
  irreducible_comp_pow_two_pow_of_card_lt (f := q) (h01 := q_zeroOne) (hirr := q_irreducible)
    (hrec := q_reciprocal) (hnc := q_noncyclotomic) (hcard := q_small) (n := 3)

end MathlibExtTest.PalindromicZeroOne
