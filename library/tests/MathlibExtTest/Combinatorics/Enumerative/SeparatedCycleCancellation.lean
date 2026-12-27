/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SeparatedCycleCancellation
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.NormNum

/-! # Signed binomial moments of the excedance count -/

open MetaMathlibExt Polynomial

-- Mark a d-element subset of the excedances. At weight -s the signed count of these
-- markings vanishes for every d other than the number n of free labels.
private lemma marked (n s d : ℕ) :
    ∑ σ ∈ Finset.univ.filter (FirstPointsInDistinctCycles s (n + s)),
      (((excedanceCount (n + s) σ).choose d : ℕ) : ℤ) * (-(s : ℤ)) ^ cycleQuotientCount σ =
        if d = n then (-1) ^ s * (s : ℤ) ^ (n + s) else 0 := by
  have h : ∑ σ ∈ Finset.univ.filter (FirstPointsInDistinctCycles s (n + s)),
      (X + 1) ^ excedanceCount (n + s) σ * C ((-(s : ℤ)) ^ cycleQuotientCount σ) =
      C ((-1) ^ s * (s : ℤ) ^ (n + s)) * X ^ n := by
    have h₀ := firstPoints_excedance_cycle_sum_neg (X + 1 : ℤ[X]) n s
    rw [show (X + 1 - 1 : ℤ[X]) = X by simp] at h₀
    simpa only [map_mul, map_pow, map_neg, map_one, C_eq_natCast] using h₀
  simpa only [finsetSum_coeff, coeff_mul_C, coeff_X_add_one_pow, coeff_C_mul_X_pow] using
    congrArg (fun p : ℤ[X] ↦ p.coeff d) h

-- With five labels and the first two in distinct cycles, marking two excedances cancels;
-- marking three gives a signed count of 32.
example : ∀ d ∈ ({2, 3} : Finset ℕ),
    ∑ σ ∈ Finset.univ.filter (FirstPointsInDistinctCycles 2 5),
      (((excedanceCount 5 σ).choose d : ℕ) : ℤ) * (-2) ^ cycleQuotientCount σ =
        if d = 2 then 0 else 32 := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl
  · exact marked 3 2 2
  · exact marked 3 2 3
