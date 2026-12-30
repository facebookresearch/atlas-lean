/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianDerangementFirstPointsExcedanceCycleSumNeg

/-! # Small values of the separated derangement identity at $x=3$ -/

open MetaMathlibExt Polynomial

private noncomputable def atThree (n s : ℕ) : ℤ :=
  eval 3 ((X - 1 : ℤ[X]) ^ s *
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + s)) ↦
      IsRAssociatedCyclePerm 1 (n + s) σ ∧ FirstPointsInDistinctCycles s (n + s) σ),
      X ^ excedanceCount (n + s) σ * (-(s : ℤ[X])) ^ cycleQuotientCount σ)

private theorem atThree_eq (n s : ℕ) : atThree n s = (-1 : ℤ) ^ s * ((s : ℤ) * 3) ^ s *
    ∑ i ∈ (Finset.Nat.antidiagonalTuple s n).filter (fun i ↦ ∀ j, 1 ≤ i j),
      (Nat.multinomial Finset.univ i : ℤ) * ∏ j, ((3 : ℤ) ^ i j - 1) := by
  rw [atThree, derangement_firstPoints_excedance_cycle_sum_neg]
  simp [eval_finsetSum, eval_prod]
example : atThree 0 0 = 1 := by rw [atThree_eq]; decide
example : atThree 1 1 = -6 := by rw [atThree_eq]; decide
example : atThree 2 1 = -24 := by rw [atThree_eq]; decide
example : atThree 2 2 = 288 := by rw [atThree_eq]; decide
