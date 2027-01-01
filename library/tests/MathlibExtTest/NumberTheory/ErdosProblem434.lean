/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.Submonoid.Membership
import MathlibExt.NumberTheory.ErdosProblem434

/-! # Tests for the largest number of gaps (Erdős Problem 434) -/

open MathlibExt.NumberTheory.ErdosProblem434Wanted

private lemma gaps_Icc_two_three :
    {n : ℕ | n ∉ AddSubmonoid.closure (Finset.Icc 2 3 : Set ℕ)} = {1} := by
  have h : (Finset.Icc 2 3 : Set ℕ) = {2, 3} := by
    ext n
    simp only [Finset.coe_Icc, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  ext n
  simp only [h, AddSubmonoid.mem_closure_pair, smul_eq_mul, Set.mem_ofPred_eq, not_exists,
    Set.mem_singleton_iff]
  constructor
  · intro hn
    by_contra hne
    exact hn ((n - 3 * (n % 2)) / 2) (n % 2) (by omega)
  · rintro rfl a b
    omega

-- The interval `{2, 3}` has the single gap `1`, so every pair of coprime elements of `{1, 2, 3}`
-- has at most one gap.
example (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 3) (hcard : S.card = 2) (hgcd : S.gcd id = 1)
    (h : HasFiniteGaps (S : Set ℕ)) : ncardUnrepresentable (S : Set ℕ) h ≤ 1 := by
  have hf : HasFiniteGaps (Finset.Icc (3 - 2 + 1) 3 : Set ℕ) := by
    simp only [HasFiniteGaps, gaps_Icc_two_three, Set.finite_singleton]
  have hle := (erdos434_holds 3 2 (by decide) le_rfl (by decide) hf).2
    ⟨S, hS, hcard, hgcd, h, rfl⟩
  simpa only [ncardUnrepresentable, gaps_Icc_two_three, Set.ncard_singleton] using hle
