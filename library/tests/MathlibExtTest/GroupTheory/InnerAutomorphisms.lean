/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.InnerAutomorphisms
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-! # Tests for normality of inner automorphisms -/

open MathlibExt.GroupTheory

private abbrev S₃ := Equiv.Perm (Fin 3)
private abbrev s : S₃ := Equiv.swap 0 1
private abbrev t : S₃ := Equiv.swap 1 2
private abbrev u : S₃ := Equiv.swap 0 2

-- Compute the conjugated permutation on all three points.
private theorem swap_conjugate : t * s * t⁻¹ = u := by
  apply Equiv.ext
  intro i
  fin_cases i <;> decide

-- With conjugation by t as the ambient automorphism, compute the inner automorphism
-- and its range witness without using the new theorem.
example : (MulAut.conj t * MulAut.conj s * (MulAut.conj t)⁻¹ : MulAut S₃) = MulAut.conj u := by
  rw [← map_inv, ← map_mul, ← map_mul, swap_conjugate]

example : MulAut.conj t * MulAut.conj s * (MulAut.conj t)⁻¹ ∈
    (MulAut.conj (G := S₃)).range := by
  refine ⟨u, ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul, swap_conjugate]

-- Client: the normality assertion applies to the noncommutative permutation group.
example : (MulAut.conj (G := S₃)).range.Normal :=
  (conj_mul_inv_eq_and_range_conj_normal S₃).2
