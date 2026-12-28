/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OuterAutomorphismGroup
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.NormNum

open MathlibExt.GroupTheory

-- A conjugation maps to the identity for arbitrary groups, not just abelian groups.
example {G : Type*} [Group G] (g : G) : OuterAut.mk G (MulAut.conj g) = 1 := by
  by_contra h
  exact (OuterAut.mk_ne_one_iff _).mp h ⟨g, rfl⟩

private def inversionOnIntegers : MulAut (Multiplicative ℤ) where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := by simp [mul_comm]

-- Negation on ℤ is outer: all inner automorphisms of an abelian group are trivial.
example : OuterAut.mk (Multiplicative ℤ) inversionOnIntegers ≠ 1 := by
  apply (OuterAut.mk_ne_one_iff _).mpr
  rintro ⟨g, h⟩
  have hconj : MulAut.conj g = 1 := by
    ext x
    simp [MulAut.conj_apply, mul_comm g x, mul_assoc]
  have heq : inversionOnIntegers = 1 := h.symm.trans hconj
  have h1 := congrArg (fun f : MulAut (Multiplicative ℤ) =>
    (f (Multiplicative.ofAdd (1 : ℤ))).toAdd) heq
  change (-1 : ℤ) = 1 at h1
  norm_num at h1
