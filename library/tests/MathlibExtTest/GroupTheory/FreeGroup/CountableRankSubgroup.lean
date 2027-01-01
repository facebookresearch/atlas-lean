/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.CountableRankSubgroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite and infinite ranks, and a basis of one element

A basis of two elements suffices for a free subgroup of infinite rank. A basis of one element does
not suffice for rank two, because the group is commutative.
-/

example {ι F : Type*} [Group F] [Nontrivial ι] (b : FreeGroupBasis ι F) (n : ℕ) :
    ∃ (H : Subgroup F) (κ : Type) (_ : Finite κ), n ≤ Nat.card κ ∧
      Nonempty (FreeGroupBasis κ H) := by
  obtain ⟨H, hH⟩ := b.exists_subgroup_basis_of_countable (Fin n)
  exact ⟨H, Fin n, inferInstance, by simp, hH⟩

example : ∃ H : Subgroup (FreeGroup (Fin 2)), Nonempty (FreeGroupBasis ℕ H) :=
  (FreeGroupBasis.ofFreeGroup (Fin 2)).exists_subgroup_basis_of_countable ℕ

example (H : Subgroup (FreeGroup Unit)) : IsEmpty (FreeGroupBasis (Fin 2) H) := by
  refine ⟨fun b => ?_⟩
  have h : b 0 * b 1 = b 1 * b 0 := Subtype.ext <|
    (FreeGroup.mulEquivIntOfUnique (α := Unit)).injective (by simp [mul_comm])
  have h' := congrArg b.repr h
  rw [map_mul, map_mul, b.repr_apply_coe, b.repr_apply_coe] at h'
  exact absurd h' (by decide)
