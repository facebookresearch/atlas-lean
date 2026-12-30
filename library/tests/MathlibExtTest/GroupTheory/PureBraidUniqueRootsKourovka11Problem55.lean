/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PureBraidUniqueRootsKourovka11Problem55
import Mathlib.GroupTheory.Perm.Basic

/-! # Tests for unique roots in pure braid groups -/

open CoxeterMatrix MathlibExt.GroupTheory.PureBraidUniqueRootsKourovka11Problem55Wanted

private abbrev σ (i : Fin 2) : (CoxeterMatrix.A 2).ArtinGroup :=
  ArtinGroup.of (CoxeterMatrix.A 2) i

/-- The permutation of the three strands of a braid. -/
private def strandPerm : (CoxeterMatrix.A 2).ArtinGroup →* Equiv.Perm (Fin 3) :=
  PresentedGroup.toGroup (f := fun i : Fin 2 => Equiv.swap i.castSucc i.succ) <| by
    rintro _ ⟨i, j, -, -, rfl⟩
    simp only [artinRelation, map_mul, map_inv, map_alternatingWord, FreeGroup.lift_apply_of]
    revert i j
    decide

private theorem strandPerm_σ (i : Fin 2) : strandPerm (σ i) = Equiv.swap i.castSucc i.succ :=
  PresentedGroup.toGroup.of _

-- Conjugates of squares of generators are pure.
example : σ 1 * σ 0 ^ 2 * (σ 1)⁻¹ ∈ pureBraidGroup 2 :=
  Subgroup.normalClosure_normal.conj_mem _
    (Subgroup.subset_normalClosure (Set.mem_range_self (0 : Fin 2))) _

-- A single crossing is not pure.
example : σ 0 ∉ pureBraidGroup 2 := by
  have hle : pureBraidGroup 2 ≤ strandPerm.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, strandPerm_σ, sq, Equiv.swap_mul_self]
  intro h
  have := MonoidHom.mem_ker.mp (hle h)
  rw [strandPerm_σ] at this
  revert this
  decide

example {α β : (CoxeterMatrix.A 2).ArtinGroup} (hα : α ∈ pureBraidGroup 2)
    (hβ : β ∈ pureBraidGroup 2) (h : α ^ 3 = β ^ 3) : α = β :=
  pureBraidUniqueRoots_holds 2 3 three_pos α hα β hβ h

-- Purity cannot be dropped: `σ₁σ₂` and `σ₂σ₁` have the same cube.
example : (σ 0 * σ 1) ^ 3 = (σ 1 * σ 0) ^ 3 ∧ σ 0 * σ 1 ≠ σ 1 * σ 0 := by
  constructor
  · have hM : (CoxeterMatrix.A 2).M 0 1 = 3 := by decide
    have h : σ 0 * (σ 1 * σ 0) = σ 1 * (σ 0 * σ 1) := by
      simpa [hM] using ArtinGroup.braid_relation (CoxeterMatrix.A 2) (i := 0) (j := 1)
        (by decide) (by decide)
    calc
      _ = σ 0 * (σ 1 * σ 0) * (σ 1 * (σ 0 * σ 1)) := by simp only [pow_three, mul_assoc]
      _ = σ 1 * (σ 0 * σ 1) * (σ 0 * (σ 1 * σ 0)) := by rw [h]
      _ = _ := by simp only [pow_three, mul_assoc]
  · intro h
    have := congrArg strandPerm h
    rw [map_mul, map_mul, strandPerm_σ, strandPerm_σ] at this
    revert this
    decide
