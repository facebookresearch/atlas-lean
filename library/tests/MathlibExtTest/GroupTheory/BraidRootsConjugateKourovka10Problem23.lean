/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BraidRootsConjugateKourovka10Problem23
import MathlibExt.GroupTheory.BraidRoots.Internal.Blocks
import MathlibExt.GroupTheory.BraidRoots.Internal.FullTwist
import Mathlib.GroupTheory.Perm.Basic

/-! # Tests for roots in braid groups -/

open MathlibExt.GroupTheory.BraidRootsConjugateKourovka10Problem23Wanted
open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)
open MathlibExt.GroupTheory.BraidRoots.Internal

private abbrev σ (k : ℕ) : BraidGroup 3 := sg 3 k

private theorem same_cube : (σ 0 * σ 1) ^ 3 = (σ 1 * σ 0) ^ 3 := by
  have h : σ 0 * (σ 1 * σ 0) = σ 1 * (σ 0 * σ 1) := by
    simpa only [mul_assoc] using sg_braid 3 0 (by decide)
  calc
    _ = σ 0 * (σ 1 * σ 0) * (σ 1 * (σ 0 * σ 1)) := by simp only [pow_three, mul_assoc]
    _ = σ 1 * (σ 0 * σ 1) * (σ 0 * (σ 1 * σ 0)) := by rw [h]
    _ = _ := by simp only [pow_three, mul_assoc]

-- The theorem applies to `σ₁σ₂` and `σ₂σ₁`, which have the same cube.
example : IsConj (σ 0 * σ 1) (σ 1 * σ 0) :=
  braidRootsUniqueUpToConjugacy_holds 3 3 three_pos _ _ same_cube

-- These two braids are different, so conjugacy cannot be replaced by equality.
example : σ 0 * σ 1 ≠ σ 1 * σ 0 := by
  intro h
  have := congrArg (fun b => pmn 3 b 0) h
  simp only [map_mul, Equiv.Perm.mul_apply, pmn_sg (show 0 < 3 - 1 by decide),
    pmn_sg (show 1 < 3 - 1 by decide)] at this
  revert this
  decide

-- The exponent zero is excluded: a crossing is not conjugate to the trivial braid.
example : σ 0 ^ 0 = (1 : BraidGroup 3) ^ 0 ∧ ¬ IsConj (σ 0) 1 := by
  refine ⟨rfl, fun h => ?_⟩
  have := congrArg (fun b => pmn 3 b 0) (isConj_one_left.mp h)
  simp only [map_one, Equiv.Perm.one_apply, pmn_sg (show 0 < 3 - 1 by decide)] at this
  revert this
  decide

-- The action on the free group: a crossing moves two generators, the full twist conjugates.
example : act 3 (σ 0) (gx 3 0) = gx 3 0 * gx 3 1 * (gx 3 0)⁻¹ := by
  rw [act_sg_gx (by decide), ite_eq_left rfl]

example (x : Fr 3) : act 3 (ftw 3) x = bd 3 * x * (bd 3)⁻¹ := by rw [act_ftw, MulAut.conj_apply]
