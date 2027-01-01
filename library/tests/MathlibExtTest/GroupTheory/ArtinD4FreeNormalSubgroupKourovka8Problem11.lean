/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ArtinD4FreeNormalSubgroupKourovka8Problem11
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Group

open MathlibExt.GroupTheory.ArtinD4FreeNormalSubgroupKourovka8Problem11Wanted

local notation "x" => (PresentedGroup.of 0 : PresentedGroup artinRelators)
local notation "y" => (PresentedGroup.of 1 : PresentedGroup artinRelators)
local notation "z" => (PresentedGroup.of 2 : PresentedGroup artinRelators)
local notation "t" => (PresentedGroup.of 3 : PresentedGroup artinRelators)

-- Compute a word involving the commuting outer generators and the central braid generator.
example : x * y * t * x = y * t * x * t := by
  calc
    _ = y * (x * t * x) := by rw [commute_genX_genY.eq]; group
    _ = _ := by rw [braid_genX_genT]; group

-- A product of the third and inverse second generators belongs to the normal closure.
example :
    let a := z * x⁻¹
    let b := t * a * t⁻¹
    let c := y * b * y⁻¹
    c * b⁻¹ ∈ subgroupN := by
  dsimp only
  rw [subgroupN_eq_closure]
  exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
    (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))

-- The omitted-letter evaluation kills the word in letters 0 and 1, but not the letter 2.
example :
    let f := FreeGroup.lift fun i : ℕ =>
      if i = 2 then Multiplicative.ofAdd (1 : ℤ) else 1
    f (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) = 1 ∧ f (FreeGroup.of 2) ≠ 1 := by
  dsimp only
  simp [FreeGroup.lift_apply_of]

example : ¬ subgroupNFreeOfCountableRank := subgroupNFreeOfCountableRank_refuted

example : Nonempty (subgroupN ≃* FreeGroup (Fin 3)) := subgroupNFreeOfRankThree_holds

-- The rank-three isomorphism rules out an abelian normal closure.
example : ¬ IsMulCommutative subgroupN := by
  obtain ⟨e⟩ := subgroupNFreeOfRankThree_holds
  rw [e.isMulCommutative, FreeGroup.isMulCommutative_iff_subsingleton]
  exact not_subsingleton_iff_nontrivial.mpr inferInstance
