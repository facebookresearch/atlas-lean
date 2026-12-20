/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.MihailovaMembership
import MathlibExt.GroupTheory.FreeGroup.WordProblem

/-! # Tests for membership in a fixed Mihailova subgroup -/

open Cslib.Decidability
open MathlibExt.GroupTheory.WordProblemSolvableShared (Word)

-- With no relators the membership test decides equality in the free group of rank two.
example : TM2Decidable (fun p : Word 2 × Word 2 ↦ FreeGroup.mk p.1 = FreeGroup.mk p.2) := by
  let R : Fin 0 → Word 2 := Fin.elim0
  have h := tm2Decidable_mihailovaMembership_iff_wordProblemSolvable (by decide) R
  have hw : ComputablePred (fun w : Word 2 ↦ FreeGroup.mk w = 1) :=
    MetaMathlibExt.word_problem_solvable_id 2
  have hm := h.mpr (hw.of_eq fun w ↦ by
    rw [PresentedGroup.mk_eq_one_iff, Set.range_eq_empty, Subgroup.normalClosure_empty,
      Subgroup.mem_bot])
  refine tm2Decidable_iff_computablePred.mpr ((tm2Decidable_iff_computablePred.mp hm).of_eq ?_)
  intro p
  change PresentedGroup.mk _ (FreeGroup.mk p.1) = PresentedGroup.mk _ (FreeGroup.mk p.2) ↔ _
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, PresentedGroup.mk_eq_one_iff,
    Set.range_eq_empty, Subgroup.normalClosure_empty, Subgroup.mem_bot, mul_inv_eq_one]

-- A generator differs from the empty word in the free group but not when imposed as a relator.
example :
    let x := FreeGroup.mk ([(0, true)] : Word 2)
    x ≠ 1 ∧ PresentedGroup.mk {x} x = PresentedGroup.mk {x} (FreeGroup.mk []) := by
  intro x
  rw [← FreeGroup.one_eq_mk, map_one]
  exact ⟨FreeGroup.of_ne_one _, PresentedGroup.one_of_mem (Set.mem_singleton _)⟩
