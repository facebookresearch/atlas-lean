/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.NonAbelianVarietyElementaryTheoryKourovka4Problem63
import Mathlib.GroupTheory.Perm.Basic

open MathlibExt.GroupTheory.NonAbelianVarietyElementaryTheoryKourovka4Problem63Wanted
open MathlibExt.GroupTheory.FormationVarietyPGroupsKourovka11Problem21Wanted (SatisfiesLaws)

example : ¬ ComputablePred (elementaryTheory ∅) := by
  intro h
  apply existsNonAbelianVarietyWithDecidableTheory_refuted
  refine ⟨∅, ⟨Equiv.Perm (Fin 3), inferInstance, by simp [SatisfiesLaws],
    Equiv.swap 0 1, Equiv.swap 1 2, ?_⟩, h⟩
  intro he
  have e := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) he
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at e
