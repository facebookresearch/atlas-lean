/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.NonAbelianVarietyElementaryTheoryKourovka4Problem63.Support
import Mathlib.GroupTheory.Perm.Basic

open Cslib.GroupInterpretation
open MathlibExt.GroupTheory.FormationVarietyPGroupsKourovka11Problem21Wanted (SatisfiesLaws)

example : ∃ (G : Type) (_ : Group G), SatisfiesLaws ∅ G ∧ Nonempty (Coeff G) := by
  apply exists_coeff (B := Equiv.Perm (Fin 3)) (u := Equiv.swap 0 1) (v := Equiv.swap 1 2)
  · simp [SatisfiesLaws]
  · intro h
    have he := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at he

example {B : Type} [Group B] {W : Set (FreeGroup ℕ)} (h : SatisfiesLaws W B) :
    SatisfiesLaws W (⊤ : Subgroup (Empty → B)) := laws_power h _
