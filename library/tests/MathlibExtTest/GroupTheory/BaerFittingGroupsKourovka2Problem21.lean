/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BaerFittingGroupsKourovka2Problem21

/-!
# Tests for the distinction between Baer and Fitting groups
-/

open MathlibExt.GroupTheory.BaerFittingGroupsKourovka2Problem21Wanted
open MathlibExt.GroupTheory.NilpotentThreeConjugatesFittingKourovka17Problem40Wanted
  (fittingSubgroup)

example : IsBaerGroup (Multiplicative (ZMod 2)) ∧ IsFittingGroup (Multiplicative (ZMod 2)) := by
  constructor
  · intro g
    exact (inferInstance : (Subgroup.zpowers g).Normal).isSubnormal
  · apply top_unique
    change ⊤ ≤ fittingSubgroup _
    unfold fittingSubgroup
    exact le_iSup_of_le ⊤ (le_iSup_of_le Subgroup.normal_top (le_iSup_of_le inferInstance le_rfl))

example : ∃ (G : Type) (inst : Group G), letI := inst
    (IsBaerGroup G ∧ ¬ IsFittingGroup G) ∨ (IsFittingGroup G ∧ ¬ IsBaerGroup G) := by
  classical
  by_contra h
  apply baerGroupsIffFittingGroups_refuted
  intro G inst
  have hn : ¬ ((IsBaerGroup G ∧ ¬ IsFittingGroup G) ∨
      (IsFittingGroup G ∧ ¬ IsBaerGroup G)) := fun hd ↦ h ⟨G, inst, hd⟩
  tauto
