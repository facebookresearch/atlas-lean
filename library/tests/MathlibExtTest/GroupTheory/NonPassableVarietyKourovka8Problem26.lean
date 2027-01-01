/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NonPassableVarietyKourovka8Problem26

open MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Wanted
  (IsFullyInvariant)
open MathlibExt.GroupTheory.NonPassableVarietyKourovka8Problem26Wanted

-- The variety of trivial groups, whose laws are all words, is passable: its only chain of
-- subvarieties is itself.
private theorem isPassable_top : IsPassable ⊤ := by
  refine ⟨{⊤}, ?_, Set.pairwise_singleton _ _, fun D hD _ hC => ?_, fun D hD hne => ?_⟩
  · rintro U rfl
    exact ⟨fun _ => le_top, le_rfl⟩
  · exact Set.Subset.antisymm (fun U hU => top_le_iff.1 (hD U hU).2) hC
  · obtain ⟨U, hU⟩ := hne
    exact ⟨U, hU, fun U' hU' => ((hD hU').trans (hD hU).symm).le⟩

-- So the theorem supplies a variety with a nontrivial group.
example : ∃ V : Subgroup (FreeGroup ℕ), IsFullyInvariant V ∧ V ≠ ⊤ ∧ ¬ IsPassable V := by
  obtain ⟨V, hV, hp⟩ := nonPassableVarietyExists_holds
  exact ⟨V, hV, fun h => hp (h ▸ isPassable_top), hp⟩
