/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HPFoldingHardness
import CSLibExt.Complexity.NPComplete.HPFolding.Reduction
import CSLibExt.Complexity.NPComplete.HPFolding.Pack
import CSLibExt.Complexity.NPComplete.HPFolding.Place

/-!
# Tests for square-lattice HP hardness
-/

namespace CSLibExtTest.Complexity.NPComplete.HPFoldingHardness

open MetaMathlibExt.Complexity.NPComplete.HPFolding
open Strips

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (hpFoldingDec 2) :=
  satDec_polyManyOneRed_hpFolding2D

-- Counts for the smallest positive bin count. No enumeration of the square is required.
private def sample : Data := ⟨1, 4, [1, 1, 1, 1]⟩

example : sample.tour 1 = [0, sample.weight 1, 0, 0, 0, 0] := by decide +kernel
example : sample.bins = 3 ∧ sample.visits = 24 ∧ sample.pad = 312 := by decide +kernel
example : sample.room 0 = 0 ∧ sample.room 1 = 4 * sample.weight 1 ∧ sample.room 2 = 0 := by
  decide +kernel
example : sample.frame = [2, sample.roof 2, 2, sample.roof 1, 2, sample.roof 0, 2] := by
  decide +kernel

example : HPFoldingFeasible 2 sample.problem := by
  apply pack
  · constructor <;> decide +kernel
  · refine ⟨fun _ => ⟨0, by decide⟩, ?_, ?_⟩ <;> decide +kernel

example : ¬ HPFoldingFeasible 2 ([], 1) := by
  rintro ⟨f, _, h⟩
  have e : (contacts 2 [] f).card = 0 := by simp [contacts]
  change 1 ≤ (contacts 2 [] f).card at h
  omega

end CSLibExtTest.Complexity.NPComplete.HPFoldingHardness
