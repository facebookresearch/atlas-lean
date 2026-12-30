/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.BlankTrees

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse
open Tile BlankTrees

-- The tile immediately west of the lead attaches to the lead's spare west rim.
example : touch (· = dilate (64, 0)) (put (772, 5) 0 (rimBlock 1 60)) 1 ∧
    touch (· = dilate (64, 0)) (put (773, 5) 0 (rimBlock 3 (-60))) 3 := by
  exact ⟨.inl ⟨by decide, rfl⟩, .inr ⟨by unfold Plan.Within; decide, by decide, rfl⟩⟩

-- No bond crosses the patch boundary, even if the mask is false beyond it.
example : ¬touch (fun _ => False) (put (0, 0) 0 (rimBlock 3 (-60))) 3 := by
  unfold touch Plan.Within
  decide
