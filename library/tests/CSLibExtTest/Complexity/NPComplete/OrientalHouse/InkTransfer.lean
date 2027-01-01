/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.InkTransfer

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- Even on the cut track of a width-one switch, the first corner past
-- the contact lies on neither a spur nor an outlet.
example (hi : (1 : ℕ) ≤ 6) :
    let x := (Core.sewing 1 true).seams.contour (Core.mark hi true 0)
    ∀ j, x ≠ Core.port hi true j ∧ ¬Core.Spur j true x.1.val := by
  obtain ⟨_, rule⟩ := InkTransfer.core_pre
  obtain ⟨first, next⟩ := rule 1 le_rfl hi true
  exact fun j => ((next _ (first 0)).1 j).2
