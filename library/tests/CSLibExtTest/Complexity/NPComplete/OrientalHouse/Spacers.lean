/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Spacers

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- The first spacer of an ordinary wire is strictly between the signal
-- at zero and the first binary gate, so it cannot itself be a node.
example (t : ℕ) (h : t ≤ 4) :
    let r : Tile.Run := ⟨(0, 0), (1, 0)⟩
    r.node ⟨false, false, false⟩ t ≠ r.locate 1 := by
  intro r
  refine Tile.Run.no_node (r := r) (w := ⟨false, false, false⟩) (j := 0) (by rfl) ?_ t h
  unfold Tile.Run.Gap r
  decide
