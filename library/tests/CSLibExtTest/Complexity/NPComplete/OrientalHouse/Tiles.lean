/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Tiles

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile

-- An elbow is allowed but a crossing, a T with an unsplit bar and an overlap are not.
example :
    let r : Run := ⟨(-1, 0), (1, 0)⟩
    r.compatible ⟨(1, 0), (1, 2)⟩ ∧ ¬ r.compatible ⟨(0, -1), (0, 1)⟩ ∧
    ¬ r.compatible ⟨(0, 0), (0, 1)⟩ ∧ ¬ r.compatible ⟨(0, 0), (1, 0)⟩ := by decide

-- Numbering increases clockwise, so the west and east offsets have opposite signs.
example : terminal (-90) 20 = (-260, -20) ∧ terminal 90 20 = (260, 20) := by decide
