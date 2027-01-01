/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.GridMap

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Stamp

-- The cut replaces just the two northern corners in the first patch.
example (paint : Location → Point → Paint) (b : List Bool) (m n : ℕ) :
    (sheet paint).ink (locatePatch m n b 0 0) (sheet paint).s = (2, 2) := by
  simp [Sheet.ink, locatePatch]
  rfl
