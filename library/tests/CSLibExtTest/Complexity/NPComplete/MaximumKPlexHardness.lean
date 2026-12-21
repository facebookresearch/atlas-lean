/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaximumKPlexHardness

/-! # Tests for SAT to MAXIMUM K-PLEX -/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumKPlex

open BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (maximumKPlexDec 1) :=
  satDec_polyManyOneRed_maximumKPlex 1 le_rfl

-- Even an empty graph has a clique of size zero. Its image must have positive target size.
example : convertFields 2 (bitEncode ((0, [], 0, 0) : ℕ × List (ℕ × ℕ) × ℕ × ℕ)) =
    bitEncode ((1, [], 1) : MaximumKPlexInstance) := by
  rw [convert_eq (by decide : 1 ≤ 2)]
  rfl

-- The zero-vertex no-instance used for malformed inputs keeps its graph empty.
example : convertFields 3 (bitEncode ((0, [], 1, 0) : ℕ × List (ℕ × ℕ) × ℕ × ℕ)) =
    bitEncode ((0, [], 3) : MaximumKPlexInstance) := by
  rw [convert_eq (by decide : 1 ≤ 3)]
  rfl

-- An edge becomes a complete bipartite graph between the two pairs of copies.
example : convertFields 2 (bitEncode ((2, [(0, 1)], 2, 1) : ℕ × List (ℕ × ℕ) × ℕ × ℕ)) =
    bitEncode ((16, [(4, 12), (4, 13), (5, 12), (5, 13)], 4) : MaximumKPlexInstance) := by
  rw [convert_eq (by decide : 1 ≤ 2)]
  rfl

end MetaMathlibExt.Complexity.NPComplete.MaximumKPlex
