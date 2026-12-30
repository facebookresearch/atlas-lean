/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Coordinates

open MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

-- For two variables the central stage has no active gates.
example (p : ℕ → Option Bool) :
    (sweep p 0 2).cell (109 * 2 + 47) 79 = laneAt 79 := by
  rw [sweep_cell p 0 2 2 47 79 (by decide) (by decide) (by decide)]
  rfl

-- The final stage swaps on lanes zero and one independently of the signs.
example (p : ℕ → Option Bool) :
    (sweep p 0 2).cell (109 * 4 + 10) 63 = (gate none).cell 10 63 := by
  rw [sweep_cell p 0 2 4 10 63 (by decide) (by decide) (by decide)]
  rfl
