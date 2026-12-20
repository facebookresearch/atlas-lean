/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PokerNim

open MathlibExt.GameTheory.PokerNim

example : Move ⟨[2], 3, 4⟩ ⟨[5], 4, 0⟩ := Move.put (hs := [2]) 0 3 (by decide) (by decide)

-- Empty heaps with chips still in hand need not be terminal, but the zero nim-sum still loses.
example : ForcesWin false ⟨[0, 0], 6, 2⟩ := (nim_sum_outcome _).1 (by decide)

example : ForcesWin true ⟨[2, 5], 0, 9⟩ := (nim_sum_outcome _).2 (by decide)
