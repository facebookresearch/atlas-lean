/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.Caterpillar

/-!
# Tests for the caterpillar tree shape

The caterpillar with three leaves has the spine edge `0 → 1`, the one-vertex caterpillar has
no loop at its root, and the caterpillar with three leaves has three leaves.
-/

open Digraph

namespace MathlibExtTest.Combinatorics.Digraph.Caterpillar

example : (caterpillar 3).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide

example : ¬ (caterpillar 1).Adj ⟨0, by decide⟩ ⟨0, by decide⟩ := by decide

example : (caterpillar 3).leaves.card = 3 := by decide

example : (caterpillarRoot 3 (by decide) : ℕ) = 0 := rfl

end MathlibExtTest.Combinatorics.Digraph.Caterpillar
