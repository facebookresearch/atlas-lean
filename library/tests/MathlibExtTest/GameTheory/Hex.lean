/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Hex

open MathlibExt.GameTheory.Hex

-- In this 2×2 position the only blue crossing uses the diagonal hex adjacency.
private def diagonal (p : Cell) : Bool := decide (p.1 + p.2 = 1)

example : Crossing 1 diagonal true := by
  have a : Chain 1 diagonal true (0, 1) := .start _ (by decide) (by decide) rfl rfl
  exact ⟨(1, 0), a.step _ (by decide) (by decide) rfl (by unfold Adjacent; decide), rfl⟩

-- With only one cell, the sides meet at the cell itself; no adjacency step is needed.
example : Crossing 0 (fun _ => false) false :=
  ⟨(0, 0), .start _ (by decide) (by decide) rfl rfl, rfl⟩
