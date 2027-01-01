/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Grid

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example : WellFormed (Board.write 1 2 (0, 0) (0, 1) fun p => (p.2 + 2, 0)) := by
  apply Board.wellFormed (by decide) (by decide) (by decide)
  rintro ⟨a, b⟩ ha hb
  simp only [Prod.mk.injEq] at *
  omega

-- Eastward motion preserves the row, but changing the row or wire role changes the label.
example : stripe 0 (1, 2) 4 = stripe 0 (1, 3) 4 ∧ stripe 0 (1, 2) 4 ≠ stripe 0 (2, 2) 4 ∧
    stripe 0 (1, 2) 4 ≠ stripe 1 (1, 2) 4 := by decide
