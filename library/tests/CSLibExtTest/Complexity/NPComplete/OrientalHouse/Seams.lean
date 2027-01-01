/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Seams

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Block

private def row : Sewing := ⟨fun p => p.2 = 0, fun p q => q = p + delta 1⟩

example : row.Used ⟨(1, 0), rfl⟩ 3 :=
  ⟨rfl, .inr rfl⟩

example : ¬row.Used ⟨(1, 0), rfl⟩ 2 := by
  intro h
  exact (by decide : (1 : ℤ) ≠ 0) h.1
