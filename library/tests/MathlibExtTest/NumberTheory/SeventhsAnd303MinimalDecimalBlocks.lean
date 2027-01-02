/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SeventhsAnd303MinimalDecimalBlocks

open MetaMathlibExt
open scoped Fin.NatCast

example : ¬Function.Periodic (fun n : ℕ ↦ (![0,9,2,4] : Fin 4 → Fin 10) n) 2 := by
  have H := ((sevenths_and_303_minimal_decimal_blocks.2.1 1).2 2).mp
  exact fun h ↦ (by decide : ¬4 ∣ 2) (H h)
