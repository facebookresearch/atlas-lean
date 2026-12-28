/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.BlockSpliceWelfare
import Mathlib.Tactic

open MathlibExt.GameTheory.BlockSpliceWelfare

example : splice (fun i : Bool => i) id (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
    (fun _ => rfl) {true} true = true := by simp [splice]

-- Two different block-respecting bijections on `Fin 4` with blocks {0, 1} and {2, 3}:
-- the identity and `sw`, which swaps inside each block. With `S` the first block only, the
-- recombination follows `sw` on the first block and the identity on the second.
private def blk (i : Fin 4) : ℕ := i.val / 2
private def sw : Fin 4 ≃ Fin 4 := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
private theorem sw_blk : ∀ i, blk (sw i) = blk i := by decide

example : splice blk blk (Equiv.refl _) sw (fun _ => rfl) sw_blk {0} 0 = 1 ∧
    splice blk blk (Equiv.refl _) sw (fun _ => rfl) sw_blk {0} 1 = 0 ∧
    splice blk blk (Equiv.refl _) sw (fun _ => rfl) sw_blk {0} 2 = 2 ∧
    splice blk blk (Equiv.refl _) sw (fun _ => rfl) sw_blk {0} 3 = 3 := by
  decide
