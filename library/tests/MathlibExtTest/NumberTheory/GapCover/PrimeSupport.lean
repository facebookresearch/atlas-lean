/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.PrimeSupport
import Mathlib.Tactic

open Finset MathlibExt.NumberTheory.GapCover

private def p (b : Bool) := if b then 3 else 2

private instance (b : Bool) : Fact (p b).Prime := ⟨by cases b <;> decide⟩

example : (masks p 3).card ≤ 3 :=
  card_masks_le p (by intro i j; cases i <;> cases j <;> decide) 3

example : (fun b : Bool => (b, !b)) ∈ pairedMasks p 3 := by
  rw [mem_pairedMasks]
  norm_num [maskProd, Fintype.prod_bool, p]

example : (fun _ : Bool => (true, false)) ∉ pairedMasks p 5 := by
  rw [mem_pairedMasks]
  norm_num [maskProd, Fintype.prod_bool, p]

example (s : Bool → Bool × Bool) (hs : s ∈ pairedMasks p 3) :
    ∏ i ∈ used s, p i ≤ 9 :=
  used_prod_le p hs
