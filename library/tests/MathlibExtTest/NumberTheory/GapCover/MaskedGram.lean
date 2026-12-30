/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.MaskedGram
import Mathlib.Tactic

open Finset MathlibExt.NumberTheory.GapCover

example (x y : ℝ) : pairFactor (false, true) x y = y := by simp [pairFactor]

-- The empty mask and the two singleton masks survive, but their union exceeds three.
example (X Y : Bool → ℝ) :
    masked (fun b => if b then 3 else 2) 3 X * masked (fun b => if b then 3 else 2) 3 Y =
      ∑ s ∈ pairedMasks (fun b => if b then 3 else 2) 3,
        ∏ i, pairFactor (s i) (X i) (Y i) :=
  masked_mul _ _ _ _

example (X : Unit → ℝ) (hX : |X ()| ≤ 2) : |masked (fun _ => 2) 2 X| ≤ 4 := by
  let : ∀ _ : Unit, Fact (Nat.Prime 2) := fun _ => ⟨by decide⟩
  simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using abs_masked_le (fun _ => 2) (fun _ _ _ => Subsingleton.elim ..) 2 X
    (fun i => by simpa using hX)
