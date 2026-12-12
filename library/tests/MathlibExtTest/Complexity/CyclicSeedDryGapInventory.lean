/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Complexity.CyclicSeedDryGapInventory
public meta import MathlibExt.Complexity.CyclicSeedDryGapInventory

open DryGaps ZeroGaps
#guard scan 0 [false,true,false,false,true,false] == ([1,2],1)
#guard render [1,2] 1 == [false,true,false,false,true,false]
#guard ((menu 2 2).filter (fun u => u.sum=2)).card == 3
example : ∃ W : Finset (List Bool),(∀ s,s ∈ W ↔ s.count true=2 ∧ s.count false=3 ∧ safe 2 s) ∧
    W.card=5 := by
  obtain ⟨W,spec,number⟩ := census 1 3 2
  exact ⟨W,spec,number.trans (by decide)⟩
example : ¬safe 2 [false,false,true,false] := by simp [safe,scan]
