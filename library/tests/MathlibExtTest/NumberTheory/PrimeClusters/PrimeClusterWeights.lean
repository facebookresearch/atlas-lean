/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClusters.PrimeClusterWeights

open MathlibExt.NumberTheory.PrimeClusters Finset

-- A single active prime and one shift. The two values on a full period are unequal.
example : clusterWeight {2} 2 2 1 (fun _ : Unit ↦ 0) 0 = 1 / 4 := by
  have hs : shortSubsets {2} 2 = {∅, {2}} := by decide
  have ha : activeSlots 2 (fun _ : Unit ↦ (0 : Fin 1)) 2 = {()} := by decide
  have hh : hitSlot (fun _ : Unit ↦ 0) 2 0 = some () := by
    unfold hitSlot
    split
    · rfl
    · rename_i hn; exact (hn ⟨(), by simp⟩).elim
  norm_num [clusterWeight, hs, profileWeight, scaleWeight, ha, hh, shiftFactor]

example : clusterWeight {2} 2 2 1 (fun _ : Unit ↦ 0) 1 = 9 / 4 := by
  have hs : shortSubsets {2} 2 = {∅, {2}} := by decide
  have ha : activeSlots 2 (fun _ : Unit ↦ (0 : Fin 1)) 2 = {()} := by decide
  have hh : hitSlot (fun _ : Unit ↦ 0) 2 1 = none := by
    simp [hitSlot]
  norm_num [clusterWeight, hs, profileWeight, scaleWeight, ha, hh, shiftFactor]
