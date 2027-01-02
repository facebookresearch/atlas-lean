/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryWindowLevelSwitchDistance
import Mathlib.Tactic

open InformationTheory

-- A single terminal count can conceal a marked-cell switch within price three.
private def refBit (i : ℕ) : ℤ := if i%2=0 then 0 else 1
private def price (i : ℕ) : ℕ := if i=0 then 2 else if i=1 then 5 else 1

example : ∃ y : ℕ → ℤ,(∀ i < 4,y i=0 ∨ y i=1) ∧ (∑ i∈Finset.range 4,y i)=2 ∧
    y 0≠refBit 0 ∧ (∑ i∈Finset.range 4,if refBit i=y i then 0 else price i)≤3 := by
  have h := (binary_window_level_switch_distance 4 0 (by decide) refBit
    (fun i _ => by dsimp [refBit]; split_ifs <;> simp) (fun l r => l=0 ∧ r=4) price 3).2
  let k := fun j : ℕ => if j∈Set.Icc 1 3 then (1:ℤ) else 0
  obtain ⟨y,⟨bits,sums⟩,ne,cost⟩ := h.mpr ⟨k,fun j _ => by dsimp [k]; split_ifs <;> simp,
    fun l r _ _ e => by obtain ⟨rfl,rfl⟩ := e; decide,by
      intro i hi; interval_cases i <;> norm_num [k,refBit,Set.mem_Icc],by decide,by
      norm_num [k,price,refBit,Finset.sum_range_succ,Set.mem_Icc]⟩
  have z := sums 0 4 (by decide) (by decide) ⟨rfl,rfl⟩
  refine ⟨y,bits,?_,ne,cost⟩; simpa [Finset.sum_range_succ,refBit] using z
