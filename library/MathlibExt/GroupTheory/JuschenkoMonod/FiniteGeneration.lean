/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.InfiniteAlternatingGroup
public import Mathlib.GroupTheory.Finiteness
import MathlibExt.GroupTheory.JuschenkoMonod.CylinderInduction
import MathlibExt.GroupTheory.JuschenkoMonod.CylinderPartition

/-! # A finite generating family for the Thue–Morse alternating group

Take one consecutive three-cycle for each realized pattern on the nine coordinates from
`-4` to `4`. These cycles generate all centered cylinder cycles, all consecutive clopen
cycles by partition, and finally the alternating full group.
-/

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Set

/-- The alternating group of the two-sided Thue–Morse shift is finitely generated. -/
public theorem thueMorseAlternatingGroup_fg : Group.FG ThueMorseAlternatingGroup := by
  classical
  let T := restrictedShift thueMorseSubshift 1
  let cylinders := range (fun y => wordCylinder y (-4) 4)
  let D := consecutiveCycle T '' cylinders
  let H := Subgroup.closure D
  apply Group.fg_iff.mpr
  refine ⟨D, ?_, (finite_wordCylinders (-4) 4).image _⟩
  change H = ⊤
  have base (y : thueMorseSubshift.carrier) : consecutiveCycle T (wordCylinder y (-4) 4) ∈ H :=
    Subgroup.subset_closure (mem_image_of_mem _ (mem_range_self y))
  apply alternatingFullGroup_induction_consecutive thueMorseOrbit_injective H
  intro t ha hb
  obtain ⟨k, F, cover, shapes, sepF⟩ := exists_centered_partition t.base t.clopen
  have hc : ∀ V ∈ F, IsClopen V := by
    intro V hV
    obtain ⟨y, rfl⟩ := shapes V hV
    exact wordCylinder_clopen ..
  apply t.gen_mem_of_partition H F cover hc sepF
  intro V hV hsub
  let q := t.restrict V (hc V hV) hsub
  change q.gen ∈ H
  rw [← consecutiveCycle_eq T q ha hb]
  obtain ⟨y, he⟩ := shapes V hV
  change consecutiveCycle T V ∈ H
  rw [he]
  exact consecutiveCycle_centered H base k y

end MathlibExt.GroupTheory.JuschenkoMonod
