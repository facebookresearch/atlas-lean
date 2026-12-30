/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Emit
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded Emit

example : Cslib.Complexity.Karp.hamVars [[(10,true), (3,true), (10,true)]] = [3,10] := by decide

example : code [(5,false), (5,false), (5,false)] 5 = 2 := by decide

example : Kernel.KernelFeasible (array []).graph := by
  apply (array_iff (p := (0, [])) (by simp [MonotoneThreeSat.WellFormed])).mpr
  exact ⟨[], rfl, by simp⟩

example : ¬ WellFormed (reduce (2, [[(0,true), (0,false), (1,true)]])) := by
  have h : ¬ MonotoneThreeSat.WellFormed (2, [[(0,true), (0,false), (1,true)]]) := by
    intro he
    rcases (he _ List.mem_cons_self).2.2 with ht | hf
    · exact Bool.false_ne_true (ht (0,false) (by simp))
    exact Bool.false_ne_true (hf (0,true) (by simp)).symm
  simp [reduce, h, WellFormed, Kernel.WellFormed]
