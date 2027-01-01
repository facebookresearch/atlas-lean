/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TimedTapeHeadCoverNumber
public meta import CSLibExt.Computability.Machines.TimedTapeHeadCoverNumber

import Mathlib.Tactic

open HeadCover
example : LipschitzWith 1 (fun t : Int => t+7) := by
  apply LipschitzWith.mk_one
  intro s t
  simp [Int.dist_eq]
example : ¬LipschitzWith 1 (fun t : Int => 2*t) := by
  intro h
  have bound := h.dist_le_mul 1 0
  rw [Int.dist_eq, Int.dist_eq] at bound
  norm_num at bound
private def addr (i : Bool) : Int := if i then 4 else 0
example : ¬Serves (fun _ : Bool => (0:Int)) addr 1 := by
  rintro ⟨f,_,all'⟩; obtain ⟨i,l⟩ := all' false; obtain ⟨j,r⟩ := all' true
  have e : i=j := Subsingleton.elim ..; rw [e] at l; simp [addr] at l r; omega
example : Serves (fun _ : Bool => (0:Int)) addr 2 := by
  refine ⟨fun j _ => if j.val=0 then 0 else 4,fun _ => LipschitzWith.mk_one (fun _ _ => by simp),?_⟩
  intro i; cases i; exact ⟨0,rfl⟩; exact ⟨1,rfl⟩
