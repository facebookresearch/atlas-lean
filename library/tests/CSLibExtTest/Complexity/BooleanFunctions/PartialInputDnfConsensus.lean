/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.PartialInputDnfConsensus
public meta import CSLibExt.Complexity.BooleanFunctions.PartialInputDnfConsensus

open CubeConsensus
private def pos : Unit → Option Bool := fun _ => some true
private def neg : Unit → Option Bool := fun _ => some false
example : ¬Covered {pos,neg} (fun _ => none) := by simp [Covered,Fits,pos,neg]
example : ∀ x : Unit → Bool,Covered {pos,neg} (fun i => some (x i)) := by
  intro x; cases h : x () with
  | true => exact ⟨pos,by simp,by intro i; cases i; simp [pos,h]⟩
  | false => exact ⟨neg,by simp,by intro i; cases i; simp [neg,h]⟩
private def emptyTerm : Unit → Option Bool := fun _ => none
example (u : Unit → Option Bool) : Covered {emptyTerm} u :=
  ⟨emptyTerm,by simp,by simp [emptyTerm,Fits]⟩
