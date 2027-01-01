/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.SharedInputRelaxationConflictSets
public meta import CSLibExt.Complexity.BooleanFunctions.SharedInputRelaxationConflictSets

open InputTies
private def name (_ : Bool) := ()
private def gate (b : Bool → Bool) := xor (b false) (b true)
example : Allows name gate (fun _ => none) ∅ true := by
  exact ⟨id,by simp,by decide,Finset.disjoint_empty_left _⟩
example : ¬Allows name gate (fun _ => none) Finset.univ true := by
  rw [(criterion name gate (fun _ => none) ∅ true).1]; simp [gate,name]
example : (Finset.univ.filter (fun b : Bool → Bool => gate b=true ∧
    conflicts name b=Finset.univ)).card=2 := by decide
