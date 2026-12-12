/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.SharedQueryOppositeLeafRadius
public meta import CSLibExt.Complexity.BooleanFunctions.SharedQueryOppositeLeafRadius

open LeafRadius StatMech.OSSS StatMech.OSSS.DecisionTree
private def t : DecisionTree Bool := node false (node false (leaf true) (leaf true)) (leaf false)
#guard (paths true t).card == 2
#guard t.eval (fun _ => false) == false
#guard distance (fun _ : Bool => 3) (fun _ => false) id == 3
example : ¬∃ y : Bool → Bool,t.eval y=true ∧ distance (fun _ => 3) (fun _ => false) y≤2 := by
  intro h; obtain ⟨s,m,ok,c⟩ := ((radius (fun _ => 3) (fun _ => false) t true).2.1 2).1 h
  have opts : s=[(false,true),(false,false)] ∨ s=[(false,true),(false,true)] := by
    simpa [t,paths] using m
  rcases opts with rfl|rfl
  · exact ok false ⟨by decide,by decide⟩
  · revert c; decide
