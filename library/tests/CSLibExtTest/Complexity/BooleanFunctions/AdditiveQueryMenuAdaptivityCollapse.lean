/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.AdditiveQueryMenuAdaptivityCollapse
public meta import CSLibExt.Complexity.BooleanFunctions.AdditiveQueryMenuAdaptivityCollapse

open QueryKernel
private def menu (b : Bool) : ZMod 2 →+ ZMod 2 := if b then AddMonoidHom.id _ else 0
example : Separates menu (AddMonoidHom.id _) {true} := by
  intro x h; simpa [menu] using h true (by simp)
example : ¬Separates menu (AddMonoidHom.id _) {false} := by
  intro h; have z := h 1 (by simp [menu]); exact (by decide : (1 : ZMod 2)≠0) z
example : ∃ t : StatMech.OSSS.DecisionTree Bool,
    (∀ x,t.eval (fun i => answer (menu i) x)=answer (AddMonoidHom.id _) x) ∧
    ∀ z : Bool → Bool,t.queried z={true} := by
  apply (budget menu (AddMonoidHom.id _) (fun _ => 1) 1).2.2 {true}
  intro x h; simpa [menu] using h true (by simp)
