/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public meta import Lean.Elab.Tactic.ElabTerm

/-!
# A tactic for budgeted specifications

`wp_apply e` applies a specification rule like `apply`, but does not add as goals the natural
metavariables that other new goals depend on, such as the step budget of the second half of a
sequence. Those metavariables are assigned later, when the remaining goals are proved, so the
proof keeps a single active goal at a time.
-/

public meta section

namespace Cslib.Complexity.BinReg

open Lean Elab Tactic Meta

/-- `wp_apply e` applies `e` like `apply`, but leaves the natural metavariables that other new
goals depend on, such as step budgets, to later unification instead of adding them as goals. -/
elab "wp_apply " e:term : tactic => withMainContext do
  let val ← instantiateMVars (← elabTermForApply e)
  let gs ← (← getMainGoal).apply val
  Term.synthesizeSyntheticMVarsNoPostponing
  let gs' ← gs.filterM fun m => do
    if (← m.isAssigned) then return false
    unless (← m.getKind).isNatural do return true
    let dep ← gs.anyM fun o => do
      if o == m then return false
      return (← instantiateMVars (← o.getType)).hasAnyMVar (· == m)
    return !dep
  replaceMainGoal gs'

end Cslib.Complexity.BinReg
