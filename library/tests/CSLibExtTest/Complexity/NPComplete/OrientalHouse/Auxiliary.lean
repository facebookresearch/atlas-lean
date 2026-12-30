/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Auxiliary

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

private def pairNet : Net Bool where
  sig := Equiv.refl _
  gate := Equiv.swap true false
  small := by decide
  isolated := by
    intro a b h _ _
    exact h.eq_of_left rfl
  connected := by
    intro p _ h a ha b
    cases a <;> cases b
    · exact ha
    · exact h _ ha
    · exact h _ ha
    · exact ha

example (v : Bool → Bool) :
    (∃ s, OneOrbit (pairNet.route (v := v) (fun _ => rfl) s)) ↔ v true ≠ v false := by
  have hv : pairNet.Consistent v := fun _ => rfl
  refine (pairNet.solvable_iff hv).trans ?_
  have same (a b) : pairNet.gate.SameCycle a b := by
    cases a <;> cases b
    · exact .rfl
    · exact (Equiv.Perm.SameCycle.refl pairNet.gate false).apply_right
    · exact (Equiv.Perm.SameCycle.refl pairNet.gate true).apply_right
    · exact .rfl
  simp only [Net.Exact, same, true_and, forall_const, ExistsUnique, Bool.exists_bool,
    Bool.forall_bool]
  cases v true <;> cases v false <;> decide
