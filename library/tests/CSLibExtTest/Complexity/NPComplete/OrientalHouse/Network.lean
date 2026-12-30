/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Network

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

private def leaf : Network Bool where
  rot := Equiv.refl _
  mate := Bool.not
  gate := id
  pair := Bool.not_not
  flip := by decide
  stay := by decide
  small := by decide
  isolated _ _ _ h _ _ := h.eq_of_left rfl
  connected p _ flip a ha b := by
    cases a <;> cases b
    · exact ha
    · exact flip _ ha
    · exact flip _ ha
    · exact ha

-- A single connection ending at a unary gate admits a true signal.
example : ∃ v, leaf.net.Consistent v ∧ leaf.net.Exact v := by
  apply leaf.feasible_iff.mp
  exact ⟨fun _ => true, fun _ => rfl, by rintro (_ | _) <;> simp [Network.Local, leaf]⟩
