/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Clause

open MetaMathlibExt.Complexity.NPComplete.Tatamibari

variable {s : Slots} {r x : ℕ}

example (h : s.Hits r x Slots.startGaps) (e : s.Hits r (x + 26) Slots.endGaps) : False := by
  obtain ⟨b, hb⟩ := Slots.clause_satisfied h (.cap e)
  exact List.not_mem_nil hb

example {p b : Bool} (h : s.Hits r x Slots.startGaps) (l : s.Literal r (x + 26) p b)
    (e : s.Hits r (x + 52) Slots.endGaps) : b = p := by
  obtain ⟨z, hz⟩ := Slots.clause_satisfied h (.literal l (.cap e))
  simp at hz
  exact hz.2.symm.trans hz.1

example {a b : Bool} (h : s.Hits r x Slots.startGaps)
    (l : s.Literal r (x + 26) false a)
    (t : s.Hits r (x + 52) (List.replicate 13 2))
    (u : s.Literal r (x + 78) true b)
    (e : s.Hits r (x + 104) Slots.endGaps) : a = false ∨ b = true := by
  obtain ⟨z, hz⟩ := Slots.clause_satisfied h (.literal l (.through t (.literal u (.cap e))))
  simp at hz
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

example : (Slots.auxiliaryGaps false).sum = 26 ∧ (Slots.auxiliaryGaps true).sum = 26 ∧
    (Slots.literalGaps true).sum = 26 ∧ (Slots.literalGaps false).sum = 26 := by decide
