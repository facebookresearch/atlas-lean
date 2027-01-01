/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Blocks

open MetaMathlibExt.Complexity.NPComplete.Tatamibari

example (s : Slots) (r x : ℕ) (a b : Bool)
    (out : Block.Reads s r x true [none, some a])
    (inp : Block.Reads s (r + 1) x false [none, some b]) : a = b := by
  simpa using out.agree inp rfl

example (p q : Block) (h : p.width = q.width)
    (hp : p.Realizes fun u v => ∃ b, u = [some b] ∧ v = [some (!b)])
    (hq : q.Realizes fun u v => ∃ b, u = [some b] ∧ v = [some (!b)]) :
    (p.stack q).Realizes fun u v => ∃ b, u = [some b] ∧ v = [some b] := by
  apply (hp.stack hq h (by rintro _ _ _ _ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩; rfl)).congr
  intro u v
  constructor
  · rintro ⟨m, ⟨a, rfl, rfl⟩, ⟨b, eq, rfl⟩⟩
    simp at eq
    exact ⟨a, rfl, by simp [← eq]⟩
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨_, ⟨a, rfl, rfl⟩, !a, rfl, by simp⟩
