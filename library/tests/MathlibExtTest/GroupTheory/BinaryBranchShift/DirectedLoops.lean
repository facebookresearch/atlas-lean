/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.DirectedLoops

/-! A bouquet containing a swap and two directed loops. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter Diagram

private def bouquet : Diagram Unit Letter := ⟨fun _ => (), fun _ => (), id⟩

private theorem full : bouquet.Full := by
  rintro ⟨i, j, k⟩ f hf
  have ha := hf a
  have hb := hf b
  have hc := hf c
  simp_all [mark, bouquet, Letter.bit, zeroBits]

example : TwoLoops (bouquet.loops ()) := by
  obtain ⟨f, h⟩ := Spans.realized (G := bouquet) (u := ()) (fun _ => ⟨[], .nil _⟩)
  exact ⟨f (), f (), h d, Or.inl (h b)⟩

example (hp : ∀ H, Flips H → TwoLoops H → Tame H) : Tame (bouquet.loops ()) := by
  obtain ⟨_, h⟩ := Spans.realized (G := bouquet) (u := ()) (fun _ => ⟨[], .nil _⟩)
  exact of_full Tame (fun _ _ => Tame.join) hp full h
