/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Regions

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

private def strip : Seams Bool :=
  ⟨Equiv.swap (false, 1) (true, 3), Equiv.swap_apply_self _ _⟩

-- A single contact on the left block also covers the unmarked right block.
example (x : Bool × Fin 4) :
    Orbit.ToMark strip.contour (fun _ : Unit => (false, 0)) () x := by
  have hf : strip.Forest := ⟨fun b => if b then 1 else 0,
    fun b => if b then 3 else 0, by decide⟩
  have hr : strip.Rooted (fun _ : Unit => (false, 0)) := by
    refine ⟨fun b => if b then 1 else 0, ?_⟩
    rintro (_ | _)
    · exact .inl ⟨(), rfl⟩
    · exact .inr ⟨3, by decide⟩
  obtain ⟨⟨⟩, h⟩ := strip.reaches hf hr x
  exact h
