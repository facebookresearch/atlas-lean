/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Network

/-! # Tests for the exact-one network predicate -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

private def gateAt (b : Bool) : Tile := ⟨(if b then 2 else 0, 0), 0, .we⟩

-- Signals at x = -1, 1 and 3. The two binary gates share the middle signal.
example : Linked gateAt where
  connected v hv i j a b := by
    have left := hv false
    have right := hv true
    cases i <;> cases j
    · exact left a b
    · exact (left a ⟨1, by decide⟩).trans (right ⟨0, by decide⟩ b)
    · exact (right a ⟨0, by decide⟩).trans (left ⟨1, by decide⟩ b)
    · exact right a b
  isolated _ _ _ _ h := (h rfl).elim

example : ∀ i, (gateAt i).accepts (fun x => decide (x.1 = 1)) := by
  intro i
  cases i
  · refine ⟨⟨1, by decide⟩, by decide, ?_⟩
    decide
  · refine ⟨⟨0, by decide⟩, by decide, ?_⟩
    decide

example : ¬ (gateAt false).accepts (fun _ => true) := by
  rintro ⟨j, _, h⟩
  have he := (h ⟨0, by decide⟩ rfl).trans (h ⟨1, by decide⟩ rfl).symm
  exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val he)
