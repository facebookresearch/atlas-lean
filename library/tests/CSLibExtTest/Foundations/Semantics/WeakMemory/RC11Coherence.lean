/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.WeakMemory.RC11Coherence
import Mathlib.Data.Fintype.Fin

/-!
# A read of an older value after a read of a newer one
-/

namespace Cslib.Semantics.WeakMemory.RC11.Tests

open Relation

-- Writes 0 and 2 feed reads 1 and 3. Optionally sequence read 3 before read 1.
private def sample (backwards : Bool) : Execution (Fin 1) Bool false 4 where
  lab e := if e = 0 then .write .na 0 false else if e = 2 then .write .rlx 0 true
    else .read .rlx 0 (e == 3)
  legal := by decide
  init _ := 0
  init_lab := by decide
  sb a b := (a = 0 ∧ b ≠ 0) ∨ (backwards ∧ a = 3 ∧ b = 1)
  sb_irrefl := by cases backwards <;> decide
  sb_trans := by cases backwards <;> decide
  init_sb := by cases backwards <;> decide
  rmw _ _ := False
  rmw_spec := fun _ _ h => h.elim
  rf a b := (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3)
  rf_spec := by decide
  rf_unique := by decide
  mo a b := a = 0 ∧ b = 2
  mo_spec := by unfold Label.SameLoc; decide
  mo_irrefl := by decide
  mo_trans := by decide
  mo_total := by unfold Label.SameLoc; decide

-- From the first read, cross to write 2 by reads-before, then to read 3.
example : (sample true).eco 1 3 := by
  apply ((sample true).eco_iff _ _).mpr
  exact .inr (.inr (.inr (.inr ⟨2, ⟨0, .inl ⟨rfl, rfl⟩, rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩)))

-- The added edge violates COHERENCE-RR.
example : ¬Std.Irrefl (Comp (sample true).hb (ReflGen (sample true).eco)) := by
  intro h
  obtain ⟨_, _, _, _, _, hrr⟩ := (sample true).coherence_iff.mp h
  exact hrr.irrefl 0 ⟨2, ⟨rfl, rfl⟩, 3, .inr ⟨rfl, rfl⟩, 1,
    .single (.inl (.inr ⟨rfl, rfl, rfl⟩)), .inl ⟨rfl, rfl⟩⟩

-- With no ordering between the reads, only initialization can happen before an event.
example : Std.Irrefl (Comp (sample false).hb (ReflGen (sample false).eco)) := by
  have he : (sample false).hb = (sample false).sb := by
    funext a b
    apply propext
    constructor
    · intro h
      have step : ∀ x y, ((sample false).sb ⊔ (sample false).sw) x y → (sample false).sb x y := by
        rintro x y (hs | hw)
        · exact hs
        · exact False.elim ((show ∀ i, ¬ Mode.rel.atLeast ((sample false).lab i).mode by
            unfold sample
            decide) x ((sample false).sw_source hw))
      induction h with
      | single e => exact step _ _ e
      | tail _ e ih => exact (sample false).sb_trans _ _ _ ih (step _ _ e)
    · exact fun h => .single (.inl h)
  apply (sample false).coherence_iff.mpr
  rw [he]
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩ <;>
    dsimp only [sample, Comp, Function.swap] <;> decide

#print axioms Cslib.Semantics.WeakMemory.RC11.Execution.eco_iff
#print axioms Cslib.Semantics.WeakMemory.RC11.Execution.coherence_iff

end Cslib.Semantics.WeakMemory.RC11.Tests
