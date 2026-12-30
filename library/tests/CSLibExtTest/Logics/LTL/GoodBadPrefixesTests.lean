/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.LTL.GoodBadPrefixes

/-! # Prefix verdicts for Boolean words and observations of one atom -/

namespace CSLibExtTest.Logics.LTL.GoodBadPrefixes

open Cslib Cslib.LTL Cslib.LTL.Word

private def alwaysTrue : ωLanguage Bool := {w : ωSequence Bool | ∀ n, w n = true}

example : (⊤ : ωLanguage Bool).IsGoodPrefix [] := by simp

example : (⊥ : ωLanguage Bool).IsBadPrefix [] := by simp

example : ¬ alwaysTrue.IsBadPrefix [] ∧ ¬ alwaysTrue.IsGoodPrefix [] := by
  rw [ωLanguage.not_isBadPrefix_iff, ωLanguage.isGoodPrefix_iff]
  refine ⟨⟨ωSequence.const true, fun _ => rfl⟩, fun h => ?_⟩
  exact Bool.false_ne_true (h (ωSequence.const false) 0)

-- The same prefix admits both an accepting continuation and a rejecting one.
example : ¬ alwaysTrue.IsBadPrefix [true] ∧ ¬ alwaysTrue.IsGoodPrefix [true] := by
  rw [ωLanguage.not_isBadPrefix_iff, ωLanguage.isGoodPrefix_iff]
  refine ⟨⟨ωSequence.const true, ?_⟩, fun h => Bool.false_ne_true (h (ωSequence.const false) 1)⟩
  intro n
  cases n <;> rfl

example : alwaysTrue.IsBadPrefix [false] := by
  rw [ωLanguage.isBadPrefix_iff]
  exact fun _ h => Bool.false_ne_true (h 0)

private def val (s : Set Unit) (a : Unit) : Prop := a ∈ s

private theorem singleton_good : (language val (.atom ())).IsGoodPrefix [{()}] := by
  rw [ωLanguage.isGoodPrefix_iff]
  exact fun _ => rfl

example : ¬ (language val (.atom ())).IsBadPrefix [{()}] :=
  singleton_good.not_isBadPrefix

example : prefixVerdict val [{()}] (.atom ()) = .satisfied :=
  (prefixVerdict_eq_satisfied_iff_isGoodPrefix _ _ _).mpr singleton_good

example : prefixVerdict val [∅] (.atom ()) = .violated := by
  rw [prefixVerdict_eq_violated_iff_isBadPrefix, ωLanguage.isBadPrefix_iff]
  exact fun _ => Set.notMem_empty ()

end CSLibExtTest.Logics.LTL.GoodBadPrefixes
