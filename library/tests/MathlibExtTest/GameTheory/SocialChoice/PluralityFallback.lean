/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.PluralityFallback
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation

namespace MathlibExtTest.GameTheory.SocialChoice.PluralityFallback

open MathlibExt.GameTheory.SocialChoice.PluralityFallback

-- A separate profile exercises the *first* branch of the rule. A has the unique plurality
-- lead, but B beats both rivals, so the hybrid ignores the first-place totals and selects B.
private noncomputable def overrideProfile (i : Fin 7) : Equiv.Perm (Fin 3) :=
  let rows : Fin 7 → Fin 3 → Fin 3 := fun v =>
    if v.val < 3 then ![0, 1, 2] else if v.val < 5 then ![2, 0, 1] else ![2, 1, 0]
  Equiv.ofBijective (rows i) (Finite.injective_iff_bijective.mp (by
    have h : ∀ v x y, rows v x = rows v y → x = y := by decide +revert
    exact h i))

example : (∀ a, firsts overrideProfile a = ![3, 2, 2] a) ∧
    duel overrideProfile 1 0 = 4 ∧ duel overrideProfile 1 2 = 5 ∧
    Champion overrideProfile 1 ∧ (∀ a, Chosen overrideProfile a ↔ a = 1) := by
  unfold Chosen Champion; decide

-- Read off both the cycle among the three rivals and the distinct strict plurality maximum.
example : duel fourProfile 1 2 > duel fourProfile 2 1 ∧
    duel fourProfile 2 3 > duel fourProfile 3 2 ∧ duel fourProfile 3 1 > duel fourProfile 1 3 ∧
    (∀ a, a ≠ 0 → firsts fourProfile a < firsts fourProfile 0) ∧
    (∀ a b, a ≠ b → duel fourProfile a b ≠ duel fourProfile b a) := by decide

-- Tied plurality leaders are admissible when no strict Condorcet winner exists; an empty
-- electorate does not give any candidate a strict head-to-head win on a two-candidate slate.
example : let r : Fin 0 → Equiv.Perm (Fin 2) := fun _ => Equiv.refl _
    (¬ ∃ a, Champion r a) ∧ Chosen r 0 ∧ Chosen r 1 := by
  unfold Chosen Champion; decide

end MathlibExtTest.GameTheory.SocialChoice.PluralityFallback
