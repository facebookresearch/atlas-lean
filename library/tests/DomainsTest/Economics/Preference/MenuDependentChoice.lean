/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Preference.MenuDependentChoice

/-! # Tests for the menu-dependent choice rule that is not rationalizable -/

open MathlibExt.Economics MathlibExt.Economics.Preference.MenuDependentChoice

namespace DomainsTest.Economics.Preference.MenuDependentChoice

-- A statement about every alternative is a statement about `x`, `y` and `z`.
private theorem forall_alt {p : Alt → Prop} : (∀ a, p a) ↔ p .x ∧ p .y ∧ p .z :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨hx, hy, hz⟩ a => by cases a <;> assumption⟩

-- The values on the seven nonempty menus, computed from the definition.
example : menuChoice {.x, .y, .z} = {.x} := by
  simp [menuChoice]

example : menuChoice {.x, .y} = {.y} := by
  simp [menuChoice, Set.ext_iff, forall_alt]

example : menuChoice {.x, .z} = {.x} := by
  simp [menuChoice, Set.ext_iff, forall_alt]

example : menuChoice {.y, .z} = {.y} := by
  simp [menuChoice, Set.ext_iff, forall_alt]

example : menuChoice {.x} = {.x} := by
  simp [menuChoice, Set.ext_iff, forall_alt]

example : menuChoice {.y} = {.y} := by
  simp [menuChoice, Set.ext_iff, forall_alt]

example : menuChoice {.z} = {.z} := by
  simp [menuChoice, Set.ext_iff, forall_alt]

-- The empty menu, which no clause of the theorem uses, is sent to `∅`.
example : menuChoice ∅ = ∅ := by
  simp [menuChoice, Set.ext_iff, forall_alt]

-- The violation witness, from the definition: `x` is chosen from `{x, y, z}` and lies in
-- `{x, y}`, but is not chosen from `{x, y}`.
example : Alt.x ∈ menuChoice {.x, .y, .z} ∩ {.x, .y} := by
  simp [menuChoice]

example : Alt.x ∉ menuChoice {.x, .y} := by
  simp [menuChoice, Set.ext_iff, forall_alt]

-- Ranks of the alternatives under the ordering `z ≻ x ≻ y`.
private def zxyRank : Alt → ℕ
  | .x => 1
  | .y => 0
  | .z => 2

-- The ordering `z ≻ x ≻ y` as a complete and transitive relation: `a ≿ b` when `a` ranks at
-- least as high as `b`.
private def zxyPref : Preference Alt where
  R a b := zxyRank b ≤ zxyRank a
  complete _ _ := le_total _ _
  trans hab hbc := le_trans hbc hab

-- Its maximal elements of `{x, y, z}` are `{z}`, while `menuChoice {x, y, z} = {x}`.
example : zxyPref.maximal {.x, .y, .z} = {.z} := by
  simp [Preference.maximal, PreferenceRelation.maximal, PreferenceRelation.StrictPref, zxyPref,
    zxyRank, Set.ext_iff, forall_alt]

-- On each menu of two or three alternatives, `menuChoice` picks the maximal elements of what is
-- left once the maximal elements of the menu are removed: the second-best alternatives under
-- `z ≻ x ≻ y`.
example :
    let secondBest := fun A : Set Alt => zxyPref.maximal (A \ zxyPref.maximal A)
    menuChoice {.x, .y, .z} = secondBest {.x, .y, .z} ∧
      menuChoice {.x, .y} = secondBest {.x, .y} ∧ menuChoice {.x, .z} = secondBest {.x, .z} ∧
      menuChoice {.y, .z} = secondBest {.y, .z} := by
  simp [menuChoice, Preference.maximal, PreferenceRelation.maximal,
    PreferenceRelation.StrictPref, zxyPref, zxyRank, Set.ext_iff, forall_alt]

-- The theorem's last two clauses, applied: `menuChoice` violates contraction consistency, and the
-- maximal elements of `zxyPref` differ from it on some nonempty menu.
example : ¬ ∀ A B : Set Alt, A.Nonempty → A ⊆ B → menuChoice B ∩ A ⊆ menuChoice A :=
  not_rationalizable.2.1

example : ¬ ∀ A : Set Alt, A.Nonempty → zxyPref.maximal A = menuChoice A :=
  fun h => not_rationalizable.2.2 ⟨zxyPref, h⟩

-- The relation that ranks every alternative equally is complete and transitive, so the last
-- clause rules out relations that exist.
example : Nonempty (Preference Alt) :=
  ⟨{ R := fun _ _ => True, complete := fun _ _ => Or.inl trivial, trans := fun _ _ => trivial }⟩

end DomainsTest.Economics.Preference.MenuDependentChoice
