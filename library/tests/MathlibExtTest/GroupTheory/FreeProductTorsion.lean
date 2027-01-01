/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeProductTorsion

/-!
# Two nontrivial factors, and torsion-free factors
-/

open Monoid Monoid.Coprod

example {G H : Type*} [Group G] [Group H] [Nontrivial G] [Nontrivial H] (z : Monoid.Coprod G H) :
    IsOfFinOrder z ↔ ∃ w : Monoid.Coprod G H, IsConj w z ∧
      ((∃ g, IsOfFinOrder g ∧ w = inl g) ∨ ∃ h, IsOfFinOrder h ∧ w = inr h) := by
  rw [isOfFinOrder_iff]
  constructor
  · rintro (⟨g, hg, h⟩ | ⟨g, hg, h⟩)
    · exact ⟨_, h, .inl ⟨g, hg, rfl⟩⟩
    · exact ⟨_, h, .inr ⟨g, hg, rfl⟩⟩
  · rintro ⟨_, h, ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩⟩
    · exact .inl ⟨g, hg, h⟩
    · exact .inr ⟨g, hg, h⟩

example {G H : Type*} [Group G] [Group H] (hG : ∀ g : G, IsOfFinOrder g → g = 1)
    (hH : ∀ h : H, IsOfFinOrder h → h = 1) (z : Monoid.Coprod G H) (hz : IsOfFinOrder z) :
    z = 1 := by
  rcases isOfFinOrder_iff.mp hz with ⟨g, hg, h⟩ | ⟨g, hg, h⟩
  · rwa [hG g hg, map_one, isConj_one_right] at h
  · rwa [hH g hg, map_one, isConj_one_right] at h

example {D : Type*} [Group D] {G : Bool → Type*} [∀ i, Group (G i)] {φ : ∀ i, D →* G i}
    (hφ : ∀ i, Function.Injective (φ i)) (hG : ∀ i, ∀ x : G i, IsOfFinOrder x → x = 1)
    (g : PushoutI φ) (hg : IsOfFinOrder g) : g = 1 := by
  obtain ⟨i, x, hx⟩ := PushoutI.exists_isConj_of_isOfFinOrder hφ hg
  have h := (PushoutI.of_injective hφ i).isOfFinOrder_iff.mp (hx.symm.isOfFinOrder hg)
  rwa [hG i x h, map_one, isConj_one_right] at hx
