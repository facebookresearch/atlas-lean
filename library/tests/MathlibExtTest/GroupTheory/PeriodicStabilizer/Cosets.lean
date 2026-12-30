/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Cosets

/-! With trivial twists a symmetric double coset is a self-inverse letter. -/

open DoubleCoset MathlibExt.GroupTheory.PeriodicStabilizer

example {G : Type} [Group G] (a : G) (h : mk ⊥ ⊥ a = mk ⊥ ⊥ a⁻¹) : a⁻¹ = a := by
  obtain ⟨x, hx, y, hy, e⟩ := DoubleCoset.eq.mp h
  simpa [show x = 1 from hx, show y = 1 from hy] using e

example {G : Type} [Group G] {M : Subgroup G} {t w : G} (h : Sides M t w)
    (e : mk M M w⁻¹ = mk M M w) : w⁻¹ = w :=
  h.unique (.inr (.inr rfl)) (.inr (.inl rfl)) e
