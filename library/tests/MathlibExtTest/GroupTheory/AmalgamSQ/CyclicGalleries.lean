/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.CyclicGalleries

/-! # An action free on the labels -/

open MathlibExt.GroupTheory.AmalgamSQ

variable {G X I : Type*} [Group G] [MulAction G X] [MulAction G I] {F : Turns X I}

example (e : F.Equivariant G) (x : X) (g : G) (p : F.Reach x (g • x) 1)
    (hb : ∀ y : X, ∃ b : ℕ, ∀ (m : ℕ) ⦃i j n⦄, F.Gallery y i (g ^ (m + 1) • y) j n → n ≤ b)
    (h : ∀ i : I, g • i ≠ i) : ∃ y : X, g • y = y := by
  rcases Turns.fixed_or_step e (x := x) (g := g) ⟨1, p⟩ hb with hy | ⟨_, i, _, hi⟩
  · exact hy
  · exact (h i hi).elim
