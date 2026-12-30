/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MaximalHall.BinaryOrbits

local notation "V" => Fin 5 → ZMod 2

example (H : Subgroup (V ≃ₗ[ZMod 2] V))
    (irr : ∀ S : Submodule (ZMod 2) V, (∀ g : H, ∀ x ∈ S, g • x ∈ S) → S = ⊥ ∨ S = ⊤)
    (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) : ∃ g : H, g • x = y := by
  apply MaximalHall.transitive_of_irreducible H _ irr hx hy
  simp [Nat.card_eq_fintype_card, ZMod.card]
