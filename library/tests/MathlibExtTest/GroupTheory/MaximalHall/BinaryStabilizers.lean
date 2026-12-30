/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MaximalHall.BinaryStabilizers

open MaximalHall Module MulAction
local notation "F" => ZMod 2
local notation "V" => Fin 5 → F

example (H : Subgroup ((Fin 4 → F) ≃ₗ[F] (Fin 4 → F))) : Nat.card H ≠ 160 :=
  no_subgroup_160 (by simp [Nat.card_eq_fintype_card, ZMod.card]) H

example (H : Subgroup (V ≃ₗ[F] V)) (h : IsCoatom H) (W : Submodule F V)
    (stable : ∀ g : H, ∀ x ∈ W, g • x ∈ W) (hb : W ≠ ⊥) (ht : W ≠ ⊤) :
    31 ∣ H.index := by
  rcases reducible_index (by simp) H h W stable hb ht with e | e <;> rw [e]
  decide

example (H : Subgroup (V ≃ₗ[F] V)) (x : V) (hx : x ≠ 0) (hd : 5 ∣ Nat.card (stabilizer H x))
    (tr : ∀ y : V, y ≠ 0 → ∃ g : H, g • y = x)
    (missing : ∃ y : V, y ≠ 0 ∧ ∃ f : Dual F V, ∃ h : f y = 0, LinearEquiv.transvection h ∉ H) :
    ∃ ρ : stabilizer H x →* ((V ⧸ F ∙ x) ≃ₗ[F] (V ⧸ F ∙ x)), Function.Injective ρ :=
  stabilizer_embedding (by simp [Nat.card_eq_fintype_card, ZMod.card]) H hx hd tr missing
