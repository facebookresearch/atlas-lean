/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MaximalHall.BinaryLinear

open MaximalHall
local notation "V" => Fin 5 → ZMod 2
local notation "G" => V ≃ₗ[ZMod 2] V

example : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 5) (ZMod 2)) = 9999360 := by
  obtain ⟨hc, ⟨e⟩⟩ := binary_group
  exact (Nat.card_congr e.symm.toEquiv).trans hc

example : IsSimpleGroup G := binary_linear.1

example (H : Subgroup G) (h : IsCoatom H) : Nat.Coprime (Nat.card H) H.index :=
  binary_linear.2 H h
