/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeProductCenter
import Mathlib.Data.ZMod.Basic

/-!
# The condition on single elements, two groups of order two, and a trivial factor

If one factor is trivial, the free product can be a nontrivial abelian group.
-/

open Monoid.Coprod Multiplicative

example {G H : Type*} [Group G] [Group H] (hG : ∃ x : G, x ≠ 1) (hH : ∃ y : H, y ≠ 1)
    (z : Monoid.Coprod G H) (h : ∀ w, z * w = w * z) : z = 1 := by
  have : Nontrivial G := nontrivial_iff_exists_ne 1 |>.mpr hG
  have : Nontrivial H := nontrivial_iff_exists_ne 1 |>.mpr hH
  rw [← Subgroup.mem_bot, ← center_eq_bot, Subgroup.mem_center_iff]
  exact fun w => (h w).symm

example : Subgroup.center (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) = ⊥ :=
  center_eq_bot

example : Subgroup.center (Monoid.Coprod (Multiplicative ℤ) PUnit) ≠ ⊥ := by
  intro h
  have h1 : inl (ofAdd 1) ∈ Subgroup.center (Monoid.Coprod (Multiplicative ℤ) PUnit) :=
    Subgroup.mem_center_iff.mpr fun w => (MulEquiv.coprodPUnit _).injective (by
      rw [map_mul, map_mul, mul_comm])
  rw [h, Subgroup.mem_bot, map_eq_one_iff _ inl_injective] at h1
  exact absurd h1 (by decide)
