/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OrbitalConnectivity
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-! Tests of the orbital criterion for regular actions of orders three and four. -/

open MulAction SimpleGraph Multiplicative

private abbrev C₃ := Multiplicative (ZMod 3)

-- The two orientations of a pair are in different orbits for this action.
example : (fromRel fun u v ↦ (u, v) ∈ orbit C₃ ((1, ofAdd 1) : C₃ × C₃)).Connected := by
  have h : IsPreprimitive C₃ C₃ := IsPreprimitive.of_prime_card (by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    decide)
  exact (isPreprimitive_iff_connected_orbital C₃ C₃).mp h 1 (ofAdd 1) (by decide)

private abbrev C₂ := Multiplicative (ZMod 2)
private abbrev V := C₂ × C₂

-- The first factor is a proper two-point block in the regular Klein four action.
example : ¬ ∀ x y : V, x ≠ y → (fromRel fun u v ↦ (u, v) ∈ orbit V (x, y)).Connected := by
  intro h
  have hp := (isPreprimitive_iff_connected_orbital V V).mpr h
  let H := (⊤ : Subgroup C₂).prod (⊥ : Subgroup C₂)
  have hb : IsBlock V (H : Set V) := isBlock_subgroup
  rcases hb.subsingleton_or_eq_univ with hs | hu
  · have he : (1 : V) = (ofAdd 1, 1) := hs H.one_mem (by simp [H, Subgroup.mem_prod])
    exact absurd he (by decide)
  · have hm := Set.eq_univ_iff_forall.mp hu (1, ofAdd 1)
    simp [H, Subgroup.mem_prod] at hm
