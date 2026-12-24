/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Order.Int.LeastGreatest
import MathlibExt.GroupTheory.LocallyFiniteSeries.Union

/-! # Tests for the series in the simple union -/

open LocallyFiniteSeries

-- The proper intermediate level cannot be normal in the whole group.
example : ∃ (G : Type) (_ : Group G), IsSimpleGroup G ∧ ∃ N : Subgroup G, ¬ N.Normal := by
  obtain ⟨G, gG, _, hG, H, _, _, _, ⟨h₀, h₁⟩, _⟩ := exists_simple_union
  exact ⟨G, gG, hG, H 0, fun hn ↦ hn.eq_bot_or_eq_top.elim h₀ h₁⟩

-- Each nonidentity element enters at a strict step, even with repeated levels.
example : ∃ (G : Type) (_ : Group G), IsSimpleGroup G ∧ ∀ x : G, x ≠ 1 →
    ∃ A B : Subgroup G, SimpleStep A B ∧ x ∉ A ∧ x ∈ B := by
  obtain ⟨G, gG, _, hG, H, hm, hu, hi, _, hs⟩ := exists_simple_union
  refine ⟨G, gG, hG, fun x hx ↦ ?_⟩
  obtain ⟨k, hk⟩ := not_forall.mp (mt (hi x) hx)
  obtain ⟨m, hm', hmin⟩ := Int.exists_least_of_bdd
    ⟨k, fun j hj ↦ le_of_not_gt fun h ↦ hk (hm h.le hj)⟩ (hu x)
  have hn : x ∉ H (m - 1) := fun h ↦ (show ¬ m ≤ m - 1 by omega) (hmin _ h)
  refine ⟨H (m - 1), H m, ?_, hn, hm'⟩
  have h := hs (m - 1)
  rw [sub_add_cancel] at h
  exact h (lt_of_le_not_ge (hm (by omega)) (fun he ↦ hn (he hm')))
