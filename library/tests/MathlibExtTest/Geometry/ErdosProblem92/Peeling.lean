/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ErdosProblem92.Peeling

open MathlibExt.Geometry.Equidistance

open Classical in
example : ∃ t : Finset (EuclideanSpace ℝ (Fin 2)), t.Nonempty ∧ t.card ≤ 2 ∧
    ∀ x ∈ t, 1 ≤ ((t.erase x).filter fun y ↦ dist x y = 1).card := by
  obtain ⟨t, k, ht, hn, hk, hd⟩ := translation_minimum (RingHom.id ℂ) Function.injective_id
    {0} {0, 1} {1} (by simp) (by simp) (by simp) (d := 1) one_pos (by simp)
  have h2 : ({(0 : ℂ), 1} : Finset ℂ).card = 2 := by simp
  rw [h2] at hn
  rw [h2, Finset.card_singleton, Finset.card_singleton] at hk
  exact ⟨t, ht, hn, fun x hx ↦ le_trans (by omega : 1 ≤ k) (hd x hx)⟩

#print axioms MathlibExt.Geometry.Equidistance.translation_minimum
