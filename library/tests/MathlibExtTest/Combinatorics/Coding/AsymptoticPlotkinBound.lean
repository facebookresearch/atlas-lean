/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.AsymptoticPlotkinBound

open Filter Real
open MathlibExt.Combinatorics.Coding.PlotkinBound

-- At the binary threshold the bound is sharp for the full length-two code.
example (C : Finset (Fin 2 → Fin 2)) : logb 2 C.card ≤ 2 := by
  have h := logb_card_le_plotkin (d := 1) C (by simp) one_pos
    (fun _ _ _ _ hne ↦ hammingDist_pos.mpr hne) (by simp)
  norm_num at h
  exact h

-- A nonintegral shortening threshold, with no nonemptiness assumption.
example (C : Finset (Fin 2 → Fin 3)) : logb 3 C.card ≤ 5 / 2 := by
  have h := logb_card_le_plotkin (d := 1) C (by simp) one_pos
    (fun _ _ _ _ hne ↦ hammingDist_pos.mpr hne) (by norm_num)
  norm_num at h
  exact h

-- Relative distance zero imposes no restriction, even at an initial length of zero.
example (C : ∀ s, Finset (Fin s → Fin 2)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, logb 2 (C s).card ≤ (1 + ε) * s := by
  simpa using asymptotic_plotkin_bound (n := id) C (by simp) tendsto_id
    (δ := 0) le_rfl (by norm_num) (by simp) ε hε

-- The upper endpoint forces sublinear message length, including for odd block lengths.
example (C : ∀ s, Finset (Fin s → Fin 2))
    (hC : ∀ s, ∀ x ∈ C s, ∀ y ∈ C s, x ≠ y → (s : ℝ) / 2 ≤ hammingDist x y)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in atTop, logb 2 (C s).card ≤ ε * s := by
  have h := asymptotic_plotkin_bound (n := id) C (by simp) tendsto_id
    (δ := 1 / 2) (by norm_num) (by norm_num)
    (fun s x hx y hy hne ↦ by
      simpa only [id_eq, div_mul_eq_mul_div, one_mul] using hC s x hx y hy hne) ε hε
  norm_num at h ⊢
  exact h
