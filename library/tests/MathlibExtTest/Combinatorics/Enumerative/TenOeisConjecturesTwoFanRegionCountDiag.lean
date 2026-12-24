/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.TenOeisConjecturesTwoFanRegionCountDiag
import Mathlib.Tactic.NormNum

/-! # The first odd and even two-fan polygons -/

open Real Set MetaMathlibExt

private noncomputable def regions (n : ℕ) (R : ℝ) : ℕ :=
  let ray (a θ : ℝ) : Set (ℝ × ℝ) :=
    {X | ∃ r : ℝ, 0 ≤ r ∧ X = (a + r * cos θ, r * sin θ)}
  let U := (⋃ s ∈ Finset.range n, ray (-1) (π - 2 * π * s / n)) ∪
    ⋃ t ∈ Finset.range n, ray 1 (2 * π * t / n)
  Nat.card (ConnectedComponents ↥(interior (convexHull ℝ {X | X.1 ^ 2 + X.2 ^ 2 = R ^ 2 ∧
    X ∈ U}) \ U))

example : ∃ R₀ : ℝ, ∀ R ≥ R₀, regions 3 R = 7 := by
  obtain ⟨R₀, h⟩ := two_fan_region_count_diag 3 (by decide)
  refine ⟨R₀, fun R hR => ?_⟩
  have e := h R hR
  change (regions 3 R : ℚ) = _ at e
  norm_num [show Odd (3 : ℕ) by decide] at e
  exact_mod_cast e

example : ∃ R₀ : ℝ, ∀ R ≥ R₀, regions 4 R = 6 := by
  obtain ⟨R₀, h⟩ := two_fan_region_count_diag 4 (by decide)
  refine ⟨R₀, fun R hR => ?_⟩
  have e := h R hR
  change (regions 4 R : ℚ) = _ at e
  norm_num [show ¬Odd (4 : ℕ) by decide] at e
  exact_mod_cast e
