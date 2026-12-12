/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import MathlibExt.Analysis.Complex.LocalNormalForm

/-!
# Tests for the local normal form of a holomorphic function
-/

@[expose] public section

open Set Filter Topology

namespace MathlibExtTest.Analysis.Complex.LocalNormalForm

-- `z ↦ z ^ 2 * (1 + z)` vanishes to order `2` at `0`, so near `0` it is the square of an injective
-- analytic coordinate.
example : ∃ u : ℂ → ℂ, ∃ s : Set ℂ, IsOpen s ∧ (0 : ℂ) ∈ s ∧ u 0 = 0 ∧ deriv u 0 ≠ 0 ∧
    (∀ z ∈ s, AnalyticAt ℂ u z) ∧ InjOn u s ∧ ∀ z ∈ s, z ^ 2 * (1 + z) = u z ^ 2 := by
  have hw : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2 * (1 + z)) 0 :=
    ((analyticAt_id.pow 2).mul (analyticAt_const.add analyticAt_id))
  have hord : analyticOrderAt (fun z : ℂ ↦ z ^ 2 * (1 + z) - 0 ^ 2 * (1 + 0)) 0 = (2 : ℕ) := by
    have hw' : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2 * (1 + z) - 0 ^ 2 * (1 + 0)) 0 :=
      hw.sub analyticAt_const
    rw [hw'.analyticOrderAt_eq_natCast]
    exact ⟨fun z ↦ 1 + z, analyticAt_const.add analyticAt_id, by simp,
      Eventually.of_forall fun z ↦ by simp [smul_eq_mul]⟩
  obtain ⟨u, s, hs, h0, hu0, hd, ha, hinj, hnf⟩ := hw.exists_eq_add_pow_of_analyticOrderAt_eq hord
  exact ⟨u, s, hs, h0, hu0, hd, ha, hinj, fun z hz ↦ by simpa using hnf z hz⟩

-- The exponential is not constant near `0`; it is locally `1 + u` with `u` injective (`m = 1`
-- since `exp' 0 ≠ 0`, but the theorem gives some `m ≥ 1`).
example : ∃ m : ℕ, 1 ≤ m ∧ ∃ u : ℂ → ℂ, ∃ s : Set ℂ, IsOpen s ∧ (0 : ℂ) ∈ s ∧ u 0 = 0 ∧
    deriv u 0 ≠ 0 ∧ (∀ z ∈ s, AnalyticAt ℂ u z) ∧ InjOn u s ∧
      ∀ z ∈ s, Complex.exp z = 1 + u z ^ m := by
  have hconst : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), Complex.exp z = Complex.exp 0 := by
    intro h
    have hd : deriv Complex.exp 0 = deriv (fun _ : ℂ ↦ Complex.exp 0) 0 :=
      Filter.EventuallyEq.deriv_eq h
    simp at hd
  simpa using analyticAt_cexp.exists_eq_add_pow hconst

-- The meromorphic-order version: `z ↦ z ^ 3` near `0`.
example : ∃ u : ℂ → ℂ, ∃ s : Set ℂ, IsOpen s ∧ (0 : ℂ) ∈ s ∧ u 0 = 0 ∧ deriv u 0 ≠ 0 ∧
    (∀ z ∈ s, AnalyticAt ℂ u z) ∧ InjOn u s ∧ ∀ z ∈ s, z ^ 3 = u z ^ 3 := by
  have hw : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 3) 0 := analyticAt_id.pow 3
  have hord : meromorphicOrderAt (fun z : ℂ ↦ z ^ 3) 0 = ((3 : ℕ) : WithTop ℤ) := by
    rw [hw.meromorphicOrderAt_eq]
    have : analyticOrderAt (fun z : ℂ ↦ z ^ 3) 0 = (3 : ℕ) := by
      rw [hw.analyticOrderAt_eq_natCast]
      exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero,
        Eventually.of_forall fun z ↦ by simp⟩
    rw [this]
    rfl
  exact hw.exists_eq_pow_of_meromorphicOrderAt_eq (by simp) hord

end MathlibExtTest.Analysis.Complex.LocalNormalForm
