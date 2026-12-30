/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SpontaneousInfectionSIS

/-!
# Tests for the SISa model

* With `α = β = γ = 1` the steady-state prevalence is `(√5 - 1) / 2`, the only zero of
  `i (1 - i) + (1 - i) - i` in `[0, 1]`.
* With `α = 1/10`, `β = 1/2` and `γ = 1`, below the SIS threshold `β / γ = 1`, the steady-state
  prevalence is still at least `1/11`.
* With `α = 0`, `β = 2` and `γ = 1` the prevalence tends to `1/2`; with `β = 1` and `γ = 2` it
  tends to `0`.
-/

open Filter Set Real
open scoped Topology
open Domains.Biology.Epidemiology.SpontaneousInfectionSIS

/-- With unit rates the steady-state prevalence is `(√5 - 1) / 2`. -/
example : ∀ i ∈ Icc (0 : ℝ) 1, 1 * i * (1 - i) + 1 * (1 - i) - 1 * i = 0 ↔ i = (√5 - 1) / 2 := by
  obtain ⟨⟨h, -⟩, -⟩ := (thresholdless_steadyState (N := 1) one_pos zero_le_one zero_le_one
    one_pos).1 one_pos
  have hval : (if (1 : ℝ) = 0 then (1 : ℝ) / (1 + 1) else
      (1 - 1 - 1 + √((1 - 1 - 1) ^ 2 + 4 * 1 * 1)) / (2 * 1)) = (√5 - 1) / 2 := by
    norm_num
    ring
  simpa only [hval] using h

/-- Below the SIS threshold `β / γ = 1` the steady-state prevalence is still at least `1/11`. -/
example : ∃ j : ℝ, 1 / 11 ≤ j ∧
    ∀ i ∈ Icc (0 : ℝ) 1, 1 / 2 * i * (1 - i) + 1 / 10 * (1 - i) - 1 * i = 0 ↔ i = j := by
  obtain ⟨⟨h, -⟩, -, -, -, -, hlow⟩ := (thresholdless_steadyState (N := 1) (α := 1 / 10)
    (β := 1 / 2) (γ := 1) one_pos (by norm_num) (by norm_num) one_pos).1 (by norm_num)
  refine ⟨_, ?_, h⟩
  have e : (1 / 10 : ℝ) / (1 / 10 + 1) = 1 / 11 := by norm_num
  rw [e] at hlow
  exact hlow

/-- With `α = 0`, `β = 2` and `γ = 1` every SIS solution from `i(0) ∈ (0, 1]` has prevalence
tending to `1/2`. -/
example (S I : ℝ → ℝ) (h : MathlibExt.Biology.Epidemiology.SIS.IsSolution 2 1 1 S I)
    (hS : S 0 + I 0 = 1) (hI : I 0 / 1 ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun t => I t / 1) atTop (𝓝 (1 / 2)) := by
  obtain ⟨-, h0⟩ := thresholdless_steadyState (N := 1) (α := 0) (β := 2) (γ := 1) one_pos le_rfl
    zero_le_two one_pos
  obtain ⟨hiff, hlim⟩ := h0 rfl S I
  have := hlim (hiff.mpr h) hS hI
  norm_num at this ⊢
  exact this

/-- With `α = 0`, `β = 1` and `γ = 2` the prevalence tends to `0`. -/
example (S I : ℝ → ℝ) (h : MathlibExt.Biology.Epidemiology.SIS.IsSolution 1 2 1 S I)
    (hS : S 0 + I 0 = 1) (hI : I 0 / 1 ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun t => I t / 1) atTop (𝓝 0) := by
  obtain ⟨-, h0⟩ := thresholdless_steadyState (N := 1) (α := 0) (β := 1) (γ := 2) one_pos le_rfl
    zero_le_one two_pos
  obtain ⟨hiff, hlim⟩ := h0 rfl S I
  have := hlim (hiff.mpr h) hS hI
  norm_num at this ⊢
  exact this
