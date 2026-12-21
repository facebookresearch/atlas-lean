/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.StochasticSIRBounds
import Domains.Biology.Epidemiology.SIRExistence

open MeasureTheory
open MathlibExt.Biology.Epidemiology StochasticSIR
open WantedExt.Biology.StochasticSIRBoundsWanted
open scoped NNReal

-- With no infectives initially, the infimum includes the left endpoint.
example (ω : (ℕ → ℝ) × (ℕ → ℝ)) (h₁ : ∀ n, 0 < ω.1 n) (h₂ : ∀ n, 0 < ω.2 n) :
    epidemicDuration 1 1 1 (1, 0) ω = 0 := by
  have h := sirPath_zero (x₀ := ((1, 0) : SIRState 1)) (β := 1 * (1 : ℕ)) (γ := 1)
    (by norm_num) (by norm_num) (by decide) h₁ h₂
  apply le_antisymm _ zero_le
  apply hittingAfter_le_of_mem (i := (0 : ℝ≥0)) le_rfl
  simpa [sirI] using congrArg (fun x : SIRState 1 => x.2.val) h

-- If both rates vanish, an initially positive infective count is never zero.
example (ω : (ℕ → ℝ) × (ℕ → ℝ)) : epidemicDuration 0 0 2 (1, 1) ω = ⊤ := by
  apply hittingAfter_eq_top_iff.mpr
  intro t _
  let x : SIRState 2 := (1, 1)
  let K := sirChannels (0 * (2 : ℕ)) 0 2
  let c := initClock ω.1 ω.2
  have h (y : SIRState 2) : K.totalRate y = 0 := by simp [K, TwoChannel.totalRate, sirChannels]
  have hp := K.realPath_eq x c (n := 0) (m := 0) (fun _ hj => (Nat.not_lt_zero _ hj).elim)
    (h _) (fun j => by simp [TwoChannel.dur, h]) le_rfl (t := (t : ℝ))
    (by simp [TwoChannel.eventTime]) (fun hj => (lt_irrefl _ hj).elim)
  change (K.realPath x c t).2.val ≠ 0
  rw [hp]
  exact one_ne_zero

-- The smallest admissible population has one susceptible and one infective. The matched
-- deterministic solution exists and both strict inequalities hold at the same positive time.
example : ∃ S I R : ℝ → ℝ, SIR.IsSolution 2 1 2 S I R ∧
    S 1 < (∫ ω : (ℕ → ℝ) × (ℕ → ℝ), (sirS 2 1 2 (1, 1) ω.1 ω.2 1 : ℝ) ∂clockLaw) ∧
    (∫ ω : (ℕ → ℝ) × (ℕ → ℝ), (sirR 2 1 2 (1, 1) ω.1 ω.2 1 : ℝ) ∂clockLaw) < R 1 := by
  obtain ⟨S, I, R, h, hS, hI, hR, _⟩ := SIR.exists_isSolution_nonneg (β := 2) (γ := 1) (N := 2)
    (S₀ := 1) (I₀ := 1) (R₀ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := deterministic_bounds 1 1 2 (1, 1) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) S I R (by simpa using h) (by simpa using hS)
    (by simpa using hI) hR
  exact ⟨S, I, R, h, by simpa using (hb.1 1 one_pos).2, by simpa using (hb.2.1 1 one_pos).2⟩
