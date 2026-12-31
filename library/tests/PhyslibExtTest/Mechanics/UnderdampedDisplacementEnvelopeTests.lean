/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PhyslibExt.Mechanics.UnderdampedDisplacementEnvelope

/-! # Tests for the exponential envelope of an underdamped free displacement -/

open Filter PhyslibExt.Mechanics.OscillatorResponse WantedExt.Physics

-- Examples carried over from the retired wanted module.

-- The hypotheses can be met: the oscillator with `m = c = k = 1` is underdamped.
example : (massSpringDamper 1 1 1 one_pos zero_le_one one_pos).IsUnderdamped := by
  change (1 : ℝ) ^ 2 - 4 * 1 * 1 < 0
  norm_num

-- For `m = c = 1` the damping rate is `p = 1 / 2`.
example : atlasDamping 1 1 = 1 / 2 := by
  norm_num [atlasDamping]

-- The angular frequency of the statement is `√(k / m - p ^ 2)`.
example {m c k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    ControlTheory.UnderdampedStep.frequency (Real.sqrt (k / m))
        (atlasDamping m c / Real.sqrt (k / m)) =
      Real.sqrt (k / m - atlasDamping m c ^ 2) := by
  have hkm : 0 < k / m := div_pos hk hm
  unfold ControlTheory.UnderdampedStep.frequency
  rw [← Real.sqrt_mul hkm.le, div_pow, Real.sq_sqrt hkm.le, mul_sub, mul_one,
    mul_div_cancel₀ _ hkm.ne']

-- Concrete underdamped oscillator: m = c = k = 1, A = 3, B = 4 (amplitude C = 5, p = 1/2).
-- Extracts envelope bound at t = 2, limit at ∞, phase-invariance bounds (clause 4) at t = 0
-- and t = 2, and rules out periodicity with period T = 2.
example :
    let p : ℝ := atlasDamping 1 1
    let ω₀ : ℝ := Real.sqrt ((1 : ℝ) / 1)
    let ω₁ : ℝ := ControlTheory.UnderdampedStep.frequency ω₀ (p / ω₀)
    let x : ℝ → ℝ := fun t =>
      Real.exp (-(p * t)) * (3 * Real.cos (ω₁ * t) + 4 * Real.sin (ω₁ * t))
    |x 0| = 3 ∧
      |x 2| ≤ 5 * Real.exp (-1) ∧
      Tendsto x atTop (nhds 0) ∧
      |5 * Real.exp (-(p * 0)) * Real.cos (ω₁ * 0 - 1)| ≤ 5 * Real.exp (-(p * 0)) ∧
      |5 * Real.exp (-(p * 2)) * Real.cos (ω₁ * 2 - Real.pi / 3)| ≤ 5 * Real.exp (-1) ∧
      ¬ (∀ t : ℝ, x (t + 2) = x t) := by
  have hunder : (massSpringDamper 1 1 1 one_pos zero_le_one one_pos).IsUnderdamped := by
    change (1 : ℝ) ^ 2 - 4 * 1 * 1 < 0
    norm_num
  have h := underdamped_displacement_envelope (m := 1) (c := 1) (k := 1)
    one_pos one_pos one_pos hunder 3 4
  have hC : Real.sqrt ((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp : atlasDamping 1 1 = 1 / 2 := by norm_num [atlasDamping]
  dsimp only at h ⊢
  refine ⟨?_, ?_, h.2.2.1, ?_, ?_, ?_⟩
  · simp
  · have hb := h.2.1 2 (by norm_num)
    rw [hC, hp] at hb
    rw [hp]
    simpa [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using hb
  · have hph0 := h.2.2.2.1 1 0 le_rfl
    rw [hC] at hph0
    exact hph0
  · have hph2 := h.2.2.2.1 (Real.pi / 3) 2 (by norm_num)
    rw [hC, hp] at hph2
    rw [hp]
    simpa [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using hph2
  · intro hper
    have h0 := h.2.2.2.2 2 (by norm_num) hper 0
    simp at h0

-- Negative B case (A = -3, B = -4, C = 5): exercises the B < 0 branch of the phase construction.
example :
    let p : ℝ := atlasDamping 1 1
    let ω₀ : ℝ := Real.sqrt ((1 : ℝ) / 1)
    let ω₁ : ℝ := ControlTheory.UnderdampedStep.frequency ω₀ (p / ω₀)
    let x : ℝ → ℝ := fun t =>
      Real.exp (-(p * t)) * ((-3) * Real.cos (ω₁ * t) + (-4) * Real.sin (ω₁ * t))
    ∃ γ : ℝ, ∀ t : ℝ, x t = 5 * Real.exp (-(p * t)) * Real.cos (ω₁ * t - γ) := by
  have hunder : (massSpringDamper 1 1 1 one_pos zero_le_one one_pos).IsUnderdamped := by
    change (1 : ℝ) ^ 2 - 4 * 1 * 1 < 0
    norm_num
  have h := underdamped_displacement_envelope (m := 1) (c := 1) (k := 1)
    one_pos one_pos one_pos hunder (-3) (-4)
  have hC : Real.sqrt ((-3 : ℝ) ^ 2 + (-4) ^ 2) = 5 := by
    rw [show (-3 : ℝ) ^ 2 + (-4) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp only at h ⊢
  simpa only [hC] using h.1

-- Degenerate zero-amplitude case (A = B = 0, C = 0): x vanishes identically and is periodic.
example :
    let p : ℝ := atlasDamping 1 1
    let ω₀ : ℝ := Real.sqrt ((1 : ℝ) / 1)
    let ω₁ : ℝ := ControlTheory.UnderdampedStep.frequency ω₀ (p / ω₀)
    let x : ℝ → ℝ := fun t =>
      Real.exp (-(p * t)) * (0 * Real.cos (ω₁ * t) + 0 * Real.sin (ω₁ * t))
    (∀ t : ℝ, |x t| ≤ 0) ∧ (∀ t : ℝ, x t = 0) := by
  have hunder : (massSpringDamper 1 1 1 one_pos zero_le_one one_pos).IsUnderdamped := by
    change (1 : ℝ) ^ 2 - 4 * 1 * 1 < 0
    norm_num
  have h := underdamped_displacement_envelope (m := 1) (c := 1) (k := 1)
    one_pos one_pos one_pos hunder 0 0
  have hC : Real.sqrt ((0 : ℝ) ^ 2 + 0 ^ 2) = 0 := by norm_num
  dsimp only at h ⊢
  refine ⟨fun t => ?_, fun t => h.2.2.2.2 1 one_pos (fun s => by simp) t⟩
  simp

-- Sharpness of c > 0: with zero damping (c = 0, p = 0, m = k = 1, A = 1, B = 0),
-- x(t) = cos(t) is nonzero and periodic with period 2π > 0, so conclusion (5) fails.
example :
    let p : ℝ := atlasDamping 1 0
    let ω₀ : ℝ := Real.sqrt ((1 : ℝ) / 1)
    let ω₁ : ℝ := ControlTheory.UnderdampedStep.frequency ω₀ (p / ω₀)
    let x : ℝ → ℝ := fun t =>
      Real.exp (-(p * t)) * (1 * Real.cos (ω₁ * t) + 0 * Real.sin (ω₁ * t))
    0 < 2 * Real.pi ∧ (∀ t : ℝ, x (t + 2 * Real.pi) = x t) ∧ x 0 ≠ 0 := by
  dsimp only
  have hp : atlasDamping 1 0 = 0 := by norm_num [atlasDamping]
  refine ⟨by positivity, fun t => ?_, ?_⟩
  · simp [hp, ControlTheory.UnderdampedStep.frequency, Real.cos_add_two_pi]
  · simp [hp]
