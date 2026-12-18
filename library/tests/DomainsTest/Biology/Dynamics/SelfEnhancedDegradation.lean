/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SelfEnhancedDegradation
import Domains.Biology.Dynamics.MorphogenGradient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Order.Monotone.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Basic

/-!
# Tests for self-enhanced nonlinear morphogen degradation

Concrete instance (`D = k = 1`, `n = 2`, `j₀ = 1`, `j₀' = 2`, `θ = 1`) of
`WantedExt.Biology.SelfEnhancedDegradation.selfEnhancedDegradation_robustness`,
with the threshold hypothesis proved by an explicit rpow bound and corollaries
for the profile equation, the flux, the strict decrease, the bounded threshold
shift and the linear-model logarithmic drift.
-/

open Real Set Filter Topology
open scoped ContDiff

namespace DomainsTest.Biology.SelfEnhancedDegradation

open WantedExt.Biology.SelfEnhancedDegradation

theorem concrete_exponent : powerExponent 2 = 2 := by
  unfold powerExponent
  norm_num

theorem concrete_amplitude : powerAmplitude 1 1 2 = 6 := by
  have hp2 : powerExponent 2 = 2 := concrete_exponent
  unfold powerAmplitude
  rw [hp2]
  norm_num

theorem concrete_shift : powerShift 1 1 2 1 = (12 : ℝ) ^ ((1 / 3 : ℝ)) := by
  have hp2 : powerExponent 2 = 2 := concrete_exponent
  have hA6 : powerAmplitude 1 1 2 = 6 := concrete_amplitude
  unfold powerShift
  rw [hp2, hA6]
  norm_num

theorem concrete_hθc : (1 : ℝ) < powerProfile 1 1 2 1 0 := by
  have hp2 : powerExponent 2 = 2 := concrete_exponent
  have hA6 : powerAmplitude 1 1 2 = 6 := concrete_amplitude
  have hs12 : powerShift 1 1 2 1 = (12 : ℝ) ^ ((1 / 3 : ℝ)) := concrete_shift
  have h12 : (0 : ℝ) ≤ 12 := by norm_num
  have h_rpow3 : ((12 : ℝ) ^ ((2 / 3 : ℝ))) ^ (3 : ℕ) = (144 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h12]
    norm_num
  have h_pow3 : ((12 : ℝ) ^ ((2 / 3 : ℝ))) ^ (3 : ℕ) < (6 : ℝ) ^ (3 : ℕ) := by
    rw [h_rpow3]
    norm_num
  have h_lt : (12 : ℝ) ^ ((2 / 3 : ℝ)) < 6 :=
    lt_of_pow_lt_pow_left₀ 3 (by norm_num) h_pow3
  have hc : 0 < (12 : ℝ) ^ ((2 / 3 : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have h_neg : (12 : ℝ) ^ ((-2 / 3 : ℝ)) = ((12 : ℝ) ^ ((2 / 3 : ℝ)))⁻¹ := by
    have h : (-2 / 3 : ℝ) = -((2 / 3 : ℝ)) := by ring
    rw [h]
    exact Real.rpow_neg h12 _
  have h_inner : ((12 : ℝ) ^ ((1 / 3 : ℝ))) ^ ((-2 : ℝ)) = (12 : ℝ) ^ ((-2 / 3 : ℝ)) := by
    rw [← Real.rpow_mul h12]
    congr 1
    norm_num
  unfold powerProfile
  rw [hp2, hA6, hs12, zero_add, h_inner, h_neg]
  have h_div : (1 : ℝ) < 6 / (12 : ℝ) ^ ((2 / 3 : ℝ)) := by
    rw [lt_div_iff₀ hc]
    simpa using h_lt
  simpa [div_eq_mul_inv] using h_div

theorem concrete_exponent_pos : 0 < powerExponent 2 :=
  (selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).1

theorem concrete_amplitude_pos : 0 < powerAmplitude 1 1 2 :=
  (selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.1

theorem concrete_shift_pos : 0 < powerShift 1 1 2 1 :=
  (selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.2.1 1 (by norm_num)

theorem concrete_profile_pos : 0 < powerProfile 1 1 2 1 5 :=
  ((selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.2.2.1 1 (by norm_num)).1 5 (by norm_num)

theorem concrete_threshold_pos_left : 0 < powerThresholdPosition 1 1 2 1 1 :=
  (selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.2.2.2.1

theorem concrete_threshold_pos_right : 0 < powerThresholdPosition 1 1 2 2 1 :=
  (selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.2.2.2.2.2.1

theorem concrete_threshold_shift_pos :
    0 < powerThresholdPosition 1 1 2 2 1 - powerThresholdPosition 1 1 2 1 1 :=
  (selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.2.2.2.2.2.2.2.1

theorem concrete_threshold_shift_eq :
    powerThresholdPosition 1 1 2 2 1 - powerThresholdPosition 1 1 2 1 1
      = powerShift 1 1 2 1 - powerShift 1 1 2 2 :=
  (selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.2.2.2.2.2.2.2.2.1

theorem concrete_threshold_shift_bound :
    powerThresholdPosition 1 1 2 2 1 - powerThresholdPosition 1 1 2 1 1
      < powerShift 1 1 2 1 :=
  (selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.2.2.2.2.2.2.2.2.2.1

theorem concrete_threshold_eq_left :
    powerProfile 1 1 2 1 (powerThresholdPosition 1 1 2 1 1) = 1 :=
  (selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.2.2.2.2.1

theorem concrete_threshold_eq_right :
    powerProfile 1 1 2 2 (powerThresholdPosition 1 1 2 2 1) = 1 :=
  (selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.2.2.2.2.2.2.1

theorem concrete_ode_at_one :
    1 * deriv (deriv (powerProfile 1 1 2 1)) 1
      = 1 * (powerProfile 1 1 2 1 1) ^ (2 : ℝ) := by
  have hprof := (selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.2.2.1 1 (by norm_num)
  exact hprof.2.2.2.1 1 (by norm_num)

theorem concrete_flux :
    -1 * deriv (powerProfile 1 1 2 1) 0 = 1 := by
  have hprof := (selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.2.2.1 1 (by norm_num)
  exact hprof.2.2.2.2.1

theorem concrete_strict_decrease :
    powerProfile 1 1 2 1 1 < powerProfile 1 1 2 1 0 := by
  have hprof := (selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.2.2.1 1 (by norm_num)
  have hanti := hprof.2.1
  have h0 : (0 : ℝ) ∈ Ici 0 := mem_Ici.2 le_rfl
  have h1 : (1 : ℝ) ∈ Ici 0 := mem_Ici.2 zero_le_one
  exact hanti h0 h1 (by norm_num)

theorem concrete_strictAnti :
    StrictAntiOn (powerProfile 1 1 2 1) (Ici 0) :=
  ((selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.2.2.1 1 (by norm_num)).2.1

theorem concrete_contDiff :
    ContDiffOn ℝ ∞ (powerProfile 1 1 2 1) (Ici 0) :=
  ((selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.2.2.1 1 (by norm_num)).2.2.1

theorem concrete_tendsto :
    Tendsto (powerProfile 1 1 2 1) atTop (nhds 0) :=
  ((selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.2.2.1 1 (by norm_num)).2.2.2.2.2

theorem concrete_threshold_tendsto :
    Tendsto (fun j : ℝ => powerThresholdPosition 1 1 2 j 1) atTop
      (nhds ((powerAmplitude 1 1 2 / 1) ^ (1 / powerExponent 2))) :=
  (selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.2.2.2.2.2.2.2.2.2.2.1

theorem concrete_linear_tendsto :
    Tendsto (fun j : ℝ =>
        MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition 1 1 j 1)
      atTop atTop :=
  (selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.2.2.2.2.2.2.2.2.2.2.2.2

theorem concrete_linear_shift :
    MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition 1 1 2 1
        - MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition 1 1 1 1
      = MathlibExt.Biology.Dynamics.MorphogenGradient.decayLength 1 1 * log 2 := by
  have h := (selfEnhancedDegradation_robustness 1 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) concrete_hθc).2.2.2.2.2.2.2.2.2.2.2.2.1
  have h21 : (2 : ℝ) / 1 = 2 := div_one _
  rw [h21] at h
  exact h

end DomainsTest.Biology.SelfEnhancedDegradation
