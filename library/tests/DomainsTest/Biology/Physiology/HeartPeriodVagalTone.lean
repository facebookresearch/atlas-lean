/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.HeartPeriodVagalTone

/-!
# Tests of the minimal model of heart period and vagal tone

The respiratory gate is one half at zero, the baroreflex choice selects the linear or the
sigmoidal form, and the model's value records the zero of the sigmoidal baroreflex at normal mean
arterial pressure.
-/

namespace DomainsTest.Biology.Physiology.HeartPeriodVagalTone

open WantedExt.Biology.HeartPeriodVagalToneWanted

example (a : ℝ) : respiratoryGate a 0 = 1 / 2 := by
  simp [respiratoryGate, Real.sigmoid_zero]

example (γ δ V_c R_s T : ℝ) :
    baroreflex true γ δ V_c R_s T = linearBaroreflex γ δ V_c R_s T := rfl

example (γ δ V_c R_s T : ℝ) :
    baroreflex false γ δ V_c R_s T = sigmoidBaroreflex γ δ V_c R_s T := rfl

example (V_c R_s : ℝ) : meanArterialPressure V_c R_s 2 = V_c * R_s / 2 := rfl

example (S₁ S₂ c₀ c₁ c₂ c₃ k₂ a γ V_c R_s T_L0 C_VN0 S_M : ℝ)
    (hV_c : 0 < V_c) (hR_s : 0 < R_s) (linearized : Bool) (A V_A q : ℝ → ℝ) (I : Set ℝ) :
    sigmoidBaroreflex γ 1 V_c R_s (V_c * R_s / 1) = 0 :=
  (minimalModel S₁ S₂ c₀ c₁ c₂ c₃ k₂ a γ 1 V_c R_s T_L0 C_VN0 S_M hV_c hR_s one_pos
    linearized A V_A q I).2.2.2.2.2.1

-- Without modulation the two rates are autonomous.
example (S₁ S₂ c₀ c₂ c₃ k₂ γ δ V_c R_s T_L0 C_VN0 S_M ω t x y : ℝ)
    (hS₁ : S₁ ≠ 0) (hS₂ : S₂ ≠ 0) (hV_c : 0 < V_c) (hR_s : 0 < R_s) (hδ : 0 < δ)
    (hω : 0 < ω) :
    (sinusoidalReduction S₁ S₂ c₀ c₂ c₃ k₂ γ δ V_c R_s T_L0 C_VN0 S_M 0 ω
      hS₁ hS₂ hV_c hR_s hδ hω t x y).val =
      (-S₁ * (x - T_L0) + c₀ * y - S_M,
       -S₂ * (y - C_VN0) + c₂ * k₂ + c₃ * linearBaroreflex γ δ V_c R_s x) := by
  simpa only [zero_mul, sub_zero] using
    (sinusoidalReduction S₁ S₂ c₀ c₂ c₃ k₂ γ δ V_c R_s T_L0 C_VN0 S_M 0 ω
      hS₁ hS₂ hV_c hR_s hδ hω t x y).property

-- Positive γ is allowed: here b₂ = -1, so x enters with a plus sign.
example (t x y : ℝ) :
    (sinusoidalReduction 1 1 2 1 4 3 1 1 1 1 2 0 1 3 1 one_ne_zero one_ne_zero
      one_pos one_pos one_pos one_pos t x y).val =
      (-(x - 1) + 2 * y, -(y - 2) + x - 3 * Real.sin t) := by
  norm_num [sinusoidalReduction]

end DomainsTest.Biology.Physiology.HeartPeriodVagalTone
