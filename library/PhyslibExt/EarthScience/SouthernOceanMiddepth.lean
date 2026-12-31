/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Middepth stratification with eddy compensation in the Southern Ocean

The reduced transport balance selects one positive depth beneath the main thermocline.

## i. Overview

A southern circumpolar channel feeds a basin extending into the Northern Hemisphere.
The residual inflow is the wind-driven Ekman transport less an eddy return that grows
linearly with depth. Northern deep-water formation grows quadratically with depth.
The model sets basin mixing-driven upwelling to zero and retains the eddy term.

The two Coriolis frequencies are positive magnitudes. The coefficient `α` uses the
parameter expression in (4.10). The depth `h` marks the base of the middepth cell.

## ii. Key results

- `eddy_compensated_depth_iff` characterizes positive balance by the depth formula.
- `existsUnique_balanced_depth` gives existence and uniqueness in the reduced model.
- `depth_comparison` identifies exactly when the eddy return reduces the depth.

## iii. Table of contents

- A. Positive root of the transport balance
- B. Existence and comparison with the wind-driven depth

## iv. References

- [M. Nikurashin and G. Vallis, *A Theory of the Interhemispheric Meridional Overturning
  Circulation and Associated Stratification* (§4a, pp. 1660–1661, (4.1)–(4.3) and
  (4.7)–(4.10))][nikurashin2012theory].
-/

namespace PhyslibExt.EarthScience.SouthernOceanMiddepth

open Real

variable {Lx ls ρ τ K f₁ f₃ Δb h Ψ₁ Ψ₃ : ℝ}

/-! ## A. Positive root of the transport balance -/

private lemma balance_iff_quadratic (hls : 0 < ls) (hρ : 0 < ρ)
    (hf₁ : 0 < f₁) (hf₃ : 0 < f₃) (hb : 0 < Δb) :
    (τ / (ρ * f₁) - K * (h / ls)) * Lx = Δb * h ^ 2 / f₃ ↔
      h ^ 2 + K * f₃ * Lx / (ls * Δb) * h = τ * f₃ * Lx / (ρ * f₁ * Δb) := by
  field_simp
  constructor <;> intro heq <;> linarith only [heq]

private lemma positive_root_iff {D α : ℝ} (hD : 0 < D) (ha : 0 ≤ α) :
    (0 < h ∧ h ^ 2 + 2 * (D * α) * h = D ^ 2) ↔ h = D * (√(1 + α ^ 2) - α) := by
  have hs := sq_sqrt (show 0 ≤ 1 + α ^ 2 by positivity)
  constructor
  · rintro ⟨hh, heq⟩
    rw [mul_sub, eq_sub_iff_add_eq]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, hs]
    linear_combination heq
  · rintro rfl
    refine ⟨mul_pos hD (sub_pos.mpr ((lt_sqrt ha).mpr (by linarith))), ?_⟩
    linear_combination D ^ 2 * hs

/-- For positive basin span `Lx`, channel width `ls`, density `ρ`, eastward wind stress
`τ`, southern and northern Coriolis magnitudes `f₁, f₃` and shared buoyancy range `Δb`,
let `K ≥ 0` be the eddy diffusivity. With zero basin upwelling the residual channel
transport `Ψ₁ = (τ/(ρ f₁) − K h/ls) Lx` balances northern formation `Ψ₃ = Δb h²/f₃`
at a positive depth exactly when `h = √(τ f₃ Lx/(ρ f₁ Δb)) (√(1 + α²) − α)`, where
`α = K/(2 ls) √(ρ Lx f₁ f₃/(τ Δb))`.

Source: [M. Nikurashin and G. Vallis, *A Theory of the Interhemispheric Meridional
Overturning Circulation and Associated Stratification* (§4a, pp. 1660–1661,
(4.1)–(4.3), (4.8)–(4.9) and the parameter expression in (4.10))][nikurashin2012theory].
The converse follows here by substitution. -/
public theorem eddy_compensated_depth_iff
    (hL : 0 < Lx) (hls : 0 < ls) (hρ : 0 < ρ) (hτ : 0 < τ) (hK : 0 ≤ K)
    (hf₁ : 0 < f₁) (hf₃ : 0 < f₃) (hb : 0 < Δb)
    (h₁ : Ψ₁ = (τ / (ρ * f₁) - K * (h / ls)) * Lx) (h₃ : Ψ₃ = Δb * h ^ 2 / f₃) :
    let α := K / (2 * ls) * √(ρ * Lx * f₁ * f₃ / (τ * Δb))
    (0 < h ∧ Ψ₁ = Ψ₃) ↔
      h = √(τ * f₃ * Lx / (ρ * f₁ * Δb)) * (√(1 + α ^ 2) - α) := by
  intro α
  let D := √(τ * f₃ * Lx / (ρ * f₁ * Δb))
  have hD : 0 < D := by unfold D; positivity
  have ha : 0 ≤ α := by unfold α; positivity
  have hDsq : D ^ 2 = τ * f₃ * Lx / (ρ * f₁ * Δb) := sq_sqrt (by positivity)
  have hs : D * √(ρ * Lx * f₁ * f₃ / (τ * Δb)) = f₃ * Lx / Δb := by
    unfold D
    rw [← sqrt_mul (by positivity)]
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    field_simp
  have hc : 2 * (D * α) = K * f₃ * Lx / (ls * Δb) := by
    unfold α
    rw [mul_left_comm D, hs]
    field_simp
  change (0 < h ∧ Ψ₁ = Ψ₃) ↔ h = D * (√(1 + α ^ 2) - α)
  rw [h₁, h₃, balance_iff_quadratic hls hρ hf₁ hf₃ hb, ← hc, ← hDsq]
  exact positive_root_iff hD ha

/-! ## B. Existence and comparison with the wind-driven depth -/

/-- With positive lengths, density, wind stress, Coriolis magnitudes and buoyancy range,
and nonnegative eddy diffusivity, exactly one positive depth balances the residual
channel transport and northern formation when basin upwelling vanishes. -/
public lemma existsUnique_balanced_depth
    (hL : 0 < Lx) (hls : 0 < ls) (hρ : 0 < ρ) (hτ : 0 < τ) (hK : 0 ≤ K)
    (hf₁ : 0 < f₁) (hf₃ : 0 < f₃) (hb : 0 < Δb) :
    ∃! h : ℝ, 0 < h ∧ (τ / (ρ * f₁) - K * (h / ls)) * Lx = Δb * h ^ 2 / f₃ := by
  have he (h : ℝ) := eddy_compensated_depth_iff (h := h) hL hls hρ hτ hK hf₁ hf₃ hb rfl rfl
  exact ⟨_, (he _).mpr rfl, fun h hh => (he h).mp hh⟩

/-- For positive lengths, density, wind stress, Coriolis magnitudes and buoyancy range,
a positive balanced depth with eddy diffusivity `K ≥ 0` is at most the wind-driven
depth `√(τ f₃ Lx/(ρ f₁ Δb))`. It is strictly smaller exactly when `K > 0`.
The balance omits mixing-driven upwelling in the basin. -/
public lemma depth_comparison
    (hL : 0 < Lx) (hls : 0 < ls) (hρ : 0 < ρ) (hτ : 0 < τ) (hK : 0 ≤ K)
    (hf₁ : 0 < f₁) (hf₃ : 0 < f₃) (hb : 0 < Δb) (hh : 0 < h)
    (heq : (τ / (ρ * f₁) - K * (h / ls)) * Lx = Δb * h ^ 2 / f₃) :
    h ≤ √(τ * f₃ * Lx / (ρ * f₁ * Δb)) ∧
      (h < √(τ * f₃ * Lx / (ρ * f₁ * Δb)) ↔ 0 < K) := by
  have hq := (balance_iff_quadratic hls hρ hf₁ hf₃ hb).mp heq
  have hD : 0 < √(τ * f₃ * Lx / (ρ * f₁ * Δb)) := by positivity
  rw [← sq_le_sq₀ hh.le hD.le, ← sq_lt_sq₀ hh.le hD.le, sq_sqrt (by positivity),
    ← hq, le_add_iff_nonneg_right, lt_add_iff_pos_right]
  refine ⟨by positivity, ?_⟩
  rw [mul_pos_iff_of_pos_right hh, div_pos_iff_of_pos_right (mul_pos hls hb),
    mul_pos_iff_of_pos_right hL, mul_pos_iff_of_pos_right hf₃]

end PhyslibExt.EarthScience.SouthernOceanMiddepth
