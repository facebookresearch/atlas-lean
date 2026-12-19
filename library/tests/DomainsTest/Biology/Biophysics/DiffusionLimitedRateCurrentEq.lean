/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.DiffusionLimitedRateCurrentEq
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Checks for the steady radial current with an interaction potential -/

open MeasureTheory Filter Set Topology WantedExt.Biology.Biophysics.DiffusionLimitedRateWanted

/-! ## Coulomb potential `U(r) = 1/r` with `D = kT = R = 1`

Here `1/β = ∫_1^∞ e^{1/r} r^{-2} dr = e - 1`, with primitive `-e^{1/r}`. -/

private theorem coulomb_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun r : ℝ => -Real.exp r⁻¹) (Real.exp (x⁻¹ / 1) / x ^ 2) x := by
  convert ((hasDerivAt_inv hx.ne').exp).neg using 1
  rw [div_one]
  ring

private theorem coulomb_tendsto : Tendsto (fun r : ℝ => -Real.exp r⁻¹) atTop (𝓝 (-1)) := by
  have h := ((Real.continuous_exp.tendsto 0).comp tendsto_inv_atTop_zero).neg
  simpa [Function.comp_def] using h

private theorem coulomb_continuousWithinAt :
    ContinuousWithinAt (fun r : ℝ => -Real.exp r⁻¹) (Ici 1) 1 :=
  (coulomb_hasDerivAt one_pos).continuousAt.continuousWithinAt

private theorem coulomb_integrableOn :
    IntegrableOn (fun r : ℝ => Real.exp (r⁻¹ / 1) / r ^ 2) (Ioi 1) :=
  integrableOn_Ioi_deriv_of_nonneg coulomb_continuousWithinAt
    (fun _ hx => coulomb_hasDerivAt (zero_lt_one.trans hx)) (fun _ _ => by positivity)
    coulomb_tendsto

private theorem coulomb_invBeta : invBeta 1 1 (fun r => r⁻¹) = Real.exp 1 - 1 := by
  show ∫ r in Ioi (1 : ℝ), Real.exp (r⁻¹ / 1) / r ^ 2 = _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto coulomb_continuousWithinAt
    (fun _ hx => coulomb_hasDerivAt (zero_lt_one.trans hx)) coulomb_integrableOn coulomb_tendsto,
    inv_one]
  ring

private theorem coulomb_hasDerivWithinAt (r : ℝ) (hr : 1 ≤ r) :
    HasDerivWithinAt (fun r : ℝ => r⁻¹) (-(r ^ 2)⁻¹) (Ici 1) r :=
  (hasDerivAt_inv (zero_lt_one.trans_le hr).ne').hasDerivWithinAt

/-- Existence: in the Coulomb potential there is a steady profile with bulk value `2`. -/
example : ∃ (n : ℝ → ℝ) (J : ℝ), IsSteadyProfile 1 1 1 (fun r => -(r ^ 2)⁻¹) n J ∧ n 1 = 0 ∧
    Tendsto n atTop (𝓝 2) :=
  (current_eq 1 1 1 one_pos one_pos one_pos (fun r => r⁻¹) (fun r => -(r ^ 2)⁻¹)
    coulomb_hasDerivWithinAt tendsto_inv_atTop_zero coulomb_integrableOn 2).1

/-- Existence also holds for a negative bulk value. -/
example : ∃ (n : ℝ → ℝ) (J : ℝ), IsSteadyProfile 1 1 1 (fun r => -(r ^ 2)⁻¹) n J ∧ n 1 = 0 ∧
    Tendsto n atTop (𝓝 (-3)) :=
  (current_eq 1 1 1 one_pos one_pos one_pos (fun r => r⁻¹) (fun r => -(r ^ 2)⁻¹)
    coulomb_hasDerivWithinAt tendsto_inv_atTop_zero coulomb_integrableOn (-3)).1

/-- Uniqueness: in the Coulomb potential, bulk value `2` forces the current `8π / (e - 1)`. -/
example (n : ℝ → ℝ) (J : ℝ) (hn : IsSteadyProfile 1 1 1 (fun r => -(r ^ 2)⁻¹) n J)
    (hnR : n 1 = 0) (hlim : Tendsto n atTop (𝓝 2)) :
    J = 8 * Real.pi / (Real.exp 1 - 1) := by
  rw [(current_eq 1 1 1 one_pos one_pos one_pos (fun r => r⁻¹) (fun r => -(r ^ 2)⁻¹)
    coulomb_hasDerivWithinAt tendsto_inv_atTop_zero coulomb_integrableOn 2).2 n J hn hnR hlim,
    coulomb_invBeta]
  ring

/-! ## Zero potential: Smoluchowski's `1/β = 1/R` -/

private theorem zero_hasDerivAt (kT : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun r : ℝ => -r⁻¹) (Real.exp (0 / kT) / x ^ 2) x := by
  convert (hasDerivAt_inv hx.ne').neg using 1
  simp

private theorem zero_tendsto : Tendsto (fun r : ℝ => -r⁻¹) atTop (𝓝 0) := by
  simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg

private theorem zero_continuousWithinAt {R : ℝ} (hR : 0 < R) :
    ContinuousWithinAt (fun r : ℝ => -r⁻¹) (Ici R) R :=
  (zero_hasDerivAt 1 hR).continuousAt.continuousWithinAt

private theorem zero_integrableOn (kT : ℝ) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun r : ℝ => Real.exp (0 / kT) / r ^ 2) (Ioi R) :=
  integrableOn_Ioi_deriv_of_nonneg (zero_continuousWithinAt hR)
    (fun _ hx => zero_hasDerivAt kT (hR.trans hx)) (fun _ _ => by positivity) zero_tendsto

private theorem zero_invBeta (kT : ℝ) {R : ℝ} (hR : 0 < R) :
    invBeta kT R (fun _ => 0) = R⁻¹ := by
  show ∫ r in Ioi R, Real.exp (0 / kT) / r ^ 2 = R⁻¹
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (zero_continuousWithinAt hR)
    (fun _ hx => zero_hasDerivAt kT (hR.trans hx)) (fun _ _ => by positivity) zero_tendsto]
  simp

/-- With no interaction the current is Smoluchowski's `J = 4π D R n₀`. -/
example (D kT R : ℝ) (hD : 0 < D) (hkT : 0 < kT) (hR : 0 < R) (n₀ : ℝ) (n : ℝ → ℝ) (J : ℝ)
    (hn : IsSteadyProfile D kT R (fun _ => 0) n J) (hnR : n R = 0)
    (hlim : Tendsto n atTop (𝓝 n₀)) :
    J = 4 * Real.pi * D * R * n₀ := by
  rw [(current_eq D kT R hD hkT hR (fun _ => 0) (fun _ => 0)
    (fun _ _ => hasDerivWithinAt_const _ _ _) tendsto_const_nhds (zero_integrableOn kT hR)
    n₀).2 n J hn hnR hlim, zero_invBeta kT hR, div_inv_eq_mul]
  ring

/-! ## General corollaries -/

/-- Zero bulk density carries zero current. -/
example (D kT R : ℝ) (hD : 0 < D) (hkT : 0 < kT) (hR : 0 < R) (U U' : ℝ → ℝ)
    (hU : ∀ r, R ≤ r → HasDerivWithinAt U (U' r) (Ici R) r) (hU0 : Tendsto U atTop (𝓝 0))
    (hint : IntegrableOn (fun r => Real.exp (U r / kT) / r ^ 2) (Ioi R)) (n : ℝ → ℝ) (J : ℝ)
    (hn : IsSteadyProfile D kT R U' n J) (hnR : n R = 0) (hlim : Tendsto n atTop (𝓝 0)) :
    J = 0 := by
  simpa using (current_eq D kT R hD hkT hR U U' hU hU0 hint 0).2 n J hn hnR hlim

/-- For positive bulk density the rate constant is `k_D = J / n₀ = 4π D β`. -/
example (D kT R : ℝ) (hD : 0 < D) (hkT : 0 < kT) (hR : 0 < R) (U U' : ℝ → ℝ)
    (hU : ∀ r, R ≤ r → HasDerivWithinAt U (U' r) (Ici R) r) (hU0 : Tendsto U atTop (𝓝 0))
    (hint : IntegrableOn (fun r => Real.exp (U r / kT) / r ^ 2) (Ioi R)) (n₀ : ℝ)
    (hn₀ : 0 < n₀) (n : ℝ → ℝ) (J : ℝ) (hn : IsSteadyProfile D kT R U' n J) (hnR : n R = 0)
    (hlim : Tendsto n atTop (𝓝 n₀)) :
    J / n₀ = 4 * Real.pi * D / invBeta kT R U := by
  rw [(current_eq D kT R hD hkT hR U U' hU hU0 hint n₀).2 n J hn hnR hlim]
  field_simp
