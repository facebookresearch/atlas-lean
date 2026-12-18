/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.OverdampedSmoluchowski
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stratonovich steady velocity in a tilted periodic potential

Let `W(x) = exp(+βŨ(x))` be the integrating factor for the constant-current equation. The
stationary density at `x` is proportional to the integral of `W` over `[x, x + L]` divided by
`W(x)`. The same integrating factor gives uniqueness even at zero force.

## References

- [P. Reimann, *Brownian motors: noisy transport far from equilibrium*
  (§2.5, Eqs. (2.36)–(2.38))][reimann2002brownian].
- Background on normalization: [H. Risken, *The Fokker–Planck Equation: Methods of Solution and
  Applications* (2nd ed., Ch. 11, §11.2)][risken1989fokkerplanck].
-/

namespace WantedExt.Biology.Biophysics.StratonovichSteadyVelocityWanted

open MeasureTheory WantedExt.Biology.OverdampedSmoluchowskiWanted

-- Integral over a cell whose left endpoint is free to move.
private noncomputable def cell (w : ℝ → ℝ) (L x : ℝ) : ℝ := ∫ y in x..x + L, w y

-- Differentiating the moving integral leaves the endpoint contributions.
private lemma cell_hasDerivAt {w : ℝ → ℝ} (hw : Continuous w) (L x : ℝ) :
    HasDerivAt (cell w L) (w (x + L) - w x) x := by
  let A (z : ℝ) := ∫ y in 0..z, w y
  have hA (z : ℝ) : HasDerivAt A (w z) z := (hw.integral_hasStrictDerivAt 0 z).hasDerivAt
  have heq : cell w L = fun z ↦ A (z + L) - A z := by
    funext z
    exact (intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable 0 (z + L))
      (hw.intervalIntegrable 0 z)).symm
  rw [heq]
  simpa [Function.comp_def, Pi.sub_def] using
    (((hA (x + L)).comp x ((hasDerivAt_id x).add_const L)).sub (hA x))

-- For a positive weight with a constant multiplier under a period shift, the ratio of
-- its moving integral to the weight is positive and periodic: the multipliers cancel.
private lemma cell_ratio {w : ℝ → ℝ} {L r : ℝ} (hL : 0 < L) (hw : ContDiff ℝ 1 w)
    (hwpos : ∀ x, 0 < w x) (hr : r ≠ 0) (hshift : ∀ x, w (x + L) = r * w x) :
    ContDiff ℝ 1 (fun x ↦ cell w L x / w x) ∧ (∀ x, 0 < cell w L x / w x) ∧
      Function.Periodic (fun x ↦ cell w L x / w x) L := by
  have hd := cell_hasDerivAt hw.continuous L
  have hc : ContDiff ℝ 1 (cell w L) := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hd x).differentiableAt, by
      rw [funext fun x ↦ (hd x).deriv]
      exact (hw.continuous.comp (continuous_id.add continuous_const)).sub hw.continuous⟩
  refine ⟨hc.div hw (fun x ↦ (hwpos x).ne'), fun x ↦ div_pos ?_ (hwpos x), fun x ↦ ?_⟩
  · have hlt : x < x + L := lt_add_of_pos_right x hL
    exact intervalIntegral.integral_pos hlt hw.continuous.continuousOn (fun y _ ↦ (hwpos y).le)
      ⟨x, Set.left_mem_Icc.mpr hlt.le, hwpos x⟩
  · change cell w L (x + L) / w (x + L) = cell w L x / w x
    have hcell : cell w L (x + L) = r * cell w L x := by
      unfold cell
      rw [← intervalIntegral.integral_comp_add_right (f := w) (a := x) (b := x + L) L,
        funext hshift, intervalIntegral.integral_const_mul]
    rw [hcell, hshift, mul_div_mul_left _ _ hr]

-- The integrating factor for the constant-current equation.
private noncomputable def weight (β F : ℝ) (U : ℝ → ℝ) (x : ℝ) :=
  Real.exp (β * tiltedPotential U F x)

-- A smooth tilted potential gives a smooth, strictly positive integrating factor.
private lemma weight_contDiff {β F : ℝ} {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) :
    ContDiff ℝ 1 (weight β F U) := by
  change ContDiff ℝ 1 (fun x ↦ Real.exp (β * (U x - F * x)))
  have hU' : ContDiff ℝ 1 U := hU.of_le (by decide)
  exact (contDiff_const.mul (hU'.sub (contDiff_const.mul contDiff_id))).exp

-- The current is the derivative of the weighted density, up to a nonvanishing factor.
private lemma weighted_deriv {β γ D F : ℝ} {U P : ℝ → ℝ} (hU : Differentiable ℝ U)
    (hP : Differentiable ℝ P) (hDβ : D * β = 1 / γ) (x : ℝ) :
    D * deriv (fun y ↦ weight β F U y * P y) x =
      -weight β F U x * probabilityCurrent γ D F U (fun y _ ↦ P y) x 0 := by
  have ht : HasDerivAt (tiltedPotential U F) (deriv U x - F) x := by
    change HasDerivAt (fun y ↦ U y - F * y) _ x
    simpa [Pi.sub_def] using
      ((hU x).hasDerivAt.sub ((hasDerivAt_id x).const_mul F))
  have hw : HasDerivAt (weight β F U) (weight β F U x * (β * (deriv U x - F))) x :=
    (ht.const_mul β).exp
  change D * deriv (weight β F U * P) x = _
  rw [(hw.mul (hP x).hasDerivAt).deriv]
  unfold probabilityCurrent
  linear_combination weight β F U x * (deriv U x - F) * P x * hDβ

-- Equal cell masses force the two continuous densities to agree somewhere (Rolle's
-- theorem on the primitive of their difference).
private lemma exists_agreement {P Q : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hP : Continuous P)
    (hQ : Continuous Q) (hmass : (∫ y in 0..L, P y) = ∫ y in 0..L, Q y) :
    ∃ x, P x = Q x := by
  let A (z : ℝ) := ∫ y in 0..z, (P y - Q y)
  have hd (x : ℝ) : HasDerivAt A (P x - Q x) x :=
    ((hP.sub hQ).integral_hasStrictDerivAt 0 x).hasDerivAt
  have he : A 0 = A L := by
    simp [A, intervalIntegral.integral_sub (hP.intervalIntegrable 0 L)
      (hQ.intervalIntegrable 0 L), hmass]
  have hc : Continuous A := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  obtain ⟨x, -, hx⟩ := exists_hasDerivAt_eq_zero hL hc.continuousOn he (fun x _ ↦ hd x)
  exact ⟨x, sub_eq_zero.mp hx⟩

-- At an agreement point and its period translate the weighted difference vanishes. Rolle's
-- theorem gives equality of the currents; then the weighted difference is constant everywhere.
private lemma stationary_unique {L γ D β F j k : ℝ} {U P Q : ℝ → ℝ}
    (hL : 0 < L) (hD : D ≠ 0) (hDβ : D * β = 1 / γ) (hU : ContDiff ℝ 2 U)
    (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q)
    (hPr : IsReducedDensity L (fun y _ ↦ P y)) (hQr : IsReducedDensity L (fun y _ ↦ Q y))
    (hj : ∀ x, probabilityCurrent γ D F U (fun y _ ↦ P y) x 0 = j)
    (hk : ∀ x, probabilityCurrent γ D F U (fun y _ ↦ Q y) x 0 = k) : P = Q := by
  let w := weight β F U
  let W := w * P - w * Q
  have hw : Differentiable ℝ w := (weight_contDiff hU).differentiable (by decide)
  have hPd := hP.differentiable (by decide)
  have hQd := hQ.differentiable (by decide)
  have hWd : Differentiable ℝ W := (hw.mul hPd).sub (hw.mul hQd)
  have hflux (x : ℝ) : D * deriv W x = -w x * (j - k) := by
    have hp := weighted_deriv (hU.differentiable (by decide)) hPd hDβ (F := F) x
    have hq := weighted_deriv (hU.differentiable (by decide)) hQd hDβ (F := F) x
    rw [hj] at hp
    rw [hk] at hq
    change D * deriv (w * P) x = -w x * j at hp
    change D * deriv (w * Q) x = -w x * k at hq
    rw [show deriv W x = _ from deriv_sub ((hw.mul hPd) x) ((hw.mul hQd) x)]
    linear_combination hp - hq
  obtain ⟨-, hPper, -, hPm⟩ := hPr 0 le_rfl
  obtain ⟨-, hQper, -, hQm⟩ := hQr 0 le_rfl
  obtain ⟨a, ha⟩ := exists_agreement hL hP.continuous hQ.continuous (hPm.trans hQm.symm)
  have hWa : W a = 0 := by simp [W, ha]
  have hWb : W (a + L) = 0 := by simp [W, hPper a, hQper a, ha]
  obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero (lt_add_of_pos_right a hL)
    hWd.continuous.continuousOn (hWa.trans hWb.symm)
  have hjk : j - k = 0 := by
    have he := hflux c
    rw [hc, mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr (Real.exp_ne_zero _))
  have hzero (x : ℝ) : deriv W x = 0 := by
    have he := hflux x
    rw [hjk, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hD
  funext x
  have he := (is_const_of_deriv_eq_zero hWd hzero x a).trans hWa
  exact mul_left_cancel₀ (Real.exp_ne_zero _) (sub_eq_zero.mp he)

-- Integrating the drift over a period contributes the flux times the length: the diffusion
-- correction is the integral of a derivative of a periodic density and hence vanishes.
private lemma velocity_eq_period_mul {L γ D F j : ℝ} {U P : ℝ → ℝ} (hP : ContDiff ℝ 1 P)
    (hper : Function.Periodic P L)
    (hj : ∀ x, probabilityCurrent γ D F U (fun y _ ↦ P y) x 0 = j) :
    meanDriftVelocity L γ F U (fun y _ ↦ P y) 0 = L * j := by
  have drift (x : ℝ) : -(deriv U x - F) / γ * P x = j + D * deriv P x := by
    rw [← hj x]
    unfold probabilityCurrent
    ring
  have hFTC := intervalIntegral.integral_deriv_eq_sub (a := 0) (b := L)
    (fun y _ ↦ (hP.differentiable (by decide)) y)
    ((hP.continuous_deriv (by decide)).intervalIntegrable 0 L)
  have hPL : P L = P 0 := by simpa using hper 0
  unfold meanDriftVelocity
  rw [funext drift, intervalIntegral.integral_add intervalIntegrable_const
    (((hP.continuous_deriv (by decide)).intervalIntegrable 0 L).const_mul D),
    intervalIntegral.integral_const_mul, hFTC, hPL, intervalIntegral.integral_const]
  simp

-- Translating one period multiplies the integrating factor exp(+βŨ) by exp(-βFL).
private lemma weight_shift {U : ℝ → ℝ} {L : ℝ} (hper : Function.Periodic U L) (β F x : ℝ) :
    weight β F U (x + L) = Real.exp (-β * F * L) * weight β F U x := by
  unfold weight tiltedPotential
  rw [hper x, ← Real.exp_add]
  congr 1
  ring

-- For a constant potential and nonzero tilt the weight is its own derivative divided by
-- the exponential rate, so the cell integral reduces to an endpoint difference.
private lemma flat_cell {β F : ℝ} (hbF : β * F ≠ 0) (L c x : ℝ) :
    let w := weight β F (fun _ ↦ c)
    cell w L x = w x * (1 - Real.exp (-β * F * L)) / (β * F) := by
  intro w
  have hd (y : ℝ) : HasDerivAt w (w y * (-(β * F))) y := by
    have ht : HasDerivAt (fun z : ℝ ↦ c - F * z) (-F) y := by
      simpa using (((hasDerivAt_id y).const_mul F).const_sub c)
    change HasDerivAt (fun z ↦ Real.exp (β * (c - F * z))) _ y
    simpa [w, weight, tiltedPotential] using (ht.const_mul β).exp
  have hprim (y : ℝ) : HasDerivAt (fun z ↦ w z / (-(β * F))) (w y) y := by
    simpa [neg_ne_zero.mpr hbF, hbF] using (hd y).div_const (-(β * F))
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun y ↦ (hd y).continuousAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hprim y)
    (hc.intervalIntegrable x (x + L))
  have hs : w (x + L) = Real.exp (-β * F * L) * w x := weight_shift (fun _ ↦ rfl) β F x
  unfold cell
  rw [he, hs]
  ring

-- Only the numerator can change sign: all dimensional factors and the cell mass are positive.
private lemma sign_drift {L D B β : ℝ} (hL : 0 < L) (hD : 0 < D) (hB : 0 < B) (hβ : 0 < β)
    (F : ℝ) : Real.sign (L * (D * (1 - Real.exp (-β * F * L)) / B)) = Real.sign F := by
  rcases lt_trichotomy F 0 with hn | rfl | hp
  · have ht := mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hβ) hn) hL
    have hnum := sub_neg.mpr (Real.one_lt_exp_iff.mpr ht)
    exact (Real.sign_of_neg (mul_neg_of_pos_of_neg hL
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hD hnum) hB))).trans (Real.sign_of_neg hn).symm
  · simp
  · have ht := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) hp) hL
    have hnum := sub_pos.mpr (Real.exp_lt_one_iff.mpr ht)
    exact (Real.sign_of_pos (mul_pos hL (div_pos (mul_pos hD hnum) hB))).trans
      (Real.sign_of_pos hp).symm

-- Normalize the positive periodic cell ratio. Multiplying the density by the integrating
-- factor exp(+βŨ) leaves the moving integral divided by a constant, so its flux is explicit.
private lemma stationary_profile {L γ D β F B : ℝ} {U : ℝ → ℝ} (hL : 0 < L)
    (hDβ : D * β = 1 / γ) (hU : ContDiff ℝ 2 U) (hper : Function.Periodic U L)
    (hB : B = ∫ x in 0..L, cell (weight β F U) L x / weight β F U x) :
    let P x := cell (weight β F U) L x / weight β F U x / B
    0 < B ∧ ContDiff ℝ 1 P ∧ IsReducedDensity L (fun y _ ↦ P y) ∧
      ∀ x, probabilityCurrent γ D F U (fun y _ ↦ P y) x 0 =
        D * (1 - Real.exp (-β * F * L)) / B := by
  intro P
  let w := weight β F U
  let r := Real.exp (-β * F * L)
  have hw : ContDiff ℝ 1 w := weight_contDiff hU
  have hwpos (x : ℝ) : 0 < w x := Real.exp_pos _
  have hs (x : ℝ) : w (x + L) = r * w x := weight_shift hper β F x
  obtain ⟨hC, hpos, hperiod⟩ := cell_ratio hL hw hwpos (Real.exp_ne_zero _) hs
  have hBpos : 0 < B := hB ▸ intervalIntegral.integral_pos hL hC.continuous.continuousOn
    (fun y _ ↦ (hpos y).le) ⟨0, Set.left_mem_Icc.mpr hL.le, hpos 0⟩
  have hP : ContDiff ℝ 1 P := hC.div_const B
  refine ⟨hBpos, hP, fun _ _ ↦ ⟨fun x ↦ (div_pos (hpos x) hBpos).le,
    fun x ↦ congrArg (· / B) (hperiod x), hP.continuous.intervalIntegrable 0 L, ?_⟩, ?_⟩
  · change (∫ x in 0..L, cell w L x / w x / B) = 1
    rw [intervalIntegral.integral_div, ← hB, div_self hBpos.ne']
  · intro x
    have he : (fun y ↦ w y * P y) = fun y ↦ cell w L y / B := by
      funext y
      change w y * (cell w L y / w y / B) = _
      field_simp [(hwpos y).ne']
    have hd := weighted_deriv (hU.differentiable (by decide)) (hP.differentiable (by decide)) hDβ
      (F := F) x
    change D * deriv (fun y ↦ w y * P y) x = -w x * _ at hd
    rw [he, ((cell_hasDerivAt hw.continuous L x).div_const B).deriv, hs] at hd
    apply mul_left_cancel₀ (hwpos x).ne'
    change w x * _ = w x * (D * (1 - r) / B)
    linear_combination hd

-- The arbitrary constant in a flat potential cancels between the inner weight and its inverse.
private lemma flat_mass {β F : ℝ} (hbF : β * F ≠ 0) (L c : ℝ) :
    let w := weight β F (fun _ ↦ c)
    (∫ x in 0..L, cell w L x / w x) = L * (1 - Real.exp (-β * F * L)) / (β * F) := by
  intro w
  have he (x : ℝ) : cell w L x / w x = (1 - Real.exp (-β * F * L)) / (β * F) := by
    rw [div_eq_iff (show w x ≠ 0 from Real.exp_ne_zero _), flat_cell hbF L c x]
    ring
  rw [funext he, intervalIntegral.integral_const]
  simp [mul_div_assoc]

/-- Let `L > 0` be the spatial period, `γ > 0` the friction, `kB > 0` the Boltzmann constant,
`T > 0` the temperature, `U` a `C²`, `L`-periodic potential, and `F` any real force.
Set `β = (kB * T)⁻¹`, `D = (β * γ)⁻¹` and `Ũ(x) = U(x) - F * x`.

There is exactly one stationary density: a nonnegative `C¹`, `L`-periodic function `P`
with integral one on `[0, L]` and spatially constant Smoluchowski probability current.
The same `P` is used at each time, so the current and velocity may be evaluated at time zero.
With `B = ∫₀ᴸ exp(-β * Ũ(x)) (∫ₓˣ⁺ᴸ exp(β * Ũ(y)) dy) dx`, its constant current and mean
velocity satisfy `J = D * (1 - exp(-β * F * L)) / B` and `v = L * J`.

The denominator `B` is positive, `v` has the sign of `F`, and `v = 0` exactly at zero force.
For any constant `U` and `F ≠ 0`, `B = L * (1 - exp(-β * F * L)) / (β * F)` and
`v = D * β * F = F / γ`. In the flat-potential gauge `U = 0`, the inner integral is
`exp(-β * F * x) * (1 - exp(-β * F * L)) / (β * F)` for every `x` when `F ≠ 0`.

Sources for the stationary state and current formula: H. Risken, *The Fokker–Planck Equation*,
2nd ed. (1989), Ch. 11, §11.2, https://doi.org/10.1007/978-3-642-61544-3; P. Reimann,
“Brownian motors: noisy transport far from equilibrium”, *Physics Reports* 361(2–4) (2002),
57–265, Sec. 2.5, Eqs. (2.36)–(2.38) and the following discussion of the sign,
https://doi.org/10.1016/S0370-1573(01)00081-3. The denominator positivity, zero-force
criterion and flat-potential evaluations are derived here from these formulas. -/
public theorem stratonovich_steady_velocity (L γ kB T F : ℝ) (hL : 0 < L) (hγ : 0 < γ)
    (hkB : 0 < kB) (hT : 0 < T) (U : ℝ → ℝ) (hU : ContDiff ℝ 2 U)
    (hperiod : Function.Periodic U L) :
    let β := (kB * T)⁻¹
    let D := (β * γ)⁻¹
    let inner (x : ℝ) := ∫ y in x..x + L, Real.exp (β * tiltedPotential U F y)
    let denom := ∫ x in 0..L, Real.exp (-β * tiltedPotential U F x) * inner x
    let current (P : ℝ → ℝ) (x : ℝ) := probabilityCurrent γ D F U (fun y _ ↦ P y) x 0
    let velocity (P : ℝ → ℝ) := meanDriftVelocity L γ F U (fun x _ ↦ P x) 0
    let IsStationary (P : ℝ → ℝ) := ContDiff ℝ 1 P ∧
      IsReducedDensity L (fun x _ ↦ P x) ∧ ∀ x, current P x = current P 0
    (∃! P, IsStationary P) ∧ 0 < denom ∧
      (∀ P, IsStationary P →
        current P 0 = D * (1 - Real.exp (-β * F * L)) / denom ∧
          velocity P = L * current P 0 ∧ Real.sign (velocity P) = Real.sign F ∧
          (velocity P = 0 ↔ F = 0)) ∧
      ((∀ x, U x = U 0) → F ≠ 0 →
        denom = L * (1 - Real.exp (-β * F * L)) / (β * F) ∧
          ∀ P, IsStationary P → velocity P = D * β * F ∧ velocity P = F / γ) ∧
      ((∀ x, U x = 0) → F ≠ 0 → ∀ x,
        inner x = Real.exp (-β * F * x) * (1 - Real.exp (-β * F * L)) / (β * F)) := by
  intro β D inner denom current velocity IsStationary
  have hβ : 0 < β := inv_pos.mpr (mul_pos hkB hT)
  have hD : 0 < D := inv_pos.mpr (mul_pos hβ hγ)
  have hDβ : D * β = 1 / γ := by
    change (β * γ)⁻¹ * β = 1 / γ
    field_simp
  let w := weight β F U
  let Q x := cell w L x / w x / denom
  have hB : denom = ∫ x in 0..L, cell w L x / w x := by
    apply intervalIntegral.integral_congr
    intro x _
    change Real.exp (-β * tiltedPotential U F x) * inner x = inner x / Real.exp _
    rw [neg_mul, Real.exp_neg, div_eq_inv_mul]
  obtain ⟨hBpos, hQ, hQr, hJ⟩ := stationary_profile hL hDβ hU hperiod hB
  have hstat : IsStationary Q := ⟨hQ, hQr, fun x ↦ (hJ x).trans (hJ 0).symm⟩
  have huniq (P : ℝ → ℝ) (hp : IsStationary P) : P = Q :=
    stationary_unique hL hD.ne' hDβ hU hp.1 hQ hp.2.1 hQr hp.2.2 hJ
  refine ⟨⟨Q, hstat, huniq⟩, hBpos, ?_, ?_, ?_⟩
  · intro P hp
    have hcur : current P 0 = D * (1 - Real.exp (-β * F * L)) / denom := huniq P hp ▸ hJ 0
    have hv : velocity P = L * current P 0 :=
      velocity_eq_period_mul hp.1 (hp.2.1 0 le_rfl).2.1 hp.2.2
    have hs : Real.sign (velocity P) = Real.sign F := by
      rw [hv, hcur]
      exact sign_drift hL hD hBpos hβ F
    exact ⟨hcur, hv, hs, by rw [← Real.sign_eq_zero_iff, hs, Real.sign_eq_zero_iff]⟩
  · intro hflat hF
    refine ⟨?_, ?_⟩
    · rw [hB]
      dsimp only [w]
      rw [funext hflat]
      exact flat_mass (mul_ne_zero hβ.ne' hF) L (U 0)
    · intro P hp
      have hv : velocity P = F / γ := by
        change (∫ x in 0..L, -(deriv U x - F) / γ * P x) = F / γ
        rw [funext hflat]
        simp only [deriv_const, zero_sub, neg_neg, intervalIntegral.integral_const_mul,
          (hp.2.1 0 le_rfl).2.2.2, mul_one]
      exact ⟨hv.trans (by rw [hDβ]; ring), hv⟩
  · intro hflat hF x
    change cell (weight β F U) L x = _
    rw [funext hflat, flat_cell (mul_ne_zero hβ.ne' hF)]
    simp [weight, tiltedPotential, mul_assoc]

end WantedExt.Biology.Biophysics.StratonovichSteadyVelocityWanted
