/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.LaminarFlowPorts
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Taylor–Aris dispersion in a circular tube

Long-time effective axial diffusivity `D + U ^ 2 * R ^ 2 / (48 * D)` for a passive, nonreacting
solute in steady cylindrical Poiseuille flow through a straight circular tube of radius `R > 0`.

## i. Overview

This module proves `WantedExt.Chemistry.taylorAris_dispersion` for steady, fully developed
Poiseuille flow in a straight circular tube of radius `R > 0`, signed mean axial velocity `U`,
and constant isotropic molecular diffusivity `D > 0`, retiring
`WantedExt.Chemistry.TaylorArisDispersionWanted`.

Part A matches the cross-sectional Poiseuille velocity profile `u r = 2 * U * (1 - r ^ 2 / R ^ 2)`
to `FlowCoordinateBernoulli.pipePoiseuilleVelocity` and evaluates the weighted polynomial mean
`R ^ 2 / 12`. Part B introduces the explicit quartic radial corrector
`χ₀ r = -(U / (4 * D)) * (r ^ 2 - r ^ 4 / (2 * R ^ 2) - R ^ 2 / 3)` and checks its derivatives
and zero weighted mean. Part C proves uniqueness of `derivWithin χ (Icc 0 R)` for any `C²`
corrector via the mean value theorem and derives the flux–energy identity
`D_eff - D = D * ⟨(χ')²⟩` by integration by parts. Part D assembles
`WantedExt.Chemistry.taylorAris_dispersion`, including positivity and flow-reversal invariance.

## ii. Key results

- `WantedExt.Chemistry.taylorAris_dispersion`: proves the parabolic profile, existence of a `C²`
  radial corrector, the weighted mean `R ^ 2 / 12`, uniqueness of the radial derivative, the
  flux–energy identity, the effective diffusivity `D + U ^ 2 * R ^ 2 / (48 * D)`, sign properties,
  and flow-reversal invariance.

## iii. Table of contents

- A. Cross-sectional Poiseuille velocity profile and weighted polynomial mean
- B. Explicit quartic radial corrector
- C. Uniqueness of the radial derivative and flux–energy identity
- D. Taylor–Aris dispersion theorem

## iv. References

- G. I. Taylor, *Dispersion of soluble matter in solvent flowing slowly through a tube*,
  Proceedings of the Royal Society of London. Series A 219 (1953), 186–203,
  https://doi.org/10.1098/rspa.1953.0139 (not read; unverified).
- R. Aris, *On the dispersion of a solute in a fluid flowing through a tube*,
  Proceedings of the Royal Society of London. Series A 235 (1956), 67–77,
  https://doi.org/10.1098/rspa.1956.0065 (not read; unverified).
- H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed., Pearson Education (2016),
  §18.4.4, Eq. (18-33) (not read; unverified).
- `FlowCoordinateBernoulli.pipePoiseuilleVelocity` and `FlowCoordinateBernoulli.pipeMeanVelocity_eq`
  (`PhyslibExt.FluidDynamics.LaminarFlowPorts`).
-/

@[expose] public section

open Set MeasureTheory

namespace WantedExt.Chemistry

/-! ## A. Cross-sectional Poiseuille velocity profile and weighted polynomial mean -/

private lemma pipeProfile_eq {μ R : ℝ} (G U z : ℝ)
    (hμ : 0 < μ) (hR : 0 < R)
    (hU : FlowCoordinateBernoulli.pipeMeanVelocity G μ R z = U) (r : ℝ) :
    FlowCoordinateBernoulli.pipePoiseuilleVelocity G μ R
      (FlowCoordinateBernoulli.crossSectionPoint z (r, 0)) 2 =
      2 * U * (1 - r ^ 2 / R ^ 2) := by
  have hUm : G * R ^ 2 / (8 * μ) = U := by
    rw [← FlowCoordinateBernoulli.pipeMeanVelocity_eq hμ hR G z, hU]
  simp only [FlowCoordinateBernoulli.pipePoiseuilleVelocity,
    FlowCoordinateBernoulli.crossSectionPoint]
  change G * (R ^ 2 - r ^ 2 - 0 ^ 2) / (4 * μ) = 2 * U * (1 - r ^ 2 / R ^ 2)
  rw [← hUm]
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hR0 : R ≠ 0 := hR.ne'
  field_simp
  ring

private lemma integral_pow_zero_right (R : ℝ) (n : ℕ) :
    ∫ r in (0 : ℝ)..R, r ^ n = R ^ (n + 1) / ((n : ℝ) + 1) := by
  rw [integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]

private lemma weighted_mean_profile_sq {R : ℝ} (hR : 0 < R) :
    (2 / R ^ 2) * ∫ r in (0 : ℝ)..R, r * (r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2) = R ^ 2 / 12 := by
  have hR0 : R ≠ 0 := hR.ne'
  have hexp : ∀ r : ℝ, r * (r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2) =
      r ^ 3 + (-(2 / R ^ 2)) * r ^ 5 + (1 / R ^ 4) * r ^ 7 := by
    intro r
    field_simp
    ring
  simp_rw [hexp]
  have hi3 : IntervalIntegrable (fun r : ℝ => r ^ 3) volume 0 R :=
    (continuous_pow 3).intervalIntegrable 0 R
  have hi5 : IntervalIntegrable (fun r : ℝ => (-(2 / R ^ 2)) * r ^ 5) volume 0 R :=
    (continuous_const.mul (continuous_pow 5)).intervalIntegrable 0 R
  have hi7 : IntervalIntegrable (fun r : ℝ => (1 / R ^ 4) * r ^ 7) volume 0 R :=
    (continuous_const.mul (continuous_pow 7)).intervalIntegrable 0 R
  rw [intervalIntegral.integral_add (hi3.add hi5) hi7,
    intervalIntegral.integral_add hi3 hi5,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_pow_zero_right R 3,
    integral_pow_zero_right R 5,
    integral_pow_zero_right R 7]
  norm_num
  field_simp
  ring

/-! ## B. Explicit quartic radial corrector -/

private lemma hasDerivAt_polyCorrector (U D R r : ℝ) :
    HasDerivAt (fun s : ℝ => -(U / (4 * D)) * (s ^ 2 - s ^ 4 / (2 * R ^ 2) - R ^ 2 / 3))
      (-(U * r) / (2 * D) * (1 - r ^ 2 / R ^ 2)) r := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
  have h2 : HasDerivAt (fun s : ℝ => s ^ 4 / (2 * R ^ 2)) ((4 * r ^ (4 - 1)) / (2 * R ^ 2)) r :=
    (hasDerivAt_pow 4 r).div_const (2 * R ^ 2)
  have h3 := ((h1.sub h2).sub_const (R ^ 2 / 3)).const_mul (-(U / (4 * D)))
  convert h3 using 1
  by_cases hD0 : D = 0
  · simp [hD0]
  · by_cases hR0 : R = 0
    · simp [hR0]; ring
    · field_simp; ring

private lemma hasDerivAt_fluxAntideriv (U D R r : ℝ) :
    HasDerivAt (fun s : ℝ => s * (-(U * s) / (2 * D) * (1 - s ^ 2 / R ^ 2)))
      (-(U / D) * (r - 2 * r ^ 3 / R ^ 2)) r := by
  have heq : (fun s : ℝ => s * (-(U * s) / (2 * D) * (1 - s ^ 2 / R ^ 2))) =
      fun s : ℝ => -(U / (2 * D)) * (s ^ 2 - s ^ 4 / R ^ 2) := by
    funext s
    by_cases hD0 : D = 0
    · simp [hD0]
    · by_cases hR0 : R = 0
      · simp [hR0]; ring
      · field_simp
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
  have h2 : HasDerivAt (fun s : ℝ => s ^ 4 / R ^ 2) ((4 * r ^ (4 - 1)) / R ^ 2) r :=
    (hasDerivAt_pow 4 r).div_const (R ^ 2)
  have h3 := (h1.sub h2).const_mul (-(U / (2 * D)))
  convert h3 using 1
  by_cases hD0 : D = 0
  · simp [hD0]
  · by_cases hR0 : R = 0
    · simp [hR0]; ring
    · field_simp; ring

private lemma mean_polyCorrector_eq_zero {R : ℝ} (hR : 0 < R) (U D : ℝ) :
    (2 / R ^ 2) * ∫ r in (0 : ℝ)..R,
      r * (-(U / (4 * D)) * (r ^ 2 - r ^ 4 / (2 * R ^ 2) - R ^ 2 / 3)) = 0 := by
  have hR0 : R ≠ 0 := hR.ne'
  have hexp : ∀ r : ℝ,
      r * (-(U / (4 * D)) * (r ^ 2 - r ^ 4 / (2 * R ^ 2) - R ^ 2 / 3)) =
      -(U / (4 * D)) * (r ^ 3 + (-(1 / (2 * R ^ 2))) * r ^ 5 + (-(R ^ 2 / 3)) * r ^ 1) := by
    intro r
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_const_mul]
  have hi3 : IntervalIntegrable (fun r : ℝ => r ^ 3) volume 0 R :=
    (continuous_pow 3).intervalIntegrable 0 R
  have hi5 : IntervalIntegrable (fun r : ℝ => (-(1 / (2 * R ^ 2))) * r ^ 5) volume 0 R :=
    (continuous_const.mul (continuous_pow 5)).intervalIntegrable 0 R
  have hi1 : IntervalIntegrable (fun r : ℝ => (-(R ^ 2 / 3)) * r ^ 1) volume 0 R :=
    (continuous_const.mul (continuous_pow 1)).intervalIntegrable 0 R
  rw [intervalIntegral.integral_add (hi3.add hi5) hi1,
    intervalIntegral.integral_add hi3 hi5,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_pow_zero_right R 3,
    integral_pow_zero_right R 5,
    integral_pow_zero_right R 1]
  norm_num
  right; right
  field_simp
  ring

/-! ## C. Uniqueness of the radial derivative and flux–energy identity -/

private lemma radialDeriv_eq_of_isCorrector {R D : ℝ} (U : ℝ) (u χ : ℝ → ℝ)
    (hR : 0 < R) (hD : 0 < D)
    (hu : ∀ r ∈ Icc 0 R, u r = 2 * U * (1 - r ^ 2 / R ^ 2))
    (hC2 : ContDiffOn ℝ 2 χ (Icc 0 R))
    (hode : ∀ r ∈ Ioo 0 R, -D * deriv (fun s => s * derivWithin χ (Icc 0 R) s) r = r * (u r - U))
    (h0 : derivWithin χ (Icc 0 R) 0 = 0) :
    ∀ r ∈ Icc 0 R, derivWithin χ (Icc 0 R) r = -(U * r) / (2 * D) * (1 - r ^ 2 / R ^ 2) := by
  have hD0 : D ≠ 0 := hD.ne'
  have hR0 : R ≠ 0 := hR.ne'
  have huniq : UniqueDiffOn ℝ (Icc 0 R) := uniqueDiffOn_Icc hR
  have hd1 : ContDiffOn ℝ 1 (derivWithin χ (Icc 0 R)) (Icc 0 R) :=
    hC2.derivWithin huniq (by norm_num)
  have hcont_dχ : ContinuousOn (derivWithin χ (Icc 0 R)) (Icc 0 R) := hd1.continuousOn
  have hdiff_dχ : DifferentiableOn ℝ (derivWithin χ (Icc 0 R)) (Icc 0 R) :=
    hd1.differentiableOn (by norm_num)
  let g : ℝ → ℝ := fun s => s * derivWithin χ (Icc 0 R) s
  let g₀ : ℝ → ℝ := fun s => s * (-(U * s) / (2 * D) * (1 - s ^ 2 / R ^ 2))
  have hcont_sub : ContinuousOn (fun s => g s - g₀ s) (Icc 0 R) := by
    refine (continuousOn_id.mul hcont_dχ).sub ?_
    fun_prop
  have hderiv_sub : ∀ s ∈ Ioo 0 R, HasDerivAt (fun t => g t - g₀ t) 0 s := by
    intro s hs
    have hmem : Icc 0 R ∈ nhds s := Icc_mem_nhds hs.1 hs.2
    have hdiff_s : DifferentiableAt ℝ (derivWithin χ (Icc 0 R)) s :=
      hdiff_dχ.differentiableAt hmem
    have hg_diff : DifferentiableAt ℝ g s := differentiableAt_id.mul hdiff_s
    have hg_deriv : deriv g s = -(U / D) * (s - 2 * s ^ 3 / R ^ 2) := by
      have ho := hode s hs
      rw [hu s (Ioo_subset_Icc_self hs)] at ho
      have hmul : -D * deriv g s = -D * (-(U / D) * (s - 2 * s ^ 3 / R ^ 2)) := by
        rw [ho]
        field_simp
        ring
      exact mul_left_cancel₀ (neg_ne_zero.mpr hD0) hmul
    have hsub := hg_diff.hasDerivAt.sub (hasDerivAt_fluxAntideriv U D R s)
    rw [hg_deriv, sub_self] at hsub
    exact hsub
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hrpos
  · simp [h0]
  · have hsub_eq : g r - g₀ r = g 0 - g₀ 0 := by
      have hcont_r : ContinuousOn (fun s => g s - g₀ s) (Icc 0 r) :=
        hcont_sub.mono (Icc_subset_Icc_right hr.2)
      have hdiff_r : DifferentiableOn ℝ (fun s => g s - g₀ s) (Ioo 0 r) := fun s hs =>
        (hderiv_sub s ⟨hs.1, hs.2.trans_le hr.2⟩).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun s => g s - g₀ s) hrpos hcont_r hdiff_r
      have hczero : deriv (fun s => g s - g₀ s) c = 0 :=
        (hderiv_sub c ⟨hc.1, hc.2.trans_le hr.2⟩).deriv
      rw [hczero] at hslope
      have hnum : (g r - g₀ r) - (g 0 - g₀ 0) = 0 := by
        have := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hrpos.ne')
        exact this
      linarith
    have hg00 : g 0 = 0 := by simp [g]
    have hg₀0 : g₀ 0 = 0 := by simp [g₀]
    have hgr : g r = g₀ r := by linarith
    exact mul_left_cancel₀ hrpos.ne' hgr

private lemma flux_energy_eq {R D : ℝ} (U : ℝ) (u χ : ℝ → ℝ)
    (hR : 0 < R)
    (hu_cont : ContinuousOn u (Icc 0 R))
    (hC2 : ContDiffOn ℝ 2 χ (Icc 0 R))
    (hode : ∀ r ∈ Ioo 0 R, -D * deriv (fun s => s * derivWithin χ (Icc 0 R) s) r = r * (u r - U))
    (hR_bc : derivWithin χ (Icc 0 R) R = 0) :
    (2 / R ^ 2) * ∫ r in (0 : ℝ)..R, r * ((u r - U) * χ r) =
      D * ((2 / R ^ 2) * ∫ r in (0 : ℝ)..R, r * derivWithin χ (Icc 0 R) r ^ 2) := by
  have huniq : UniqueDiffOn ℝ (Icc 0 R) := uniqueDiffOn_Icc hR
  have hcont_χ : ContinuousOn χ (Icc 0 R) := hC2.continuousOn
  have hd1 : ContDiffOn ℝ 1 (derivWithin χ (Icc 0 R)) (Icc 0 R) :=
    hC2.derivWithin huniq (by norm_num)
  have hcont_dχ : ContinuousOn (derivWithin χ (Icc 0 R)) (Icc 0 R) := hd1.continuousOn
  have hdiff_χ : DifferentiableOn ℝ χ (Icc 0 R) := hC2.differentiableOn (by norm_num)
  have hdiff_dχ : DifferentiableOn ℝ (derivWithin χ (Icc 0 R)) (Icc 0 R) :=
    hd1.differentiableOn (by norm_num)
  let g : ℝ → ℝ := fun s => s * derivWithin χ (Icc 0 R) s
  let F : ℝ → ℝ := fun s => (-D * g s) * χ s
  let H₁ : ℝ → ℝ := fun r => r * ((u r - U) * χ r)
  let H₂ : ℝ → ℝ := fun r => r * derivWithin χ (Icc 0 R) r ^ 2
  have hcont_F : ContinuousOn F (Icc 0 R) :=
    (continuousOn_const.mul (continuousOn_id.mul hcont_dχ)).mul hcont_χ
  have hcont_H₁ : ContinuousOn H₁ (Icc 0 R) :=
    continuousOn_id.mul ((hu_cont.sub continuousOn_const).mul hcont_χ)
  have hcont_H₂ : ContinuousOn H₂ (Icc 0 R) :=
    continuousOn_id.mul (hcont_dχ.pow 2)
  have hderiv_F : ∀ r ∈ Ioo 0 R, HasDerivAt F (H₁ r - D * H₂ r) r := by
    intro r hr
    have hmem : Icc 0 R ∈ nhds r := Icc_mem_nhds hr.1 hr.2
    have hχ_at : DifferentiableAt ℝ χ r := hdiff_χ.differentiableAt hmem
    have hdχ_at : DifferentiableAt ℝ (derivWithin χ (Icc 0 R)) r := hdiff_dχ.differentiableAt hmem
    have hg_at : DifferentiableAt ℝ g r := differentiableAt_id.mul hdχ_at
    have hχ_deriv : derivWithin χ (Icc 0 R) r = deriv χ r := derivWithin_of_mem_nhds hmem
    have hprod := (hg_at.hasDerivAt.const_mul (-D)).mul hχ_at.hasDerivAt
    convert hprod using 1
    rw [← hχ_deriv, hode r hr]
    simp only [H₁, H₂, g]
    ring
  have hI₁ : IntervalIntegrable H₁ volume 0 R :=
    hcont_H₁.intervalIntegrable_of_Icc hR.le
  have hI₂ : IntervalIntegrable H₂ volume 0 R :=
    hcont_H₂.intervalIntegrable_of_Icc hR.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hcont_F hderiv_F
    (hI₁.sub (hI₂.const_mul D))
  have hF0 : F 0 = 0 := by simp [F, g]
  have hFR : F R = 0 := by simp [F, g, hR_bc]
  rw [hF0, hFR, sub_zero, intervalIntegral.integral_sub hI₁ (hI₂.const_mul D),
    intervalIntegral.integral_const_mul] at hftc
  have hint_eq : ∫ r in (0 : ℝ)..R, H₁ r = D * ∫ r in (0 : ℝ)..R, H₂ r := sub_eq_zero.mp hftc
  calc
    (2 / R ^ 2) * ∫ r in (0 : ℝ)..R, H₁ r
        = (2 / R ^ 2) * (D * ∫ r in (0 : ℝ)..R, H₂ r) := by rw [hint_eq]
    _ = D * ((2 / R ^ 2) * ∫ r in (0 : ℝ)..R, H₂ r) := by ring

/-! ## D. Taylor–Aris dispersion theorem -/

/-- In steady, fully developed Poiseuille flow through a straight circular tube of radius
`R > 0`, a passive, nonreacting solute with constant isotropic molecular diffusivity `D > 0`
and an impermeable wall has long-time effective axial diffusivity
`D + U ^ 2 * R ^ 2 / (48 * D)`, where `U` is the signed cross-sectional mean velocity.
The hypothesis `hU` identifies this mean with the existing pipe flow; it can be instantiated
using `FlowCoordinateBernoulli.pipeMeanVelocity_eq` with `U = G * R ^ 2 / (8 * μ)`.

The radial correction is twice continuously differentiable on `[0, R]`, regular at the axis,
with zero normal derivative at the wall and zero weighted mean. Derivatives at the endpoints
are taken within `[0, R]`. Its averaged flux defines the effective coefficient independently
of the claimed formula. The statement includes existence of a correction, its gradient, the
flux/energy identity and polynomial mean giving the factor `1/48`. The enhancement is
nonnegative, positive for nonzero `U`, zero at `U = 0`, and invariant under flow reversal.

This coefficient belongs to the long-time, cross-sectionally averaged Taylor–Aris model,
after transverse diffusion has sampled the section, at times long compared with `R ^ 2 / D`
and away from tube-end effects. It does not assert an exact one-dimensional concentration
profile at every time.

Sources: R. Aris, *On the dispersion of a solute in a fluid flowing through a tube*,
Proceedings of the Royal Society A 235 (1956), 67–77,
https://doi.org/10.1098/rspa.1956.0065; H. S. Fogler, *Elements of Chemical Reaction
Engineering*, 5th ed., §18.4.4, Eq. (18-33). -/
public theorem taylorAris_dispersion {μ R D : ℝ} (G U z : ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hD : 0 < D)
    (hU : FlowCoordinateBernoulli.pipeMeanVelocity G μ R z = U) :
    let mean : (ℝ → ℝ) → ℝ := fun f => (2 / R ^ 2) * ∫ r in (0 : ℝ)..R, r * f r
    let u : ℝ → ℝ := fun r => FlowCoordinateBernoulli.pipePoiseuilleVelocity G μ R
      (FlowCoordinateBernoulli.crossSectionPoint z (r, 0)) 2
    let radialDeriv : (ℝ → ℝ) → ℝ → ℝ := fun χ => derivWithin χ (Icc 0 R)
    let IsCorrector : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun V v χ =>
      ContDiffOn ℝ 2 χ (Icc 0 R) ∧
        (∀ r ∈ Ioo 0 R,
          -D * deriv (fun s => s * radialDeriv χ s) r = r * (v r - V)) ∧
        radialDeriv χ 0 = 0 ∧ radialDeriv χ R = 0 ∧ mean χ = 0
    let effective : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun V v χ =>
      D + mean (fun r => (v r - V) * χ r)
    (∀ r ∈ Icc 0 R, u r = 2 * U * (1 - r ^ 2 / R ^ 2)) ∧
      (∃ χ, IsCorrector U u χ) ∧
      mean (fun r => r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2) = R ^ 2 / 12 ∧
      ∀ χ, IsCorrector U u χ →
        (∀ r ∈ Icc 0 R,
          radialDeriv χ r = -(U * r) / (2 * D) * (1 - r ^ 2 / R ^ 2)) ∧
        effective U u χ - D = D * mean (fun r => radialDeriv χ r ^ 2) ∧
        effective U u χ = D + U ^ 2 * R ^ 2 / (48 * D) ∧
        D ≤ effective U u χ ∧
        (U ≠ 0 → D < effective U u χ) ∧
        (U = 0 → effective U u χ = D) ∧
        IsCorrector (-U) (fun r => -u r) (fun r => -χ r) ∧
        effective (-U) (fun r => -u r) (fun r => -χ r) = effective U u χ := by
  intro mean u radialDeriv IsCorrector effective
  have hR0 : R ≠ 0 := hR.ne'
  have hD0 : D ≠ 0 := hD.ne'
  have hu_all : ∀ r, u r = 2 * U * (1 - r ^ 2 / R ^ 2) := pipeProfile_eq G U z hμ hR hU
  have hu : ∀ r ∈ Icc 0 R, u r = 2 * U * (1 - r ^ 2 / R ^ 2) := fun r _ => hu_all r
  have hu_cont : ContinuousOn u (Icc 0 R) := by
    have : u = fun r => 2 * U * (1 - r ^ 2 / R ^ 2) := funext hu_all
    rw [this]
    fun_prop
  have hmean_sq : mean (fun r => r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2) = R ^ 2 / 12 :=
    weighted_mean_profile_sq hR
  have hexists : ∃ χ, IsCorrector U u χ := by
    let χ₀ : ℝ → ℝ := fun r => -(U / (4 * D)) * (r ^ 2 - r ^ 4 / (2 * R ^ 2) - R ^ 2 / 3)
    have huniq : UniqueDiffOn ℝ (Icc 0 R) := uniqueDiffOn_Icc hR
    have hrad₀ : ∀ r ∈ Icc 0 R, radialDeriv χ₀ r = -(U * r) / (2 * D) * (1 - r ^ 2 / R ^ 2) :=
      fun r hr => (hasDerivAt_polyCorrector U D R r).hasDerivWithinAt.derivWithin (huniq r hr)
    refine ⟨χ₀, ?_, ?_, ?_, ?_, mean_polyCorrector_eq_zero hR U D⟩
    · exact (by fun_prop : ContDiff ℝ 2 χ₀).contDiffOn
    · intro r hr
      have hev : (fun s => s * radialDeriv χ₀ s) =ᶠ[nhds r]
          fun s => s * (-(U * s) / (2 * D) * (1 - s ^ 2 / R ^ 2)) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Icc 0 R, Icc_mem_nhds hr.1 hr.2, fun s hs => by dsimp only; rw [hrad₀ s hs]⟩
      rw [hev.deriv_eq, (hasDerivAt_fluxAntideriv U D R r).deriv, hu_all r]
      field_simp
      ring
    · rw [hrad₀ 0 (left_mem_Icc.mpr hR.le)]
      simp
    · rw [hrad₀ R (right_mem_Icc.mpr hR.le)]
      simp [div_self (pow_ne_zero 2 hR0)]
  refine ⟨hu, hexists, hmean_sq, ?_⟩
  intro χ ⟨hC2, hode, h0, hR_bc, hmeanχ⟩
  have hrad : ∀ r ∈ Icc 0 R, radialDeriv χ r = -(U * r) / (2 * D) * (1 - r ^ 2 / R ^ 2) :=
    radialDeriv_eq_of_isCorrector U u χ hR hD hu hC2 hode h0
  have hflux : effective U u χ - D = D * mean (fun r => radialDeriv χ r ^ 2) := by
    simp only [effective, add_sub_cancel_left]
    exact flux_energy_eq U u χ hR hu_cont hC2 hode hR_bc
  have heff : effective U u χ = D + U ^ 2 * R ^ 2 / (48 * D) := by
    have hint_eq : ∫ r in (0 : ℝ)..R, r * radialDeriv χ r ^ 2 =
        (U ^ 2 / (4 * D ^ 2)) * ∫ r in (0 : ℝ)..R, r * (r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hR.le] at hr
      rw [hrad r hr]
      field_simp
      ring
    have hmean_rad : mean (fun r => radialDeriv χ r ^ 2) = U ^ 2 * R ^ 2 / (48 * D ^ 2) := by
      have h1 : mean (fun r => radialDeriv χ r ^ 2) =
          (U ^ 2 / (4 * D ^ 2)) * mean (fun r => r ^ 2 * (1 - r ^ 2 / R ^ 2) ^ 2) := by
        simp only [mean, hint_eq]
        ring
      rw [h1, hmean_sq]
      field_simp
      ring
    have hsub : effective U u χ - D = U ^ 2 * R ^ 2 / (48 * D) := by
      rw [hflux, hmean_rad]
      field_simp
    linarith
  have hle : D ≤ effective U u χ := by
    rw [heff]
    have hnn : 0 ≤ U ^ 2 * R ^ 2 / (48 * D) := by positivity
    linarith
  have hlt : U ≠ 0 → D < effective U u χ := by
    intro hUne
    rw [heff]
    have hpos : 0 < U ^ 2 * R ^ 2 / (48 * D) := by positivity
    linarith
  have hzero : U = 0 → effective U u χ = D := by
    intro hU0
    rw [heff, hU0]
    simp
  have hrev_corr : IsCorrector (-U) (fun r => -u r) (fun r => -χ r) := by
    have huniq : UniqueDiffOn ℝ (Icc 0 R) := uniqueDiffOn_Icc hR
    have hdiff_χ : DifferentiableOn ℝ χ (Icc 0 R) := hC2.differentiableOn (by norm_num)
    have hrad_neg : ∀ r ∈ Icc 0 R, radialDeriv (fun s => -χ s) r = -radialDeriv χ r := by
      intro r hr
      exact ((hdiff_χ r hr).hasDerivWithinAt.neg).derivWithin (huniq r hr)
    refine ⟨hC2.neg, ?_, ?_, ?_, ?_⟩
    · intro r hr
      have hev : (fun s => s * radialDeriv (fun t => -χ t) s) =ᶠ[nhds r]
          -(fun s => s * radialDeriv χ s) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Icc 0 R, Icc_mem_nhds hr.1 hr.2, fun s hs => by
            dsimp only [Pi.neg_apply]; rw [hrad_neg s hs, mul_neg]⟩
      rw [hev.deriv_eq, deriv.neg]
      have ho := hode r hr
      linarith
    · rw [hrad_neg 0 (left_mem_Icc.mpr hR.le), h0, neg_zero]
    · rw [hrad_neg R (right_mem_Icc.mpr hR.le), hR_bc, neg_zero]
    · have hmean_neg : mean (fun r => -χ r) = -mean χ := by
        simp only [mean, mul_neg, intervalIntegral.integral_neg, mul_neg]
      rw [hmean_neg, hmeanχ, neg_zero]
  have hrev_eff : effective (-U) (fun r => -u r) (fun r => -χ r) = effective U u χ := by
    simp only [effective, mean]
    congr 2
    refine intervalIntegral.integral_congr fun r _ => ?_
    ring
  exact ⟨hrad, hflux, heff, hle, hlt, hzero, hrev_corr, hrev_eff⟩

end WantedExt.Chemistry
