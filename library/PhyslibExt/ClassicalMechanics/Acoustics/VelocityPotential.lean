/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Physlib.Mathematics.Calculus.Divergence
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Velocity potentials in linear acoustics

Pressure determines the evolution of a potential; volume flux fixes an outgoing spherical wave.

## i. Overview

We take velocity to be the positive spatial gradient. Integrating pressure from time zero
preserves this relation by the momentum equation. In the point model the prescribed flux is
a limit through positive radii, not a value of the potential at the centre.

## ii. Key results

- `Acoustics.velocity_potential`: reconstruction and the scalar wave equation.
- `Acoustics.point_volume_source`: potential, pressure and radial velocity at retarded time.

## iii. Table of contents

- A. Reconstruction from pressure
- B. Outgoing sound from a point

## iv. References

The two articles credit the following works; the derivations below are proved here.

- [H. Lamb, *Hydrodynamics*][lamb1932hydrodynamics] (not read; unverified).
- D. Tong, Fluid Mechanics, Cambridge lecture notes, PDF dated 10 June 2026, §4.4.4,
  (4.67)–(4.71), pp. 150–151 (not read; unverified); (4.76), p. 154 (not read; unverified).
- [S. W. Rienstra and A. Hirschberg,
  *An Introduction to Acoustics*][rienstra2026acoustics] (not read; unverified).
-/

namespace Acoustics

open Filter InnerProductSpace MeasureTheory Set
open scoped Topology

/-! ## A. Reconstruction from pressure -/

local notation "E" => EuclideanSpace ℝ (Fin 3)

-- Differentiate the Riesz representative supplied by velocity, not pressure twice in space.
private lemma laplacian_of_velocity {f : E → ℝ} {v : E → E} {x : E}
    (hv : DifferentiableAt ℝ v x) (hg : ∀ᶠ y in 𝓝 x, HasGradientAt f (v y) y) :
    Laplacian.laplacian f x = divergence ℝ v x := by
  let L : E →L[ℝ] (E →L[ℝ] ℝ) := innerSL ℝ
  have hd : HasFDerivAt (fderiv ℝ f) (L.comp (fderiv ℝ v x)) x := by
    apply (L.hasFDerivAt.comp x hv.hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [hg] with y hy using hy.hasFDerivAt.fderiv
  let b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b, divergence_eq_sum_fderiv' b.toBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, hd.fderiv, b.coe_toBasis_repr_apply, b.repr_apply_apply,
    real_inner_comm]
  rfl

-- Integrate momentum as a vector identity. The oriented integral also covers t < 0.
private lemma potential_hasGradientAt {Ω : Set E} {I : Set ℝ} {x : E} {t ρ₀ : ℝ}
    {p : E → ℝ → ℝ} {v : ℝ → E} {φ₀ : E → ℝ}
    (hx : Ω ∈ 𝓝 x) (hI : IsOpen I) (hseg : uIcc 0 t ⊆ I) (hρ₀ : ρ₀ ≠ 0)
    (hp : ContDiffOn ℝ 1 p.uncurry (Ω ×ˢ I)) (hv : ContDiffOn ℝ 1 v I)
    (hφ₀ : DifferentiableAt ℝ φ₀ x) (hinit : v 0 = gradient φ₀ x)
    (hmom : ∀ s ∈ I, ρ₀ • deriv v s = -gradient (fun y => p y s) x) :
    HasGradientAt (fun y => φ₀ y - 1 / ρ₀ * ∫ s in (0 : ℝ)..t, p y s) (v t) x := by
  have hint := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := p)
    hx (hp.mono (prod_mono Subset.rfl hseg))
  have hftc : (∫ s in (0 : ℝ)..t, deriv v s) = v t - v 0 :=
    intervalIntegral.integral_deriv_eq_sub
      (fun s hs => (hv.differentiableOn one_ne_zero s (hseg hs)).differentiableAt
        (hI.mem_nhds (hseg hs)))
      (((hv.continuousOn_deriv_of_isOpen hI le_rfl).mono hseg).intervalIntegrable)
  let L : E →ₗᵢ[ℝ] (E →L[ℝ] ℝ) := (toDual ℝ E).toLinearIsometry
  have hspace : (∫ s in (0 : ℝ)..t, fderiv ℝ (fun y => p y s) x) =
      -ρ₀ • L (v t - v 0) := by
    rw [← hftc, ← L.intervalIntegral_comp_comm, ← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [← map_smul, neg_smul, hmom s (hseg hs), neg_neg]
    exact toDual_gradient.symm
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd := hφ₀.hasFDerivAt.sub (hint.const_mul (1 / ρ₀))
  have hscale : 1 / ρ₀ * -ρ₀ = -1 := by field_simp
  rw [hspace, smul_smul, hscale, neg_one_smul, map_sub, hinit,
    show L (gradient φ₀ x) = _ from toDual_gradient] at hd
  convert hd using 1
  change L (v t) = _
  abel

/-- **Velocity potential for linear sound in three dimensions.** In a uniform ideal gas at rest
with positive density `ρ₀`, pressure `p₀` and adiabatic speed `c`, neglect viscosity, heat transfer
and imposed forces. The perturbations `ρ`, `p` and velocity `u` are jointly `C¹` on an open
spatial region times an open interval containing zero. Assume `∂ₜρ + ρ₀ div u = 0`,
`ρ₀ ∂ₜu = -∇p` and `p = c²ρ`. If `u(·,0) = ∇φ₀` for a single-valued `C²` function `φ₀`,
subtract the oriented pressure integral from zero to `t` divided by `ρ₀` from `φ₀`. The spatial
gradient of the result is `u`, its time derivative times `-ρ₀` is `p`, and its second time
derivative is `c²` times its spatial Laplacian. Positivity of `p₀` and `c` specifies the model;
the proof only divides by `ρ₀`. Derived here.

Source: [H. Lamb, *Hydrodynamics* (Art. 285 (1)–(6), p. 489;
Art. 287 (1)–(4), pp. 492–493)][lamb1932hydrodynamics] (not read; unverified).
The article reverses the potential sign and uses `p` for `κs`.

Source: D. Tong, Fluid Mechanics, Cambridge lecture notes, PDF dated 10 June 2026, §4.4.4,
(4.67)–(4.71), pp. 150–151 (not read; unverified).

Source: [S. W. Rienstra and A. Hirschberg, *An Introduction to Acoustics*
(§2.2.1, (2.14)–(2.19), pp. 13–14)][rienstra2026acoustics] (not read; unverified). -/
public theorem velocity_potential {Ω : Set E} {I : Set ℝ} (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hint : OrdConnected I) (hzero : 0 ∈ I) {ρ₀ p₀ c : ℝ}
    (hρ₀ : 0 < ρ₀) (_hp₀ : 0 < p₀) (_hc : 0 < c)
    (ρ p : E → ℝ → ℝ) (u : E → ℝ → E) (φ₀ : E → ℝ)
    (hρ : ContDiffOn ℝ 1 ρ.uncurry (Ω ×ˢ I)) (hp : ContDiffOn ℝ 1 p.uncurry (Ω ×ˢ I))
    (hu : ContDiffOn ℝ 1 u.uncurry (Ω ×ˢ I)) (hφ₀ : ContDiffOn ℝ 2 φ₀ Ω)
    (hmass : ∀ x ∈ Ω, ∀ t ∈ I, deriv (ρ x) t + ρ₀ * divergence ℝ (fun y => u y t) x = 0)
    (hmom : ∀ x ∈ Ω, ∀ t ∈ I, ρ₀ • deriv (u x) t = -gradient (fun y => p y t) x)
    (hstate : ∀ x ∈ Ω, ∀ t ∈ I, p x t = c ^ 2 * ρ x t)
    (hinit : ∀ x ∈ Ω, u x 0 = gradient φ₀ x) :
    let φ := fun x t => φ₀ x - 1 / ρ₀ * ∫ s in (0 : ℝ)..t, p x s
    ∀ x ∈ Ω, ∀ t ∈ I, u x t = gradient (fun y => φ y t) x ∧
      p x t = -ρ₀ * deriv (φ x) t ∧
      deriv (deriv (φ x)) t = c ^ 2 * Laplacian.laplacian (fun y => φ y t) x := by
  intro φ x hx t ht
  have hg (y) (hy : y ∈ Ω) : HasGradientAt (fun z => φ z t) (u y t) y := by
    apply potential_hasGradientAt (hΩ.mem_nhds hy) hI (hint.uIcc_subset hzero ht)
      hρ₀.ne' hp _ ((hφ₀.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num))
      (hinit y hy) (hmom y hy)
    exact hu.comp (contDiffOn_const.prodMk contDiffOn_id) (fun s hs => ⟨hy, hs⟩)
  have hv : ContDiffOn ℝ 1 (fun y => u y t) Ω :=
    hu.comp (contDiffOn_id.prodMk contDiffOn_const) (fun y hy => ⟨hy, ht⟩)
  have hΔ := laplacian_of_velocity ((hv.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero)
    (eventually_of_mem (hΩ.mem_nhds hx) hg)
  have hp' : ContinuousOn (p x) I :=
    hp.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hx, hs⟩)
  have htime (s) (hs : s ∈ I) : HasDerivAt (φ x) (-(1 / ρ₀ * p x s)) s := by
    have hd := intervalIntegral.integral_hasDerivAt_right
      ((hp'.mono (hint.uIcc_subset hzero hs)).intervalIntegrable (μ := volume))
      (hp'.stronglyMeasurableAtFilter hI s hs) (hp'.continuousAt (hI.mem_nhds hs))
    exact (hd.const_mul (1 / ρ₀)).const_sub (φ₀ x)
  refine ⟨(hg x hx).gradient.symm, ?_, ?_⟩
  · rw [(htime t ht).deriv]
    field_simp
  · have hρ' : ContDiffOn ℝ 1 (ρ x) I :=
      hρ.comp (contDiffOn_const.prodMk contDiffOn_id) (fun s hs => ⟨hx, hs⟩)
    have hd := ((hρ'.contDiffAt (hI.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
    have he : deriv (φ x) =ᶠ[𝓝 t] fun s => -(1 / ρ₀ * (c ^ 2 * ρ x s)) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      rw [(htime s hs).deriv, hstate x hx s hs]
    have hsecond := ((hd.const_mul (c ^ 2)).const_mul (1 / ρ₀)).neg.congr_of_eventuallyEq he
    rw [hsecond.deriv, eq_neg_of_add_eq_zero_left (hmass x hx t ht), hΔ]
    field_simp

/-! ## B. Outgoing sound from a point -/

private lemma outgoing_radial_derivative {φ : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {c : ℝ}
    (hF : Differentiable ℝ F) (hout : ∀ r > 0, ∀ t, r * φ r t = F (t - r / c))
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (fun s => φ s t)
      ((deriv F (t - r / c) * -(1 / c) * r - F (t - r / c)) / r ^ 2) r := by
  have hτ := ((hasDerivAt_id' r).div_const c).const_sub t
  have hd := ((hF _).hasDerivAt.comp r hτ).fun_div (hasDerivAt_id' r) hr.ne'
  rw [mul_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact (eq_div_iff (ne_of_gt hs)).2 ((mul_comm _ _).trans (hout s hs t))

-- Multiplying the radial derivative by the area removes the singularity before taking the limit.
private lemma outgoing_flux {φ : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {c : ℝ}
    (hF : ContDiff ℝ 2 F) (hout : ∀ r > 0, ∀ t, r * φ r t = F (t - r / c)) (t : ℝ) :
    Tendsto (fun r => 4 * Real.pi * r ^ 2 * deriv (fun s => φ s t) r) (𝓝[>] 0)
      (𝓝 (-(4 * Real.pi) * F t)) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hτ : Tendsto (fun r : ℝ => t - r / c) (𝓝[>] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub (hr.div_const c)
  have h₁ := (hF.continuous.tendsto t).comp hτ
  have h₂ := ((hF.continuous_deriv (by norm_num)).tendsto t).comp hτ
  have hl := (((h₂.mul_const (-(1 / c))).mul hr).sub h₁).const_mul (4 * Real.pi)
  simp only [mul_zero, zero_sub] at hl
  rw [neg_mul, ← mul_neg]
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [(outgoing_radial_derivative (hF.differentiable (by norm_num)) hout hr t).deriv]
  simp only [Function.comp_apply]
  field_simp

/-- **Retarded sound from prescribed volume flow at a point.** Model a fixed spherical emitter
as a point when its diameter is small compared with the wavelengths. The unbounded uniform gas
is at rest, with positive density `ρ₀` and speed `c`; use linear adiabatic acoustics without
viscosity or heat transfer. For an outgoing potential `r φ = F(t - r/c)` with `F` of class `C²`,
assume the outward volume flux tends to the `C²` rate `Q` at each time as `r` decreases to zero.
At any radius `r = |x| > 0`, the potential is `-Q(τ)/(4πr)`, the pressure `-ρ₀ ∂ₜφ` is
`ρ₀ Q'(τ)/(4πr)` and the radial velocity `∂ᵣφ` is `(Q(τ)/r² + Q'(τ)/(cr))/(4π)`, where
`τ = t - r/c`. The density sign is physical, not needed for the algebra. No value at the
origin is prescribed. Derived here.

Source: [H. Lamb, *Hydrodynamics* (Art. 285 (4)–(6), p. 489; velocity after (11) and
(13)–(14), pp. 490–491)][lamb1932hydrodynamics] (not read; unverified).
The article negates the potential and uses `Q` for the strength in (14).

Source: [S. W. Rienstra and A. Hirschberg, *An Introduction to Acoustics*
(§§2.2.2–2.2.3, (2.23)–(2.26) and discussion, pp. 15–16; §9.2, (9.16)–(9.20),
pp. 264–265)][rienstra2026acoustics] (not read; unverified). The source path is zero.

Source: D. Tong, Fluid Mechanics, Cambridge lecture notes, PDF dated 10 June 2026, §4.4.4,
(4.76), p. 154 (not read; unverified). -/
public theorem point_volume_source {ρ₀ c : ℝ} (_hρ₀ : 0 < ρ₀) (hc : 0 < c)
    (φ : ℝ → ℝ → ℝ) (F Q : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (hQ : ContDiff ℝ 2 Q)
    (hout : ∀ r > 0, ∀ t, r * φ r t = F (t - r / c))
    (hflux : ∀ t, Tendsto (fun r => 4 * Real.pi * r ^ 2 * deriv (fun s => φ s t) r)
      (𝓝[>] 0) (𝓝 (Q t))) (r : ℝ) (hr : 0 < r) (t : ℝ) :
    let τ := t - r / c
    φ r t = -Q τ / (4 * Real.pi * r) ∧
      -ρ₀ * deriv (φ r) t = ρ₀ * deriv Q τ / (4 * Real.pi * r) ∧
      deriv (fun s => φ s t) r = 1 / (4 * Real.pi) * (Q τ / r ^ 2 + deriv Q τ / (c * r)) := by
  intro τ
  have hprofile (s : ℝ) : Q s = -(4 * Real.pi) * F s :=
    tendsto_nhds_unique (hflux s) (outgoing_flux hF hout s)
  have hF' := hF.differentiable (by norm_num)
  have hder : deriv Q τ = -(4 * Real.pi) * deriv F τ :=
    ((hQ.differentiable (by norm_num) τ).hasDerivAt).unique
      (((hF' τ).hasDerivAt.const_mul (-(4 * Real.pi))).congr_of_eventuallyEq
        (Eventually.of_forall hprofile))
  have he (s : ℝ) : φ r s = F (s - r / c) / r :=
    (eq_div_iff hr.ne').2 ((mul_comm _ _).trans (hout r hr s))
  have ht : HasDerivAt (φ r) (deriv F τ / r) t := by
    have hτ : HasDerivAt (fun s => s - r / c) 1 t := by
      simpa using (hasDerivAt_id' t).fun_sub (hasDerivAt_const t (r / c))
    have hd := ((hF' τ).hasDerivAt.comp t hτ).div_const r
    rw [mul_one] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall he)
  rw [hprofile τ, hder, ht.deriv, (outgoing_radial_derivative hF' hout hr t).deriv, he t]
  dsimp [τ]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
  ring

end Acoustics
