/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Physlib.StatisticalMechanics.BoltzmannConstant
public import PhyslibExt.CondensedMatter.Transport.FickDiffusion
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Analysis.PDE.HeatKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Einstein's Brownian displacement law

The equilibrium diffusion coefficient and probability moments of the one-dimensional 1905 law.

## i. Overview

Osmotic equilibrium `ρF = kBTg` and zero net flux `ρF/ζ = Dg`, with `ζ ≠ 0` and `g ≠ 0`,
give `D = kBT/ζ`. Stokes drag `ζ = 6πηa` then gives `D = kBT/(6πηa)`.
All scalars are numerical values in one consistent choice of units; the paper's `R/N` is
represented by Physlib's `BoltzmannConstant`.

The displacement density is the existing `CondensedMatter.Diffusion.gauss` at mass one:
`gauss 1 D x t = exp(-x²/(4Dt))/sqrt(4πDt)` for `D > 0`, `t > 0`. No kernel is defined here.
Canonical `gauss_mass` gives `∫ gauss 1 D x t dx = 1`, and `gauss_pde` gives
`∂t gauss = D ∂x² gauss`. Its derivatives actually exist by `gauss_xderiv_value`,
`gauss_xxderiv_value`, and `gauss_tderiv_value`; these are `HasDerivAt` statements.
Canonical `gauss_weak_limit` gives `∫ gauss 1 D x t * φ x dx → φ 0` as `t → 0⁺`, for `D > 0`
and every bounded continuous real `φ`.

The bridges below identify this kernel with the Gaussian probability density and the heat
kernel at time `Dt`. Its actual second moment is `2Dt` and its RMS is `sqrt(2Dt)`.
The `t = 0` Gaussian-law specialization equals `Measure.dirac 0`; this equality is distinct
from the canonical positive-time weak limit. The totalized `gauss` formula is zero at `D = 0`
or `t = 0`.

This development assumes the local osmotic balance and constitutive drag law. It does not
derive either from free energy or fluid mechanics, justify a random-walk continuum limit,
or treat the finite-inertia Langevin or Ornstein–Uhlenbeck velocity law.

## ii. Key results

- `einstein_relation`, `einstein_relation_of_density`: `D = kBT/ζ` from the two balances
- `stokes_einstein_relation`: `D = kBT/(6πηa)` conditional on Stokes drag
- `gauss_eq_gaussianPDFReal`, `gaussianReal_eq_withDensity_gauss`: the probability-law bridges
- `mean_sq_displacement`, `integral_sq_mul_gauss`: actual second moment `2Dt`
- `rms_displacement`, `rms_displacement_stokes`: the actual root-mean-square displacement
- `gauss_eq_heatKernel`: agreement with the existing heat kernel at time `Dt`

Normalization, classical derivatives, the PDE and weak initial convergence are reused directly
from `PhyslibExt.CondensedMatter.Transport.FickDiffusion` as described above.

## iii. Table of contents

- A. Equilibrium and transport
- B. Probability bridges and moments
- C. Zero-time and zero-diffusivity specializations
- D. Heat-kernel bridge

## iv. References

A. Einstein, *On the Motion of Small Particles Suspended in Liquids at Rest Required by the
Molecular-Kinetic Theory of Heat*, Annalen der Physik 17 (1905), 549–560, §§3–5,
[Translation](https://personal.lse.ac.uk/robert49/teaching/ph232/pdf/einstein-brownianmotion.pdf).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory CondensedMatter.Diffusion
open MathlibExt.Analysis.PDE.HeatKernel
open scoped NNReal

namespace EinsteinBrownianMotion

/-! ## A. Equilibrium and transport -/

/-- Assume `ρ * F = kB * T * g` and `ρ * F / ζ = D * g`, with `ζ ≠ 0` and `g ≠ 0`.
Then `D = kB * T / ζ`. Here `ρ` is number density, `F` force per particle, `g` the local density
gradient and `ζ` linear drag. The balances are equations 18 and 23, with the Stokes drag
`6πkP` in equation 23 generalized to `ζ`. The nonzero gradient permits cancellation. -/
theorem einstein_relation (kB : BoltzmannConstant) (T ρ F g D ζ : ℝ)
    (hζ : ζ ≠ 0) (hg : g ≠ 0)
    (hosmotic : -F * ρ + (kB : ℝ) * T * g = 0)
    (hflux : ρ * F / ζ - D * g = 0) : D = (kB : ℝ) * T / ζ := by
  apply (eq_div_iff hζ).2
  apply mul_right_cancel₀ hg
  have hforce : ρ * F = (kB : ℝ) * T * g := by nlinarith [hosmotic]
  have hdrag : ρ * F = D * g * ζ := (div_eq_iff hζ).mp (sub_eq_zero.mp hflux)
  nlinarith [hforce, hdrag]

/-- At `x`, assume `ρ(x) * F = kB * T * ρ'(x)` and `ρ(x) * F / ζ = D * ρ'(x)`, with
`ζ ≠ 0` and `ρ'(x) ≠ 0`. Then `D = kB * T / ζ`. The derivative is `deriv ρ x`; its nonzero
value also rules out Lean's zero default for a nonexistent derivative. The balances are
equations 18 and 23, with the Stokes drag `6πkP` in equation 23 generalized to `ζ`. -/
theorem einstein_relation_of_density (kB : BoltzmannConstant) (T : ℝ) (ρ : ℝ → ℝ)
    (x F D ζ : ℝ) (hζ : ζ ≠ 0) (hgradient : deriv ρ x ≠ 0)
    (hosmotic : -F * ρ x + (kB : ℝ) * T * deriv ρ x = 0)
    (hflux : ρ x * F / ζ - D * deriv ρ x = 0) : D = (kB : ℝ) * T / ζ := by
  exact einstein_relation kB T (ρ x) F (deriv ρ x) D ζ hζ hgradient hosmotic hflux

/-- Assume `ρ * F = kB * T * g`, `ρ * F / ζ = D * g`, `ζ ≠ 0`, `g ≠ 0`, and the Stokes
law `ζ = 6πηa`. Then `D = kB * T / (6πηa)` (equation 24). Here `η` is fluid viscosity and `a`
sphere radius in consistent units; the constitutive drag law is assumed. -/
theorem stokes_einstein_relation (kB : BoltzmannConstant) (T ρ F g D ζ η a : ℝ)
    (hζ : ζ ≠ 0) (hg : g ≠ 0)
    (hosmotic : -F * ρ + (kB : ℝ) * T * g = 0)
    (hflux : ρ * F / ζ - D * g = 0)
    (hStokes : ζ = 6 * Real.pi * η * a) :
    D = (kB : ℝ) * T / (6 * Real.pi * η * a) := by
  rw [einstein_relation kB T ρ F g D ζ hζ hg hosmotic hflux, hStokes]

/-! ## B. Probability bridges and moments -/

/-- For nonnegative `D` and `t`, `gauss 1 D x t = gaussianPDFReal 0 (2 * D * t) x`.
This identifies the canonical unit-mass Fick kernel with the zero-mean Gaussian density of
variance parameter `2Dt`. Both functions are zero at either zero boundary. -/
lemma gauss_eq_gaussianPDFReal (D t : ℝ≥0) (x : ℝ) :
    gauss 1 (D : ℝ) x t = gaussianPDFReal 0 (2 * D * t) x := by
  unfold gauss gaussianPDFReal
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, sub_zero, one_div]
  rw [show 2 * Real.pi * (2 * (D : ℝ) * t) = 4 * Real.pi * D * t by ring,
    show 2 * (2 * (D : ℝ) * t) = 4 * D * t by ring]


/-- For `D > 0` and `t > 0`,
`gaussianReal 0 (2 * D * t) = volume.withDensity (fun x => ofReal (gauss 1 D x t))`.
Here `ofReal` takes values in the extended nonnegative reals. This is the probability law
with canonical Fick density `exp(-x²/(4Dt))/sqrt(4πDt)`. -/
lemma gaussianReal_eq_withDensity_gauss (D t : ℝ≥0) (hD : 0 < D) (ht : 0 < t) :
    gaussianReal 0 (2 * D * t) =
      volume.withDensity (fun x => ENNReal.ofReal (gauss 1 (D : ℝ) x t)) := by
  rw [gaussianReal_of_var_ne_zero 0
    (mul_ne_zero (mul_ne_zero two_ne_zero hD.ne') ht.ne')]
  congr 1
  funext x
  exact congrArg ENNReal.ofReal (gauss_eq_gaussianPDFReal D t x).symm


/-- For nonnegative `D` and `t`, `x ↦ x²` is integrable under `gaussianReal 0 (2 * D * t)`.
This includes the zero-time and zero-diffusivity specializations. -/
lemma integrable_sq_displacement (D t : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (2 * D * t)) := by
  exact (memLp_id_gaussianReal (μ := 0) (v := 2 * D * t) 2).integrable_sq

/-- For nonnegative `D` and `t`, the actual second moment is
`∫ x, x² ∂gaussianReal 0 (2 * D * t) = 2Dt` (equation 37), including both zero boundaries.
The proof uses Mathlib's calculated Gaussian variance and calculated zero mean. -/
theorem mean_sq_displacement (D t : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * D * t) = 2 * (D : ℝ) * t := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 2 * D * t)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  simpa only [sub_zero, NNReal.coe_mul, NNReal.coe_ofNat] using h

/-- For `D > 0` and `t > 0`, `x ↦ x² * gauss 1 D x t` is Lebesgue integrable,
so the canonical density-weighted squared displacement has a finite absolute integral. -/
lemma integrable_sq_mul_gauss (D t : ℝ≥0) (hD : 0 < D) (ht : 0 < t) :
    Integrable (fun x : ℝ => x ^ 2 * gauss 1 (D : ℝ) x t) := by
  have h := integrable_sq_displacement D t
  rw [gaussianReal_eq_withDensity_gauss D t hD ht] at h
  have hw := (integrable_withDensity_iff_integrable_smul'
    (show Measurable (fun x => ENNReal.ofReal (gauss 1 (D : ℝ) x t)) by
      unfold gauss
      fun_prop)
    (ae_of_all volume (fun _ => ENNReal.ofReal_lt_top))).mp h
  have hn : ∀ x, 0 ≤ gauss 1 (D : ℝ) x t := fun x =>
    gauss_nonneg 1 D x t zero_lt_one (NNReal.coe_pos.mpr hD) (NNReal.coe_pos.mpr ht)
  simpa [ENNReal.toReal_ofReal, hn, smul_eq_mul, mul_comm] using hw


/-- For `D > 0` and `t > 0`, `∫ x, x² * gauss 1 D x t = 2Dt` with respect to Lebesgue
measure. This calculates the second moment in equation 37 from the canonical unit-mass
Gaussian density appearing in equation 36. -/
theorem integral_sq_mul_gauss (D t : ℝ≥0) (hD : 0 < D) (ht : 0 < t) :
    ∫ x : ℝ, x ^ 2 * gauss 1 (D : ℝ) x t = 2 * (D : ℝ) * t := by
  have h := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 2 * D * t)
    (f := fun x : ℝ => x ^ 2)
    (mul_ne_zero (mul_ne_zero two_ne_zero hD.ne') ht.ne')
  rw [mean_sq_displacement] at h
  simp only [smul_eq_mul] at h
  calc
    _ = ∫ x : ℝ, gaussianPDFReal 0 (2 * D * t) x * x ^ 2 := by
      apply integral_congr_ae
      exact ae_of_all volume (fun x => by
        change x ^ 2 * gauss 1 (D : ℝ) x t = gaussianPDFReal 0 (2 * D * t) x * x ^ 2
        rw [gauss_eq_gaussianPDFReal, mul_comm])
    _ = 2 * (D : ℝ) * t := h.symm


/-- For nonnegative `D` and `t`,
`sqrt (∫ x, x² ∂gaussianReal 0 (2 * D * t)) = sqrt (2Dt)` (equations 37 and 39).
This is the square root of the actual second moment, including both zero boundaries. -/
theorem rms_displacement (D t : ℝ≥0) :
    Real.sqrt (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * D * t)) =
      Real.sqrt (2 * (D : ℝ) * t) := by
  rw [mean_sq_displacement]

/-- Assume `ρ * F = kB * T * g`, `ρ * F / ζ = D * g`, `ζ ≠ 0`, `g ≠ 0`, and Stokes drag
`ζ = 6πηa`, with nonnegative `D` and `t`. Then
`sqrt (∫ x, x² ∂gaussianReal 0 (2 * D * t)) = sqrt t * sqrt (kB * T / (3πηa))` (equation 40).
Here `η` is fluid viscosity and `a` sphere radius in consistent units. -/
theorem rms_displacement_stokes (kB : BoltzmannConstant) (T ρ F g ζ η a : ℝ) (D t : ℝ≥0)
    (hζ : ζ ≠ 0) (hg : g ≠ 0)
    (hosmotic : -F * ρ + (kB : ℝ) * T * g = 0)
    (hflux : ρ * F / ζ - (D : ℝ) * g = 0) (hStokes : ζ = 6 * Real.pi * η * a) :
    Real.sqrt (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (2 * D * t)) =
      Real.sqrt (t : ℝ) * Real.sqrt ((kB : ℝ) * T / (3 * Real.pi * η * a)) := by
  rw [rms_displacement]
  have h := stokes_einstein_relation kB T ρ F g D ζ η a hζ hg hosmotic hflux hStokes
  rw [h]
  have hfactor : 2 * ((kB : ℝ) * T / (6 * Real.pi * η * a)) * t =
      (t : ℝ) * ((kB : ℝ) * T / (3 * Real.pi * η * a)) := by
    rw [show 6 * Real.pi * η * a = 2 * (3 * Real.pi * η * a) by ring,
      div_mul_eq_div_div]
    ring
  rw [hfactor, Real.sqrt_mul t.coe_nonneg]

/-! ## C. Zero-time and zero-diffusivity specializations -/

/-- For nonnegative `D`, `gaussianReal 0 (2 * D * 0) = Measure.dirac 0`.
This is the zero-time specialization of the Gaussian law, not a positive-time limit theorem. -/
lemma gaussian_law_zero_time (D : ℝ≥0) :
    gaussianReal 0 (2 * D * 0) = Measure.dirac 0 := by
  simp


/-- For nonnegative `t`, `gaussianReal 0 (2 * 0 * t) = Measure.dirac 0`:
zero diffusivity specializes the Gaussian displacement law to the point mass at zero. -/
lemma gaussian_law_zero_diffusivity (t : ℝ≥0) :
    gaussianReal 0 (2 * 0 * t) = Measure.dirac 0 := by
  simp


/-- For nonnegative `D` and every real `x`, `gauss 1 D x 0 = 0` by totalized division.
This is the value of the canonical formula at time zero, not the Gaussian-law specialization. -/
lemma gauss_zero_time (D : ℝ≥0) (x : ℝ) : gauss 1 (D : ℝ) x 0 = 0 := by
  simp [gauss]


/-- For nonnegative `t` and every real `x`, `gauss 1 0 x t = 0` by totalized division. -/
lemma gauss_zero_diffusivity (t : ℝ≥0) (x : ℝ) : gauss 1 0 x t = 0 := by
  simp [gauss]


/-! ## D. Heat-kernel bridge -/

/-- For `D > 0` and real `t > 0`,
`gauss 1 D x t = heatKernel ℝ (D * t) x = exp(-x²/(4Dt))/sqrt(4πDt)`.
This identifies the canonical unit-mass Fick kernel with the one-dimensional heat kernel
at rescaled time `Dt`; it makes no assertion about negative-time heat kernels. -/
lemma gauss_eq_heatKernel (D : ℝ≥0) (t x : ℝ) (hD : 0 < D) (ht : 0 < t) :
    gauss 1 (D : ℝ) x t = heatKernel ℝ ((D : ℝ) * t) x := by
  unfold gauss heatKernel
  simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs, one_div]
  rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg (show 0 ≤ 4 * Real.pi * ((D : ℝ) * t) by positivity),
    ← Real.sqrt_eq_rpow]
  simp only [mul_assoc]


end EinsteinBrownianMotion
