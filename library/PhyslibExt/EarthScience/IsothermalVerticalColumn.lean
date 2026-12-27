/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale height and column density of an isothermal disk

Vertical hydrostatic balance in linear gravity determines a Gaussian density profile.

## i. Overview

At a fixed cylindrical radius `R`, the disk orbits a point mass `M`. The thin-disk
model neglects the disk's self-gravity and takes the vertical acceleration to be
`-ΩK² z`, with `ΩK = √(G M / R³)`. The sound speed `c` is independent of height,
so the gas pressure is `c² ρ`. The scale height is `H = c / ΩK`.

The proof multiplies the density by `exp (z² / (2 H²))`. This product has zero
derivative on the entire real line, including the midplane. Its value there fixes
the amplitude. Integrating the resulting profile over both sides of the disk gives
the mass per unit area in this linear-gravity model.

## ii. Key results

- `EarthScience.isothermalDisk_verticalColumn` gives the profile at every height,
  its integrability and its integral in terms of the midplane density.

## iii. Table of contents

- A. Integrating factor and Gaussian integral
- B. Hydrostatic balance in an isothermal disk

## iv. References

- [P. J. Armitage, *Lecture notes on accretion disk physics*, arXiv:2201.07262v1
  (2022), §II, (1), p. 2 and §II.A, (3)–(10), pp. 2–3][armitage2022diskv1].
  In (7) the second expression for the profile omits the exponential in this
  version. Substituting `h = c_s / ΩK` from (8) into the first expression gives
  the profile used here, with `H` denoting `h`.
-/

open MeasureTheory Real

namespace EarthScience

/-! ## A. Integrating factor and Gaussian integral -/

/-- Multiplication by `exp (a z²)` removes the linear height term from the density equation. -/
private lemma profile_of_deriv {ρ : ℝ → ℝ} {a : ℝ} (hd : Differentiable ℝ ρ)
    (hslope : ∀ z, deriv ρ z = -ρ z * (a * (2 * z))) (z : ℝ) :
    ρ z = ρ 0 * exp (-a * z ^ 2) := by
  let f : ℝ → ℝ := fun t => ρ t * exp (a * t ^ 2)
  have hzero (x : ℝ) : HasDerivAt f 0 x := by
    have hpow : HasDerivAt (fun t : ℝ => a * t ^ 2) (a * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul a
    refine ((hd x).hasDerivAt.mul hpow.exp).congr_deriv ?_
    rw [hslope]
    ring
  have hconst : f z = f 0 := is_const_of_deriv_eq_zero
    (fun x => (hzero x).differentiableAt) (fun x => (hzero x).deriv) z 0
  rw [neg_mul, exp_neg, ← div_eq_mul_inv]
  apply (eq_div_iff (exp_pos _).ne').mpr
  simpa [f] using hconst

/-- A Gaussian profile with positive scale height is integrable on the whole vertical line. -/
private lemma column_of_profile {ρ : ℝ → ℝ} {d H : ℝ} (hH : 0 < H)
    (h : ∀ z, ρ z = d * exp (-(2 * H ^ 2)⁻¹ * z ^ 2)) :
    Integrable ρ ∧ (∫ z : ℝ, ρ z) = √(2 * π) * H * d := by
  rw [funext h]
  have ha : 0 < (2 * H ^ 2)⁻¹ := by positivity
  refine ⟨(integrable_exp_neg_mul_sq ha).const_mul d, ?_⟩
  rw [integral_const_mul, integral_gaussian, div_inv_eq_mul,
    show π * (2 * H ^ 2) = 2 * π * H ^ 2 by ring,
    sqrt_mul (by positivity : 0 ≤ 2 * π), sqrt_sq hH.le, mul_comm]

/-! ## B. Hydrostatic balance in an isothermal disk -/

/-- **Scale height and column density of an isothermal disk.** Assume `G > 0`,
`M > 0`, `R > 0` and `c > 0`. At radius `R` around a point mass `M`, let
`ΩK = √(G M / R³)` and `H = c / ΩK` for constant sound speed `c`. Suppose the
positive differentiable density `ρ` has pressure `c² ρ` in
hydrostatic balance under the linear vertical acceleration `-ΩK² z`. Then
`ρ(z) = ρ(0) exp(-z² / (2 H²))` at every real height. The density is integrable
and its full vertical column is `√(2π) H ρ(0)`. Positivity of `ρ` describes the
physical regime. The integrating factor works without dividing by the density.

Source: [P. J. Armitage, *Lecture notes on accretion disk physics*, arXiv:2201.07262v1
(2022), §II, (1), p. 2 and §II.A, (3)–(10), pp. 2–3][armitage2022diskv1]. -/
public theorem isothermalDisk_verticalColumn
    {ρ : ℝ → ℝ} {G M R c : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hc : 0 < c)
    (_hρ : ∀ z, 0 < ρ z) (hd : Differentiable ℝ ρ) :
    let ΩK := √(G * M / R ^ 3)
    let H := c / ΩK
    (∀ z : ℝ, deriv (fun t => c ^ 2 * ρ t) z = -ρ z * ΩK ^ 2 * z) →
      (∀ z : ℝ, ρ z = ρ 0 * exp (-(z ^ 2) / (2 * H ^ 2))) ∧
      Integrable ρ ∧ (∫ z : ℝ, ρ z) = √(2 * π) * H * ρ 0 := by
  intro ΩK H hbal
  have hΩ : 0 < ΩK := by dsimp [ΩK]; positivity
  have hH : 0 < H := div_pos hc hΩ
  let a := (2 * H ^ 2)⁻¹
  have hslope (z : ℝ) : deriv ρ z = -ρ z * (a * (2 * z)) := by
    have hP : c ^ 2 * deriv ρ z = -ρ z * ΩK ^ 2 * z :=
      ((hd z).hasDerivAt.const_mul (c ^ 2)).deriv.symm.trans (hbal z)
    apply mul_left_cancel₀ (pow_ne_zero 2 hc.ne')
    rw [hP]
    dsimp [a, H]
    field_simp
  have hp := profile_of_deriv hd hslope
  refine ⟨?_, column_of_profile hH hp⟩
  intro z
  rw [hp z, show -a * z ^ 2 = -(z ^ 2) / (2 * H ^ 2) by dsimp [a]; ring]

end EarthScience
