/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.EarthScience.SphericalCoordinates
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Lambert cylindrical equal-area projection of a spherical cell -/

namespace WantedExt.EarthScience

open MeasureTheory
open scoped ContDiff

/-- On a sphere of radius `R > 0`, the equatorial Lambert cylindrical equal-area projection
sends a closed latitude–longitude cell strictly inside one longitude chart and away from the
poles bijectively onto the specified rectangle. All angles are in radians; the central meridian
`lam₀` is arbitrary. `P` is the spherical parametrization whose squared norm is given by
`EarthScience.spherical_point_norm_sq`.

The projection sends `(φ, λ)` to `(x, y) = (R * (λ - lam₀), R * sin φ)`, where `λ` is the
continuous longitude of the chosen chart `(c, c + 2π)` and `λ - lam₀` is not reduced. Snyder's
formulas for the sphere (§10, p. 77, after (10-2b)) instead add or subtract 360° to bring
`λ - lam₀` within ±180°, so a cell that is one rectangle here can be split at that seam on
Snyder's map.

The partial derivatives `u` and `v` are computed from the ambient derivative of `P`.
`J` is their cross product's Euclidean norm, and `areaS` is its parametric surface-area integral.
The patch is smooth, injective and regular on the compact parameter rectangle, and `J` is
integrable there. Its surface area equals the rectangle's two-dimensional Lebesgue area
`areaQ`, namely `R ^ 2 * (lam₂ - lam₁) * (sin φ₂ - sin φ₁) > 0`.

Sources: J. P. Snyder, *Map Projections: A Working Manual*, USGS Professional Paper 1395
(1987), §10, pp. 76–85, especially p. 77 and equations (10-1), (10-2), (10-2a), (10-2b),
specialized to standard parallel zero; §4, p. 20.
https://pubs.usgs.gov/pp/1395/report.pdf
OpenStax, *Calculus Volume 3*, §6.6, equation (6.18), for parametric surface area.
https://openstax.org/books/calculus-volume-3/pages/6-6-surface-integrals
Penn State GEOG 160, §2.3, “What are Map Projections?”
https://courses.ems.psu.edu/geog160/node/1918 -/
public theorem_wanted lambert_cylindrical_equal_area
    (R c lam₀ φ₁ φ₂ lam₁ lam₂ : ℝ) (hR : 0 < R)
    (hφ₁ : -Real.pi / 2 < φ₁) (hφ : φ₁ < φ₂) (hφ₂ : φ₂ < Real.pi / 2)
    (hlam₁ : c < lam₁) (hlam : lam₁ < lam₂) (hlam₂ : lam₂ < c + 2 * Real.pi) :
    let D : Set (ℝ × ℝ) := Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂
    let P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
      WithLp.toLp 2 ![R * Real.cos p.1 * Real.cos p.2,
        R * Real.cos p.1 * Real.sin p.2, R * Real.sin p.1]
    let S := P '' D
    let L : ℝ × ℝ → ℝ × ℝ := fun p => (R * (p.2 - lam₀), R * Real.sin p.1)
    let Q : Set (ℝ × ℝ) :=
      Set.Icc (R * (lam₁ - lam₀)) (R * (lam₂ - lam₀)) ×ˢ
        Set.Icc (R * Real.sin φ₁) (R * Real.sin φ₂)
    let u : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => fderiv ℝ P p (1, 0)
    let v : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => fderiv ℝ P p (0, 1)
    let J : ℝ × ℝ → ℝ := fun p =>
      ‖(WithLp.toLp 2 (crossProduct (WithLp.ofLp (u p)) (WithLp.ofLp (v p))) :
        EuclideanSpace ℝ (Fin 3))‖
    let areaS : ℝ := ∫ p in D, J p ∂(volume.prod volume)
    let areaQ : ℝ := volume.real Q
    IsCompact D ∧ ContDiff ℝ ∞ P ∧ Set.InjOn P D ∧
      (∀ p ∈ D, J p ≠ 0) ∧ IntegrableOn J D (volume.prod volume) ∧
      (∃ F : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ,
        (∀ p ∈ D, F (P p) = L p) ∧ Set.BijOn F S Q) ∧
      areaS = areaQ ∧
      areaQ = R ^ 2 * (lam₂ - lam₁) * (Real.sin φ₂ - Real.sin φ₁) ∧
      0 < R ^ 2 * (lam₂ - lam₁) * (Real.sin φ₂ - Real.sin φ₁)

end WantedExt.EarthScience
