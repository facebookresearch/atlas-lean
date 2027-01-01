/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lambert cylindrical equal-area projection of a spherical cell

On a sphere of radius `R > 0`, the equatorial Lambert cylindrical equal-area projection
sends a closed latitude–longitude cell strictly inside one longitude chart and away from the
poles bijectively onto a rectangle of the same surface area. All angles are in radians.

## i. Overview

The spherical patch `P(φ, λ) = R (cos φ cos λ, cos φ sin λ, sin φ)` over the parameter
rectangle `D = [φ₁, φ₂] × [lam₁, lam₂]` is smooth and injective: latitudes are recovered from
`sine` on `(-π/2, π/2)` and longitudes from `sine` and `cosine` together on an interval of
length less than `2π`. The partial derivatives from the ambient derivative have cross
product of norm `R ^ 2 * cos φ > 0`, so the parametric surface area is the integral of
`R ^ 2 * cos φ` over `D`, which Fubini splits into
`R ^ 2 * (lam₂ - lam₁) * (sin φ₂ - sin φ₁)`. The projection
`(φ, λ) ↦ (R * (λ - lam₀), R * sin φ)` sends `D` onto the rectangle `Q` with the same area,
and the map sending a patch point to `L` of its unique parameter preimage in `D`, defined
by classical choice using injectivity, witnesses the bijection onto `Q`.

## ii. Key results

- `PhyslibExt.EarthScience.lambert_cylindrical_equal_area`: the parameter rectangle is
  compact, the patch is smooth, injective and regular with integrable Jacobian norm, the
  patch maps bijectively onto the rectangle `Q`, and both areas equal
  `R ^ 2 * (lam₂ - lam₁) * (sin φ₂ - sin φ₁) > 0`.

## iii. Table of contents

- A. Trigonometric injectivity facts
- B. Partial derivatives and the Jacobian norm
- C. Smoothness of the patch
- D. Compactness, integrability, areas and the bijection

## iv. References

- J. P. Snyder, *Map Projections: A Working Manual*, USGS Professional Paper 1395
  (1987), §10, pp. 76–85, especially p. 77 and equations (10-1), (10-2), (10-2a), (10-2b),
  specialized to standard parallel zero; §4, p. 20.
  https://pubs.usgs.gov/pp/1395/report.pdf
- OpenStax, *Calculus Volume 3*, §6.6, equation (6.18), for parametric surface area.
  https://openstax.org/books/calculus-volume-3/pages/6-6-surface-integrals
- Penn State GEOG 160, §2.3, “What are Map Projections?”
  https://courses.ems.psu.edu/geog160/node/1918
-/

@[expose] public section

namespace PhyslibExt.EarthScience

open MeasureTheory

/-! ## A. Trigonometric injectivity facts -/

private lemma long_eq_of_sin_cos (lam lam' lo hi : ℝ) (hlen : hi - lo < 2 * Real.pi)
    (hlam : lam ∈ Set.Icc lo hi) (hlam' : lam' ∈ Set.Icc lo hi)
    (hsin : Real.sin lam = Real.sin lam') (hcos : Real.cos lam = Real.cos lam') :
    lam = lam' := by
  have hsub : Real.cos (lam - lam') = 1 := by
    rw [Real.cos_sub]
    linear_combination hcos * Real.cos lam' + hsin * Real.sin lam' +
      Real.cos_sq_add_sin_sq lam'
  have h1 : -(2 * Real.pi) < lam - lam' := by
    have := hlam.1
    have := hlam'.2
    linarith
  have h2 : lam - lam' < 2 * Real.pi := by
    have := hlam.2
    have := hlam'.1
    linarith
  have := (Real.cos_eq_one_iff_of_lt_of_lt h1 h2).1 hsub
  linarith

private lemma injOn_P (R c φ₁ φ₂ lam₁ lam₂ : ℝ) (hR : 0 < R)
    (hφ₁ : -Real.pi / 2 < φ₁) (_hφ : φ₁ < φ₂) (hφ₂ : φ₂ < Real.pi / 2)
    (hlam₁ : c < lam₁) (_hlam : lam₁ < lam₂) (hlam₂ : lam₂ < c + 2 * Real.pi) :
    Set.InjOn (fun p : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos p.1 * Real.cos p.2,
      R * Real.cos p.1 * Real.sin p.2, R * Real.sin p.1])
      (Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂) := by
  intro p hp q hq hPpq
  obtain ⟨⟨hp1lo, hp1hi⟩, ⟨hp2lo, hp2hi⟩⟩ := hp
  obtain ⟨⟨hq1lo, hq1hi⟩, ⟨hq2lo, hq2hi⟩⟩ := hq
  have hRne : R ≠ 0 := ne_of_gt hR
  have e2 : R * Real.sin p.1 = R * Real.sin q.1 := by
    have h := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => WithLp.ofLp y 2) hPpq
    simpa using h
  have hsin : Real.sin p.1 = Real.sin q.1 := mul_left_cancel₀ hRne e2
  have hp1lo' : -(Real.pi / 2) < p.1 := by
    have := lt_of_lt_of_le hφ₁ hp1lo
    linarith
  have hq1lo' : -(Real.pi / 2) < q.1 := by
    have := lt_of_lt_of_le hφ₁ hq1lo
    linarith
  have hp1mem : p.1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨hp1lo', lt_of_le_of_lt hp1hi hφ₂⟩
  have hq1mem : q.1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨hq1lo', lt_of_le_of_lt hq1hi hφ₂⟩
  have hφeq : p.1 = q.1 :=
    Real.injOn_sin (Set.Ioo_subset_Icc_self hp1mem) (Set.Ioo_subset_Icc_self hq1mem) hsin
  have hcospos : 0 < Real.cos p.1 := Real.cos_pos_of_mem_Ioo hp1mem
  have hcosne : Real.cos p.1 ≠ 0 := ne_of_gt hcospos
  have e0 : R * Real.cos p.1 * Real.cos p.2 = R * Real.cos q.1 * Real.cos q.2 := by
    have h := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => WithLp.ofLp y 0) hPpq
    simpa using h
  have e1 : R * Real.cos p.1 * Real.sin p.2 = R * Real.cos q.1 * Real.sin q.2 := by
    have h := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => WithLp.ofLp y 1) hPpq
    simpa using h
  rw [← hφeq] at e0 e1
  have hcos2 : Real.cos p.2 = Real.cos q.2 :=
    mul_left_cancel₀ (mul_ne_zero hRne hcosne) e0
  have hsin2 : Real.sin p.2 = Real.sin q.2 :=
    mul_left_cancel₀ (mul_ne_zero hRne hcosne) e1
  have hlen : lam₂ - lam₁ < 2 * Real.pi := by linarith
  have hlamEq : p.2 = q.2 :=
    long_eq_of_sin_cos _ _ _ _ hlen ⟨hp2lo, hp2hi⟩ ⟨hq2lo, hq2hi⟩ hsin2 hcos2
  exact Prod.ext hφeq hlamEq

/-! ## B. Partial derivatives and the Jacobian norm -/

private lemma hf1 (R : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => R * Real.cos q.1 * Real.cos q.2)
      ((R * Real.cos p.1) • ((-Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (Real.cos p.2) • (R • ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)))
      p := by
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hcos1 : HasFDerivAt (Real.cos ∘ Prod.fst : ℝ × ℝ → ℝ)
      ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p hfst
  have hcos2 : HasFDerivAt (Real.cos ∘ Prod.snd : ℝ × ℝ → ℝ)
      ((-Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p hsnd
  have hRcos1 : HasFDerivAt (fun q : ℝ × ℝ => R * Real.cos q.1)
      (R • ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    hcos1.const_mul R
  exact hRcos1.mul hcos2

private lemma hf2 (R : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => R * Real.cos q.1 * Real.sin q.2)
      ((R * Real.cos p.1) • ((Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (Real.sin p.2) • (R • ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)))
      p := by
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hcos1 : HasFDerivAt (Real.cos ∘ Prod.fst : ℝ × ℝ → ℝ)
      ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p hfst
  have hsin2 : HasFDerivAt (Real.sin ∘ Prod.snd : ℝ × ℝ → ℝ)
      ((Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p hsnd
  have hRcos1 : HasFDerivAt (fun q : ℝ × ℝ => R * Real.cos q.1)
      (R • ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    hcos1.const_mul R
  exact hRcos1.mul hsin2

private lemma hf3 (R : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => R * Real.sin q.1)
      (R • ((Real.cos p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsin1 : HasFDerivAt (Real.sin ∘ Prod.fst : ℝ × ℝ → ℝ)
      ((Real.cos p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p hfst
  exact hsin1.const_mul R

private lemma hm (R : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt
      (fun q : ℝ × ℝ => ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1])
      (ContinuousLinearMap.pi
        ![((R * Real.cos p.1) • ((-Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          (Real.cos p.2) • (R • ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ))),
        ((R * Real.cos p.1) • ((Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          (Real.sin p.2) • (R • ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ))),
        (R • ((Real.cos p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ))])
      p := by
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · simpa [ContinuousLinearMap.proj_pi] using hf1 R p
  · simpa [ContinuousLinearMap.proj_pi] using hf2 R p
  · simpa [ContinuousLinearMap.proj_pi] using hf3 R p

private lemma hP (R : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt
      (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1])
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![((R * Real.cos p.1) • ((-Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
            (Real.cos p.2) • (R • ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ))),
          ((R * Real.cos p.1) • ((Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
            (Real.sin p.2) • (R • ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ))),
          (R • ((Real.cos p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ))]))
      p :=
  (ContinuousLinearMap.hasFDerivAt
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap).comp
    p (hm R p)

private lemma hu0 (R : ℝ) (p : ℝ × ℝ) :
    WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
      R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0)) 0
      = -R * Real.sin p.1 * Real.cos p.2 := by
  rw [(hP R p).fderiv]
  simp
  ring

private lemma hu1 (R : ℝ) (p : ℝ × ℝ) :
    WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
      R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0)) 1
      = -R * Real.sin p.1 * Real.sin p.2 := by
  rw [(hP R p).fderiv]
  simp
  ring

private lemma hu2 (R : ℝ) (p : ℝ × ℝ) :
    WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
      R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0)) 2
      = R * Real.cos p.1 := by
  rw [(hP R p).fderiv]
  simp

private lemma hv0 (R : ℝ) (p : ℝ × ℝ) :
    WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
      R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1)) 0
      = -R * Real.cos p.1 * Real.sin p.2 := by
  rw [(hP R p).fderiv]
  simp

private lemma hv1 (R : ℝ) (p : ℝ × ℝ) :
    WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
      R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1)) 1
      = R * Real.cos p.1 * Real.cos p.2 := by
  rw [(hP R p).fderiv]
  simp

private lemma hv2 (R : ℝ) (p : ℝ × ℝ) :
    WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
      R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1)) 2 = 0 := by
  rw [(hP R p).fderiv]
  simp

private lemma cross0 (R : ℝ) (p : ℝ × ℝ) :
    (crossProduct
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0)))
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1)))) 0
      = -(R ^ 2 * Real.cos p.1 ^ 2 * Real.cos p.2) := by
  have h : (crossProduct
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0)))
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1)))) 0
      = (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0))) 1 *
        (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1))) 2 -
        (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0))) 2 *
        (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1))) 1 := rfl
  rw [h, hu1 R p, hv2 R p, hu2 R p, hv1 R p]
  ring

private lemma cross1 (R : ℝ) (p : ℝ × ℝ) :
    (crossProduct
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0)))
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1)))) 1
      = -(R ^ 2 * Real.cos p.1 ^ 2 * Real.sin p.2) := by
  have h : (crossProduct
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0)))
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1)))) 1
      = (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0))) 2 *
        (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1))) 0 -
        (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0))) 0 *
        (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1))) 2 := rfl
  rw [h, hu2 R p, hv0 R p, hu0 R p, hv2 R p]
  ring

private lemma cross2 (R : ℝ) (p : ℝ × ℝ) :
    (crossProduct
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0)))
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1)))) 2
      = -(R ^ 2 * Real.sin p.1 * Real.cos p.1) := by
  have h : (crossProduct
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0)))
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1)))) 2
      = (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0))) 0 *
        (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1))) 1 -
        (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0))) 1 *
        (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1))) 0 := rfl
  rw [h, hu0 R p, hv1 R p, hu1 R p, hv0 R p]
  linear_combination (-R ^ 2 * Real.sin p.1 * Real.cos p.1) * Real.cos_sq_add_sin_sq p.2

private lemma J_sq (R : ℝ) (p : ℝ × ℝ) :
    ‖(WithLp.toLp 2 (crossProduct
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0)))
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1)))) :
      EuclideanSpace ℝ (Fin 3))‖ ^ 2 = (R ^ 2 * Real.cos p.1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [cross0 R p, cross1 R p, cross2 R p]
  have hphi := Real.cos_sq_add_sin_sq p.1
  have hlam := Real.cos_sq_add_sin_sq p.2
  linear_combination (R ^ 4 * Real.cos p.1 ^ 2) * hphi +
    (R ^ 4 * Real.cos p.1 ^ 4) * hlam

private lemma J_eq (R : ℝ) (p : ℝ × ℝ) (hcos : 0 ≤ Real.cos p.1) :
    ‖(WithLp.toLp 2 (crossProduct
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0)))
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1)))) :
      EuclideanSpace ℝ (Fin 3))‖ = R ^ 2 * Real.cos p.1 := by
  have hsq := J_sq R p
  have hnn : 0 ≤ ‖(WithLp.toLp 2 (crossProduct
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0)))
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1)))) :
      EuclideanSpace ℝ (Fin 3))‖ := norm_nonneg _
  have hnn2 : 0 ≤ R ^ 2 * Real.cos p.1 := mul_nonneg (sq_nonneg R) hcos
  rcases (sq_eq_sq_iff_eq_or_eq_neg.1 hsq) with h | h
  · exact h
  · have : ‖(WithLp.toLp 2 (crossProduct
        (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
          R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0)))
        (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
          R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1)))) :
        EuclideanSpace ℝ (Fin 3))‖ = 0 := by linarith
    linarith

/-! ## C. Smoothness of the patch -/

open scoped ContDiff in
private lemma cf1 (R : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => R * Real.cos q.1 * Real.cos q.2) :=
  (contDiff_const.mul contDiff_fst.cos).mul contDiff_snd.cos

open scoped ContDiff in
private lemma cf2 (R : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => R * Real.cos q.1 * Real.sin q.2) :=
  (contDiff_const.mul contDiff_fst.cos).mul contDiff_snd.sin

open scoped ContDiff in
private lemma cf3 (R : ℝ) : ContDiff ℝ ∞ (fun q : ℝ × ℝ => R * Real.sin q.1) :=
  contDiff_const.mul contDiff_fst.sin

open scoped ContDiff in
private lemma cm (R : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => ![R * Real.cos q.1 * Real.cos q.2,
      R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) := by
  apply contDiff_pi'
  intro i
  fin_cases i
  · simpa using cf1 R
  · simpa using cf2 R
  · simpa using cf3 R

open scoped ContDiff in
private lemma cP (R : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
      R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) :=
  ContDiff.continuousLinearMap_comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
    (cm R)

/-! ## D. Compactness, integrability, areas and the bijection -/

private lemma hDcompact (φ₁ φ₂ lam₁ lam₂ : ℝ) :
    IsCompact (Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂) :=
  isCompact_Icc.prod isCompact_Icc

private lemma mem_Ioo_of_mem_D (φ₁ φ₂ lam₁ lam₂ : ℝ) (hφ₁ : -Real.pi / 2 < φ₁)
    (hφ₂ : φ₂ < Real.pi / 2) (p : ℝ × ℝ)
    (hp : p ∈ Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂) :
    p.1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  obtain ⟨⟨hp1lo, hp1hi⟩, _⟩ := hp
  refine ⟨?_, lt_of_le_of_lt hp1hi hφ₂⟩
  have := lt_of_lt_of_le hφ₁ hp1lo
  linarith

private lemma J_pos (R φ₁ φ₂ lam₁ lam₂ : ℝ) (hR : 0 < R)
    (hφ₁ : -Real.pi / 2 < φ₁) (hφ₂ : φ₂ < Real.pi / 2) (p : ℝ × ℝ)
    (hp : p ∈ Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂) :
    ‖(WithLp.toLp 2 (crossProduct
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0)))
      (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
        R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1)))) :
      EuclideanSpace ℝ (Fin 3))‖ ≠ 0 := by
  have hcos : 0 < Real.cos p.1 :=
    Real.cos_pos_of_mem_Ioo (mem_Ioo_of_mem_D _ _ _ _ hφ₁ hφ₂ p hp)
  rw [J_eq R p hcos.le]
  exact ne_of_gt (mul_pos (pow_pos hR 2) hcos)

private lemma int_J (R φ₁ φ₂ lam₁ lam₂ : ℝ)
    (hφ₁ : -Real.pi / 2 < φ₁) (hφ₂ : φ₂ < Real.pi / 2) :
    IntegrableOn
      (fun p : ℝ × ℝ => ‖(WithLp.toLp 2 (crossProduct
        (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
          R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0)))
        (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
          R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1)))) :
        EuclideanSpace ℝ (Fin 3))‖)
      (Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂) (volume.prod volume) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ => R ^ 2 * Real.cos p.1)
      (Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂) :=
    (continuous_const.mul (Real.continuous_cos.comp continuous_fst)).continuousOn
  have hg : IntegrableOn (fun p : ℝ × ℝ => R ^ 2 * Real.cos p.1)
      (Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂) (volume.prod volume) :=
    ContinuousOn.integrableOn_compact (hDcompact _ _ _ _) hcont
  apply hg.congr_fun _ (hDcompact _ _ _ _).measurableSet
  intro p hp
  have hcos : 0 ≤ Real.cos p.1 :=
    (Real.cos_pos_of_mem_Ioo (mem_Ioo_of_mem_D _ _ _ _ hφ₁ hφ₂ p hp)).le
  exact (J_eq R p hcos).symm

private lemma hlat (R φ₁ φ₂ : ℝ) (hφ : φ₁ < φ₂) :
    ∫ x in Set.Icc φ₁ φ₂, R ^ 2 * Real.cos x ∂volume
      = R ^ 2 * (Real.sin φ₂ - Real.sin φ₁) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hφ.le,
    intervalIntegral.integral_const_mul, integral_cos]

private lemma hlon (lam₁ lam₂ : ℝ) (hlam : lam₁ < lam₂) :
    ∫ _y in Set.Icc lam₁ lam₂, (1 : ℝ) ∂volume = lam₂ - lam₁ := by
  rw [setIntegral_const]
  simp only [smul_eq_mul, mul_one]
  rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hlam.le)]

private lemma areaS_eq (R φ₁ φ₂ lam₁ lam₂ : ℝ)
    (hφ₁ : -Real.pi / 2 < φ₁) (hφ : φ₁ < φ₂) (hφ₂ : φ₂ < Real.pi / 2)
    (hlam : lam₁ < lam₂) :
    (∫ p in Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂,
        ‖(WithLp.toLp 2 (crossProduct
          (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
            R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0)))
          (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
            R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1)))) :
          EuclideanSpace ℝ (Fin 3))‖ ∂(volume.prod volume))
      = R ^ 2 * (lam₂ - lam₁) * (Real.sin φ₂ - Real.sin φ₁) := by
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ => ‖(WithLp.toLp 2 (crossProduct
        (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
          R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0)))
        (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
          R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1)))) :
        EuclideanSpace ℝ (Fin 3))‖)
      (fun z : ℝ × ℝ => (R ^ 2 * Real.cos z.1) * 1)
      (Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂) := by
    intro p hp
    have hcos : 0 ≤ Real.cos p.1 :=
      (Real.cos_pos_of_mem_Ioo (mem_Ioo_of_mem_D _ _ _ _ hφ₁ hφ₂ p hp)).le
    calc (fun p : ℝ × ℝ => ‖(WithLp.toLp 2 (crossProduct
          (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
            R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (1, 0)))
          (WithLp.ofLp (fderiv ℝ (fun q : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos q.1 * Real.cos q.2,
            R * Real.cos q.1 * Real.sin q.2, R * Real.sin q.1]) p (0, 1)))) :
          EuclideanSpace ℝ (Fin 3))‖) p
        = R ^ 2 * Real.cos p.1 := J_eq R p hcos
      _ = (R ^ 2 * Real.cos p.1) * 1 := (mul_one _).symm
  rw [setIntegral_congr_fun (hDcompact _ _ _ _).measurableSet hcongr]
  have hprod := setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun x : ℝ => R ^ 2 * Real.cos x)
    (fun _ : ℝ => (1 : ℝ)) (Set.Icc φ₁ φ₂) (Set.Icc lam₁ lam₂)
  rw [hlat R φ₁ φ₂ hφ, hlon lam₁ lam₂ hlam] at hprod
  rw [hprod]
  ring

private lemma areaQ_eq (R lam₀ φ₁ φ₂ lam₁ lam₂ : ℝ) (hR : 0 < R)
    (hφ₁ : -Real.pi / 2 < φ₁) (hφ : φ₁ < φ₂) (hφ₂ : φ₂ < Real.pi / 2)
    (hlam : lam₁ < lam₂) :
    volume.real (Set.Icc (R * (lam₁ - lam₀)) (R * (lam₂ - lam₀)) ×ˢ
        Set.Icc (R * Real.sin φ₁) (R * Real.sin φ₂))
      = R ^ 2 * (lam₂ - lam₁) * (Real.sin φ₂ - Real.sin φ₁) := by
  have hsin : Real.sin φ₁ < Real.sin φ₂ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hφ₁]) hφ₂.le hφ
  have hA : R * (lam₁ - lam₀) ≤ R * (lam₂ - lam₀) :=
    mul_le_mul_of_nonneg_left (by linarith [hlam]) hR.le
  have hC : R * Real.sin φ₁ ≤ R * Real.sin φ₂ :=
    mul_le_mul_of_nonneg_left hsin.le hR.le
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
    Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.2 hA), ENNReal.toReal_ofReal (sub_nonneg.2 hC)]
  ring

private lemma area_pos (R φ₁ φ₂ lam₁ lam₂ : ℝ) (hR : 0 < R)
    (hφ₁ : -Real.pi / 2 < φ₁) (hφ : φ₁ < φ₂) (hφ₂ : φ₂ < Real.pi / 2)
    (hlam : lam₁ < lam₂) :
    0 < R ^ 2 * (lam₂ - lam₁) * (Real.sin φ₂ - Real.sin φ₁) :=
  mul_pos (mul_pos (pow_pos hR 2) (sub_pos.2 hlam))
    (sub_pos.2 (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hφ₁]) hφ₂.le hφ))

open scoped Classical in
/-- `Finv` sends a patch point to `L` of a chosen parameter preimage in `D`, with a default value
off the patch. Under the hypotheses of `Finv_eq` the preimage is unique. -/
private noncomputable def Finv (R lam₀ φ₁ φ₂ lam₁ lam₂ : ℝ) :
    EuclideanSpace ℝ (Fin 3) → ℝ × ℝ :=
  fun s => if h : ∃ p ∈ (Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂),
      (fun p : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos p.1 * Real.cos p.2,
        R * Real.cos p.1 * Real.sin p.2, R * Real.sin p.1]) p = s
    then (fun p : ℝ × ℝ => (R * (p.2 - lam₀), R * Real.sin p.1)) (Classical.choose h)
    else (R * (lam₁ - lam₀), R * Real.sin φ₁)

private lemma Finv_eq (R c lam₀ φ₁ φ₂ lam₁ lam₂ : ℝ) (hR : 0 < R)
    (hφ₁ : -Real.pi / 2 < φ₁) (hφ : φ₁ < φ₂) (hφ₂ : φ₂ < Real.pi / 2)
    (hlam₁ : c < lam₁) (hlam : lam₁ < lam₂) (hlam₂ : lam₂ < c + 2 * Real.pi)
    (p : ℝ × ℝ) (hp : p ∈ Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂) :
    Finv R lam₀ φ₁ φ₂ lam₁ lam₂
        ((fun p : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos p.1 * Real.cos p.2,
          R * Real.cos p.1 * Real.sin p.2, R * Real.sin p.1]) p)
      = (R * (p.2 - lam₀), R * Real.sin p.1) := by
  have key : ∀ h : (∃ q ∈ (Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂),
        (fun p : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos p.1 * Real.cos p.2,
          R * Real.cos p.1 * Real.sin p.2, R * Real.sin p.1]) q =
        (fun p : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos p.1 * Real.cos p.2,
          R * Real.cos p.1 * Real.sin p.2, R * Real.sin p.1]) p),
      (fun p : ℝ × ℝ => (R * (p.2 - lam₀), R * Real.sin p.1)) (Classical.choose h)
        = (R * (p.2 - lam₀), R * Real.sin p.1) := by
    intro h
    obtain ⟨hqD, hqP⟩ := Classical.choose_spec h
    have hqeq : Classical.choose h = p :=
      injOn_P R c φ₁ φ₂ lam₁ lam₂ hR hφ₁ hφ hφ₂ hlam₁ hlam hlam₂ hqD hp hqP
    rw [hqeq]
  simp only [Finv, dite_eq_left (⟨p, hp, rfl⟩ : ∃ q ∈ (Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂),
    (fun p : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos p.1 * Real.cos p.2,
      R * Real.cos p.1 * Real.sin p.2, R * Real.sin p.1]) q =
    (fun p : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos p.1 * Real.cos p.2,
      R * Real.cos p.1 * Real.sin p.2, R * Real.sin p.1]) p)]
  exact key _

private lemma bijOn_F (R c lam₀ φ₁ φ₂ lam₁ lam₂ : ℝ) (hR : 0 < R)
    (hφ₁ : -Real.pi / 2 < φ₁) (hφ : φ₁ < φ₂) (hφ₂ : φ₂ < Real.pi / 2)
    (hlam₁ : c < lam₁) (hlam : lam₁ < lam₂) (hlam₂ : lam₂ < c + 2 * Real.pi) :
    Set.BijOn (Finv R lam₀ φ₁ φ₂ lam₁ lam₂)
      ((fun p : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos p.1 * Real.cos p.2,
        R * Real.cos p.1 * Real.sin p.2, R * Real.sin p.1]) ''
        (Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂))
      (Set.Icc (R * (lam₁ - lam₀)) (R * (lam₂ - lam₀)) ×ˢ
        Set.Icc (R * Real.sin φ₁) (R * Real.sin φ₂)) := by
  have hRne : R ≠ 0 := ne_of_gt hR
  have hmaps : Set.MapsTo (Finv R lam₀ φ₁ φ₂ lam₁ lam₂)
      ((fun p : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos p.1 * Real.cos p.2,
        R * Real.cos p.1 * Real.sin p.2, R * Real.sin p.1]) ''
        (Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂))
      (Set.Icc (R * (lam₁ - lam₀)) (R * (lam₂ - lam₀)) ×ˢ
        Set.Icc (R * Real.sin φ₁) (R * Real.sin φ₂)) := by
    intro s hs
    obtain ⟨p, hpD, rfl⟩ := hs
    rw [Finv_eq R c lam₀ φ₁ φ₂ lam₁ lam₂ hR hφ₁ hφ hφ₂ hlam₁ hlam hlam₂ _ hpD]
    obtain ⟨⟨hp1lo, hp1hi⟩, ⟨hp2lo, hp2hi⟩⟩ := hpD
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact mul_le_mul_of_nonneg_left (by linarith [hp2lo]) hR.le
    · exact mul_le_mul_of_nonneg_left (by linarith [hp2hi]) hR.le
    · exact mul_le_mul_of_nonneg_left
        (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hφ₁])
          (by linarith [hφ₂, hp1hi]) hp1lo) hR.le
    · exact mul_le_mul_of_nonneg_left
        (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hφ₁, hp1lo])
          (by linarith [hφ₂]) hp1hi) hR.le
  have hinjF : Set.InjOn (Finv R lam₀ φ₁ φ₂ lam₁ lam₂)
      ((fun p : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos p.1 * Real.cos p.2,
        R * Real.cos p.1 * Real.sin p.2, R * Real.sin p.1]) ''
        (Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂)) := by
    intro s1 hs1 s2 hs2 hF
    obtain ⟨p1, hp1, rfl⟩ := hs1
    obtain ⟨p2, hp2, rfl⟩ := hs2
    rw [Finv_eq R c lam₀ φ₁ φ₂ lam₁ lam₂ hR hφ₁ hφ hφ₂ hlam₁ hlam hlam₂ _ hp1,
      Finv_eq R c lam₀ φ₁ φ₂ lam₁ lam₂ hR hφ₁ hφ hφ₂ hlam₁ hlam hlam₂ _ hp2] at hF
    rw [Prod.mk.injEq] at hF
    obtain ⟨hlam', hsin'⟩ := hF
    have h2 : p1.2 = p2.2 := by
      have h := mul_left_cancel₀ hRne hlam'
      linarith [h]
    have hsin : Real.sin p1.1 = Real.sin p2.1 := mul_left_cancel₀ hRne hsin'
    have h1 : p1.1 = p2.1 := Real.injOn_sin
      (Set.Ioo_subset_Icc_self (mem_Ioo_of_mem_D _ _ _ _ hφ₁ hφ₂ _ hp1))
      (Set.Ioo_subset_Icc_self (mem_Ioo_of_mem_D _ _ _ _ hφ₁ hφ₂ _ hp2)) hsin
    have hp : p1 = p2 := Prod.ext h1 h2
    rw [hp]
  have hsurj : Set.SurjOn (Finv R lam₀ φ₁ φ₂ lam₁ lam₂)
      ((fun p : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos p.1 * Real.cos p.2,
        R * Real.cos p.1 * Real.sin p.2, R * Real.sin p.1]) ''
        (Set.Icc φ₁ φ₂ ×ˢ Set.Icc lam₁ lam₂))
      (Set.Icc (R * (lam₁ - lam₀)) (R * (lam₂ - lam₀)) ×ˢ
        Set.Icc (R * Real.sin φ₁) (R * Real.sin φ₂)) := by
    intro q hq
    obtain ⟨⟨hq1lo, hq1hi⟩, ⟨hq2lo, hq2hi⟩⟩ := hq
    have hlamlo : lam₁ ≤ q.1 / R + lam₀ := by
      have hmem : lam₁ - lam₀ ≤ q.1 / R :=
        (le_div_iff₀ hR).mpr (by linarith [hq1lo])
      linarith [hmem]
    have hlamhi : q.1 / R + lam₀ ≤ lam₂ := by
      have hmem : q.1 / R ≤ lam₂ - lam₀ :=
        (div_le_iff₀ hR).mpr (by linarith [hq1hi])
      linarith [hmem]
    have hsinlo : Real.sin φ₁ ≤ q.2 / R :=
      (le_div_iff₀ hR).mpr (by linarith [hq2lo])
    have hsinhi : q.2 / R ≤ Real.sin φ₂ :=
      (div_le_iff₀ hR).mpr (by linarith [hq2hi])
    obtain ⟨φ, hφmem, hφeq⟩ :=
      intermediate_value_Icc hφ.le Real.continuous_sin.continuousOn
        ⟨hsinlo, hsinhi⟩
    have hRq1 : R * (q.1 / R + lam₀ - lam₀) = q.1 := by
      have : q.1 / R + lam₀ - lam₀ = q.1 / R := by ring
      rw [this]
      field_simp
    have hRq2 : R * Real.sin φ = q.2 := by
      rw [hφeq]
      field_simp
    refine ⟨(fun p : ℝ × ℝ => WithLp.toLp 2 ![R * Real.cos p.1 * Real.cos p.2,
      R * Real.cos p.1 * Real.sin p.2, R * Real.sin p.1]) (φ, q.1 / R + lam₀), ?_, ?_⟩
    · exact ⟨(φ, q.1 / R + lam₀), ⟨hφmem, ⟨hlamlo, hlamhi⟩⟩, rfl⟩
    · rw [Finv_eq R c lam₀ φ₁ φ₂ lam₁ lam₂ hR hφ₁ hφ hφ₂ hlam₁ hlam hlam₂ _
        ⟨hφmem, ⟨hlamlo, hlamhi⟩⟩]
      change (R * (q.1 / R + lam₀ - lam₀), R * Real.sin φ) = q
      rw [hRq1, hRq2]
  exact ⟨hmaps, hinjF, hsurj⟩

open scoped ContDiff in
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
public theorem lambert_cylindrical_equal_area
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
      0 < R ^ 2 * (lam₂ - lam₁) * (Real.sin φ₂ - Real.sin φ₁) := by
  refine ⟨hDcompact φ₁ φ₂ lam₁ lam₂, cP R,
    injOn_P R c φ₁ φ₂ lam₁ lam₂ hR hφ₁ hφ hφ₂ hlam₁ hlam hlam₂,
    fun p hp => J_pos R φ₁ φ₂ lam₁ lam₂ hR hφ₁ hφ₂ p hp,
    int_J R φ₁ φ₂ lam₁ lam₂ hφ₁ hφ₂,
    ⟨Finv R lam₀ φ₁ φ₂ lam₁ lam₂,
      fun p hp => Finv_eq R c lam₀ φ₁ φ₂ lam₁ lam₂ hR hφ₁ hφ hφ₂ hlam₁ hlam hlam₂ p hp,
      bijOn_F R c lam₀ φ₁ φ₂ lam₁ lam₂ hR hφ₁ hφ hφ₂ hlam₁ hlam hlam₂⟩,
    (areaS_eq R φ₁ φ₂ lam₁ lam₂ hφ₁ hφ hφ₂ hlam).trans
      (areaQ_eq R lam₀ φ₁ φ₂ lam₁ lam₂ hR hφ₁ hφ hφ₂ hlam).symm,
    areaQ_eq R lam₀ φ₁ φ₂ lam₁ lam₂ hR hφ₁ hφ hφ₂ hlam,
    area_pos R φ₁ φ₂ lam₁ lam₂ hR hφ₁ hφ hφ₂ hlam⟩

end PhyslibExt.EarthScience
