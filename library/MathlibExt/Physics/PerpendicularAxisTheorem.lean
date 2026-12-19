/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perpendicular-axis theorem for a plane lamina

The moments of inertia of a finite positive Borel measure on Euclidean three-space with
integrable squared norm satisfy a nonnegative residual identity and a characterization of
concentration on the plane with third coordinate zero.

## Main results

* `MathlibExt.Physics.perpendicularAxis_momentsOfInertia`, declared in the module
  `MathlibExt.Physics.PerpendicularAxisTheorem`, proves the residual identity, its nonnegativity,
  and the equivalence between equality of moments and concentration on the plane.

## References

R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume I,
New Millennium Edition (Basic Books, 2010), Section 19-3,
https://www.feynmanlectures.caltech.edu/I_19.html; D. Tong, *Dynamics and Relativity*,
University of Cambridge, Section 5.4.2 ("A Disc"),
https://davidtong.org/pdfs/teaching/dynamics-and-relativity/dynrel.pdf.
-/

public section

namespace MathlibExt.Physics

open MeasureTheory

/-- Let `μ` be a finite positive Borel measure on Euclidean three-space with finite second
moment, expressed by integrability of `r ↦ ‖r‖ ^ 2`. Coordinates `0`, `1`, and `2` are `x`, `y`,
and `z`. Define `Iₓ = ∫ (y² + z²) dμ`, `Iᵧ = ∫ (x² + z²) dμ`, and `I_z = ∫ (x² + y²) dμ`.
Then `Iₓ + Iᵧ - I_z = 2 * ∫ z² dμ ≥ 0`, and `I_z = Iₓ + Iᵧ` if and only if `μ` is concentrated
on the plane `z = 0`, meaning `μ {r | r 2 ≠ 0} = 0`. In particular, a plane lamina satisfies
the perpendicular-axis theorem.

The following references provide the planar implication. They do not prove the general
finite-measure residual identity or its converse stated here.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume I,
New Millennium Edition (Basic Books, 2010), Section 19-3,
https://www.feynmanlectures.caltech.edu/I_19.html; D. Tong, *Dynamics and Relativity*,
University of Cambridge, Section 5.4.2 ("A Disc"),
https://davidtong.org/pdfs/teaching/dynamics-and-relativity/dynrel.pdf. -/
public theorem perpendicularAxis_momentsOfInertia
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) [IsFiniteMeasure μ]
    (hsecond : Integrable (fun r : EuclideanSpace ℝ (Fin 3) => ‖r‖ ^ 2) μ) :
    let Iₓ : ℝ := ∫ r, (r 1) ^ 2 + (r 2) ^ 2 ∂μ
    let Iᵧ : ℝ := ∫ r, (r 0) ^ 2 + (r 2) ^ 2 ∂μ
    let I_z : ℝ := ∫ r, (r 0) ^ 2 + (r 1) ^ 2 ∂μ
    Iₓ + Iᵧ - I_z = 2 * ∫ r, (r 2) ^ 2 ∂μ ∧
    0 ≤ Iₓ + Iᵧ - I_z ∧
    (I_z = Iₓ + Iᵧ ↔ μ {r | r 2 ≠ 0} = 0)
    := by
  have hint (i : Fin 3) : Integrable (fun r : EuclideanSpace ℝ (Fin 3) => (r i) ^ 2) μ := by
    refine hsecond.mono' ((EuclideanSpace.proj i).continuous.pow 2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun r => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg (r i)) (PiLp.norm_apply_le r i) 2
  dsimp only
  have hresidual :
      (∫ r, (r 1) ^ 2 + (r 2) ^ 2 ∂μ) + (∫ r, (r 0) ^ 2 + (r 2) ^ 2 ∂μ) -
        (∫ r, (r 0) ^ 2 + (r 1) ^ 2 ∂μ) = 2 * ∫ r, (r 2) ^ 2 ∂μ := by
    rw [integral_add (hint 1) (hint 2), integral_add (hint 0) (hint 2),
      integral_add (hint 0) (hint 1)]
    ring
  refine ⟨hresidual, ?_, ?_⟩
  · rw [hresidual]
    exact mul_nonneg (by norm_num) (integral_nonneg fun r => sq_nonneg (r 2))
  · have hzero : (∫ r, (r 2) ^ 2 ∂μ) = 0 ↔ μ {r | r 2 ≠ 0} = 0 := by
      rw [integral_eq_zero_iff_of_nonneg
        (fun r : EuclideanSpace ℝ (Fin 3) => sq_nonneg (r 2)) (hint 2)]
      simp only [Filter.EventuallyEq, Pi.zero_apply, sq_eq_zero_iff, ae_iff]
    constructor
    · intro h
      apply hzero.mp
      linarith [hresidual]
    · intro h
      have hz := hzero.mpr h
      linarith [hresidual]

end MathlibExt.Physics
