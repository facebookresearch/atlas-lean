/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibAlpha.ClassicalMechanics.OrbitalMechanics.Hohmann.Optimality.EndpointOptimality
import Mathlib.Tactic.LinearCombination

/-!
# Minimum of the normalized two-impulse cost

The Hohmann departure velocity uniquely minimizes the sum of the two impulse magnitudes.

## i. Overview

Use the inner circular speed as the velocity unit and let `R > 1` be the outer radius
divided by the inner radius. The velocity just after the first impulse has radial
component `x` and signed transverse component `y`. In the notation of Xie, Zhang and Xu,
`R = r̄_f`, `x = x₀` and `y = 1 + y₀`. The square of the radial velocity at arrival
is their `x_f²`. Its nonnegativity is the only constraint on the two real variables.

Physlib uses the reciprocal radius ratio. We show that a pair is feasible exactly
when it is the departure velocity of some conserving endpoint data, and that these
data have the same cost for either sign of the radial arrival velocity. The comparison
concerns numerical endpoint velocities. It makes no assertion about the existence
of a trajectory joining arbitrary feasible endpoints.

## ii. Key results

- `feasible_iff_endpoint` identifies the full domain, including retrograde velocities.
- `minimum_two_impulse` gives the attained lower bound and characterizes equality.

## iii. Table of contents

- A. The normalized endpoint problem
- B. Correspondence with Physlib
- C. The attained global minimum

## iv. References

- [L. Xie, Y. Zhang and J. Xu, *Hohmann Transfer via Constrained Optimization*
  (arXiv:1712.01512v1, §II, pp. 3–9, (2)–(7), Theorem II.1 and (23)–(24))][xie2018hohmann]
- Physlib, revision `7d983883c51c3b2519026b9fff4a1d9d6bc44ad2`, namespace
  `ClassicalMechanics.HohmannOptimality`, modules `Shape` and `EndpointOptimality`.
  The comparison uses `endpoint_total_lower_bound`, `hohmannEndpoints_cost`
  and `endpoint_equality_characterization`.
-/

namespace PhyslibExt.Mechanics.NormalizedTwoImpulse

open ClassicalMechanics.HohmannOptimality

noncomputable section

/-! ## A. The normalized endpoint problem -/

/-- For an outer-to-inner radius ratio `R > 1`, the prograde transverse departure speed
of the Hohmann transfer in units of the inner circular speed. This is `1 + y₀` for the
positive branch of the signed velocity.

Source: [L. Xie, Y. Zhang and J. Xu, *Hohmann Transfer via Constrained Optimization*
(arXiv:1712.01512v1, §II, p. 7, (23))][xie2018hohmann]. -/
@[expose] public def hohmannSpeed (R : ℝ) : ℝ :=
  Real.sqrt (2 * R / (1 + R))

/-- The candidate squared radial velocity at the outer radius, in inner circular speed
units squared. For `R > 1`, the pair of real departure components `x` (radial) and `y`
(signed transverse) is feasible precisely when this quantity is nonnegative.

Source: [L. Xie, Y. Zhang and J. Xu, *Hohmann Transfer via Constrained Optimization*
(arXiv:1712.01512v1, §II, pp. 3–4, (2)–(6))][xie2018hohmann], with `y = 1 + y₀`. -/
@[expose] public def arrivalRadialSq (R x y : ℝ) : ℝ :=
  x ^ 2 + (1 - (1 / R) ^ 2) * y ^ 2 - 2 * (1 - 1 / R)

/-- Sum of the normalized impulse magnitudes for `R > 1` and `0 ≤ arrivalRadialSq R x y`.
The signed transverse velocity after the first impulse is `y`, so its change is `y - 1`.
The second impulse brings the transverse velocity from `y / R` to `√(1 / R)`.

Source: [L. Xie, Y. Zhang and J. Xu, *Hohmann Transfer via Constrained Optimization*
(arXiv:1712.01512v1, §II, pp. 3–5, (2)–(7))][xie2018hohmann]. -/
@[expose] public def cost (R x y : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + (y - 1) ^ 2) +
    Real.sqrt (arrivalRadialSq R x y + (Real.sqrt (1 / R) - y / R) ^ 2)

/-- The sum of the two prograde Hohmann impulses for `R > 1`, in inner circular speed units.

Source: [L. Xie, Y. Zhang and J. Xu, *Hohmann Transfer via Constrained Optimization*
(arXiv:1712.01512v1, §II, p. 7, (23)–(24))][xie2018hohmann]. -/
@[expose] public def minimumCost (R : ℝ) : ℝ :=
  hohmannSpeed R - 1 + Real.sqrt (1 / R) - hohmannSpeed R / R

/-! ## B. Correspondence with Physlib -/

variable {R : ℝ}

/-- Physlib records the inner radius divided by the outer one. The assumption `1 < R`
makes its reciprocal ratio strictly between zero and one. -/
@[expose] public def shape (hR : 1 < R) : Shape where
  alpha := 1 / R
  alpha_pos := one_div_pos.mpr (zero_lt_one.trans hR)
  alpha_lt_one := (div_lt_iff₀ (zero_lt_one.trans hR)).mpr (by simpa using hR)

/-- With unit inner radius, the Hohmann angular momentum equals the transverse speed. -/
public lemma hohmannSpeed_eq (hR : 1 < R) : hohmannSpeed R = (shape hR).hH := by
  have hpos := zero_lt_one.trans hR
  change Real.sqrt (2 * R / (1 + R)) = Real.sqrt (2 / (1 + 1 / R))
  apply congrArg Real.sqrt
  field_simp
  ring

/-- The explicit minimum for `R > 1` is Physlib's normalized Hohmann cost. -/
public lemma minimumCost_eq (hR : 1 < R) : minimumCost R = (shape hR).costH := by
  rw [minimumCost, Shape.costH, Shape.burnH₁, Shape.burnH₂, ← hohmannSpeed_eq hR]
  dsimp [Shape.circularOuter, shape]
  rw [div_mul_eq_mul_div₀, one_mul, add_sub_assoc]

private lemma energy_iff (R x y v : ℝ) :
    x ^ 2 + y ^ 2 - 2 = v ^ 2 + (1 / R * y) ^ 2 - 2 * (1 / R) ↔
      arrivalRadialSq R x y = v ^ 2 := by
  unfold arrivalRadialSq
  constructor <;> intro he <;> linear_combination he

/-- Energy and signed angular momentum determine the square of the arrival radial
velocity for every pair of conserving endpoints at radius ratio `R > 1`. -/
public lemma arrivalRadialSq_eq (hR : 1 < R) (z : EndpointData (shape hR)) :
    arrivalRadialSq R z.radial₁ z.tangent₁ = z.radial₂ ^ 2 := by
  have he := z.energy
  rw [z.angular] at he
  exact (energy_iff R z.radial₁ z.tangent₁ z.radial₂).mp he

/-- For `R > 1`, a real departure velocity extends to conserving endpoint data exactly
when the computed radial square is nonnegative. The transverse component may be negative.
For existence we choose the nonnegative radial square root, allowing zero. -/
public lemma feasible_iff_endpoint (hR : 1 < R) (x y : ℝ) :
    0 ≤ arrivalRadialSq R x y ↔
      ∃ z : EndpointData (shape hR), z.radial₁ = x ∧ z.tangent₁ = y := by
  constructor
  · intro hw
    refine ⟨⟨x, y, Real.sqrt (arrivalRadialSq R x y), 1 / R * y, rfl, ?_⟩, rfl, rfl⟩
    exact (energy_iff R x y _).mpr (Real.sq_sqrt hw).symm
  · rintro ⟨z, rfl, rfl⟩
    rw [arrivalRadialSq_eq hR z]
    exact sq_nonneg _

/-- For `R > 1`, either sign of the radial arrival component gives the same cost as
the objective in the departure variables. Both impulses use the inner circular speed unit. -/
public lemma cost_eq_endpoint (hR : 1 < R) (z : EndpointData (shape hR)) :
    cost R z.radial₁ z.tangent₁ = z.cost := by
  rw [cost, arrivalRadialSq_eq hR z, EndpointData.cost, EndpointData.impulse₁,
    EndpointData.impulse₂, z.angular]
  dsimp [Shape.circularOuter, shape]
  rw [div_mul_eq_mul_div₀, one_mul, sub_sq_comm (Real.sqrt (1 / R)) (z.tangent₁ / R)]

/-! ## C. The attained global minimum -/

/-- **Normalized two-impulse minimum.** For outer-to-inner radius ratio `R > 1`,
the Hohmann departure pair `(0, hohmannSpeed R)` lies on the boundary of the feasible
set and attains `minimumCost R`. Among all real radial and signed transverse departure
components `x, y` satisfying only `0 ≤ arrivalRadialSq R x y`, equality holds exactly
at this pair. The result concerns endpoint data and makes no claim of trajectory existence.

Source: [L. Xie, Y. Zhang and J. Xu, *Hohmann Transfer via Constrained Optimization*
(arXiv:1712.01512v1, §II, pp. 3–9, (2)–(7), Theorem II.1 and (23)–(24))][xie2018hohmann].
The bridge to Physlib's endpoint comparison and the equality criterion in these variables
are derived here. -/
public theorem minimum_two_impulse (hR : 1 < R) :
    arrivalRadialSq R 0 (hohmannSpeed R) = 0 ∧
    cost R 0 (hohmannSpeed R) = minimumCost R ∧
    ∀ x y : ℝ, 0 ≤ arrivalRadialSq R x y →
      minimumCost R ≤ cost R x y ∧
        (cost R x y = minimumCost R ↔ x = 0 ∧ y = hohmannSpeed R) := by
  have hw : arrivalRadialSq R 0 (hohmannSpeed R) = 0 := by
    rw [hohmannSpeed_eq hR]
    simpa [hohmannEndpoints] using arrivalRadialSq_eq hR (hohmannEndpoints (shape hR))
  have hatt : cost R 0 (hohmannSpeed R) = minimumCost R := by
    rw [hohmannSpeed_eq hR, minimumCost_eq hR]
    exact (cost_eq_endpoint hR (hohmannEndpoints (shape hR))).trans
      (hohmannEndpoints_cost (shape hR))
  refine ⟨hw, hatt, ?_⟩
  intro x y hxy
  obtain ⟨z, rfl, rfl⟩ := (feasible_iff_endpoint hR x y).mp hxy
  refine ⟨?_, ?_, ?_⟩
  · rw [minimumCost_eq hR, cost_eq_endpoint hR z]
    exact endpoint_total_lower_bound (shape hR) z
  · intro he
    rw [minimumCost_eq hR, cost_eq_endpoint hR z] at he
    have hz := endpoint_equality_characterization (shape hR) z he
    exact ⟨hz.2.2.1, hz.1.trans (hohmannSpeed_eq hR).symm⟩
  · rintro ⟨hx, hy⟩
    rw [hx, hy]
    exact hatt

end

end PhyslibExt.Mechanics.NormalizedTwoImpulse
