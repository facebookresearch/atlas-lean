/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.HarmonicDecay
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Radial Neumann data on a circle

The choice of side specifies the domain of harmonicity and the side of approach to the
circle. It does not change the direction of differentiation. We prescribe the trace of
the derivative, without requiring a differentiable extension of the solution across the circle.
-/

@[expose] public section

open MathlibExt.Analysis.AMR22Problem3027Wanted (IsHarmonicOn)
open Real Set

namespace RadialNeumann

/-- The two domains bounded by a circle: the open disk and the exterior of the closed disk. -/
inductive Side where
  | interior
  | exterior

/-- A solution of the radial Neumann problem on the circle of radius `a > 0` centred at zero
has `2π`-periodic datum `h`. On the chosen side (`‖x‖ < a`, including the centre, or `a < ‖x‖`),
`u` is `C²` with `uₓₓ + uᵧᵧ = 0`. For positive radii on that side, differentiate
`u (r cos θ, r sin θ)` in increasing `r` at fixed `θ`, even in the exterior problem.
Our trace convention requires this derivative to extend jointly continuously in `(r, θ)`
to `r = a`, with value `h θ` there.

Source: [V. Ivrii, *Partial Differential Equations* (University of Toronto APM346, 7 June 2021,
§6.3.1, p. 219; §§6.4.1, 6.5.1, pp. 226–227, 230–232, (6.4.10)–(6.4.11), (6.5.1)–(6.5.2)
and the exterior data before (6.5.9)) (not read; unverified)][ivrii2021pde]. -/
def IsSolution (side : Side) (a : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) (h : ℝ → ℝ) : Prop :=
  let radii := match side with
    | .interior => Iio a
    | .exterior => Ioi a
  0 < a ∧ Function.Periodic h (2 * π) ∧ IsHarmonicOn {x | ‖x‖ ∈ radii} u ∧
    ∃ d : ℝ × ℝ → ℝ, ContinuousOn d (insert a (Ioi 0 ∩ radii) ×ˢ univ) ∧
      (∀ r ∈ Ioi 0 ∩ radii, ∀ θ : ℝ,
        HasDerivAt (fun s ↦ u !₂[s * cos θ, s * sin θ]) (d (r, θ)) r) ∧
      ∀ θ, d (a, θ) = h θ

/-- On either side of the circle, the radial Neumann datum of a solution is continuous. -/
theorem IsSolution.continuous_datum {side : Side} {a : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {h : ℝ → ℝ} (hu : IsSolution side a u h) : Continuous h := by
  obtain ⟨_, _, _, d, hd, _, hb⟩ := hu
  rw [← funext hb]
  exact hd.comp_continuous (continuous_const.prodMk continuous_id) fun θ ↦
    ⟨mem_insert _ _, mem_univ θ⟩

end RadialNeumann
