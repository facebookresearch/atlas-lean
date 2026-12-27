/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Area enclosed by a Jordan curve as a line integral

The area of the region bounded by a regular piecewise `C¹` simple closed plane curve, traversed
with the region on its left, is the integral of `x dy` along the curve, and equally the integral
of `-y dx` and the half-sum of the two.

The plane is `ℂ`, as it is for this repository's Jordan curve theorem
(`MathlibExt.Topology.Geometric.JordanSchoenfliesWanted.jordan_curve_separation`), with the real
and imaginary parts for the two coordinates and `MeasureTheory.volume` for area.

Sources: T. Shifrin, *Differential Geometry: A First Course in Curves and Surfaces*, lecture
notes, University of Georgia, version of April 2021, Appendix, §2, Theorem 2.6 (Green's theorem
for a boundary curve "oriented counterclockwise (i.e., so that the region is to its 'left')"),
p. 117, and Exercises A.2, problem 5, p. 118, which poses the three area identities; D. Adams,
*MTH 255
Notes*, §13.4.1, whose corollary after Example 1, p. 2, states them for "a positively oriented,
piecewise-smooth, simple closed curve".
-/

@[expose] public section

namespace WantedExt.Geometry.EnclosedAreaLineIntegralWanted

open MeasureTheory Set

/-- **A positively oriented regular piecewise `C¹` Jordan curve and the region it bounds.**
On `[a, b]`, with `a < b`, the curve `γ` is continuous, closed (`γ a = γ b`) and injective on
`[a, b)`, and the parameters `T 0 = a < T 1 < ⋯ < T m = b` cut it into `m` pieces on each of
which `γ` has a continuous nowhere-zero derivative within that piece, one-sided at its two ends.
Each piece carries its own derivative `g`, so that the one-sided derivatives at a parameter
where two pieces meet may differ and the curve may turn a corner there; `γ'` is that derivative
off the `T i`, which is all the integrals and the orientation condition use. The set `Ω` is the
bounded component of the complement of the curve, in the form the Jordan curve theorem gives
it: open, connected and bounded, disjoint from the curve, with the curve as its frontier. The
curve is positively oriented, that is, traversed with
`Ω` on its left: at every parameter interior to a piece, the points just off the curve in the
direction `Complex.I * γ' t`, which turns the velocity a quarter turn counterclockwise and so
has coordinates `(-γ₂' t, γ₁' t)`, lie in `Ω`.

Source: introduced here, for the hypotheses of the page on the area enclosed by a Jordan curve
as a line integral. T. Shifrin, *Differential
Geometry*, version of April 2021, Appendix, §2, Theorem 2.6, p. 117, takes a boundary curve
"oriented counterclockwise (i.e., so that the region is to its 'left')", and D. Adams, *MTH 255
Notes*, §13.4.1, p. 1, "a positively oriented, piecewise-smooth, simple closed curve". The
quarter-turn condition, the partition with its one-sided derivatives and the bounded component
appear in neither. -/
def IsPositivelyOrientedJordan (a b : ℝ) (m : ℕ) (T : ℕ → ℝ) (γ γ' : ℝ → ℂ) (Ω : Set ℂ) : Prop :=
  a < b ∧ 0 < m ∧ T 0 = a ∧ T m = b ∧ (∀ i < m, T i < T (i + 1)) ∧
    ContinuousOn γ (Icc a b) ∧ γ a = γ b ∧ InjOn γ (Ico a b) ∧
    (∀ i < m, ∃ g : ℝ → ℂ, ContinuousOn g (Icc (T i) (T (i + 1))) ∧
      (∀ t ∈ Icc (T i) (T (i + 1)),
        HasDerivWithinAt γ (g t) (Icc (T i) (T (i + 1))) t ∧ g t ≠ 0) ∧
      EqOn γ' g (Ioo (T i) (T (i + 1)))) ∧
    IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ Disjoint Ω (γ '' Icc a b) ∧
    frontier Ω = γ '' Icc a b ∧
    ∀ i < m, ∀ t ∈ Ioo (T i) (T (i + 1)), ∃ δ > 0,
      ∀ ε : ℝ, 0 < ε → ε < δ → γ t + (ε : ℂ) * (Complex.I * γ' t) ∈ Ω

/-- **Area enclosed by a Jordan curve as a line integral.** For a positively oriented regular
piecewise `C¹` Jordan curve on `[a, b]` bounding `Ω`, the area of `Ω`, its two-dimensional
Lebesgue measure, is

`∫ γ₁ γ₂' = -∫ γ₂ γ₁' = (1 / 2) ∫ (γ₁ γ₂' - γ₂ γ₁')`

over `[a, b]`, the three forms of `∮ x dy`, `-∮ y dx` and their half-sum. The integrands use
`γ'`, which `IsPositivelyOrientedJordan` ties to the derivative of `γ` off the finitely many
parameters `T i`, where the curve may turn a corner; those parameters do not affect an interval
integral.

Source: T. Shifrin, *Differential Geometry: A First Course in Curves and Surfaces*, lecture
notes, University of Georgia, version of April 2021, Appendix, Exercises A.2, problem 5, p. 118,
which asks for `area(R) = ∮ u dv = -∮ v du = (1/2) ∮ (-v du + u dv)` over the boundary of a
region, with Theorem 2.6, p. 117, for the orientation convention; D. Adams, *MTH 255 Notes*,
§13.4.1, the corollary after Example 1, p. 2, "Area(D) = ∮ x dy = -∮ y dx = (1/2) ∮ x dy - y dx"
for a positively oriented, piecewise-smooth, simple closed curve bounding `D`. Shifrin states
the identities for a region whose boundary curve has the region on its left, Adams for the
region bounded by a positively oriented, piecewise-smooth, simple closed curve. Neither spells
out the partition, the one-sided derivatives at its ends or the bounded component, which the
page supplies. -/
theorem_wanted area_eq_intervalIntegral_of_isPositivelyOrientedJordan
    (a b : ℝ) (m : ℕ) (T : ℕ → ℝ) (γ γ' : ℝ → ℂ) (Ω : Set ℂ)
    (h : IsPositivelyOrientedJordan a b m T γ γ' Ω) :
    (volume Ω).toReal = ∫ t in a..b, (γ t).re * (γ' t).im ∧
      (volume Ω).toReal = -∫ t in a..b, (γ t).im * (γ' t).re ∧
      (volume Ω).toReal =
        (1 / 2) * ∫ t in a..b, ((γ t).re * (γ' t).im - (γ t).im * (γ' t).re)

end WantedExt.Geometry.EnclosedAreaLineIntegralWanted
