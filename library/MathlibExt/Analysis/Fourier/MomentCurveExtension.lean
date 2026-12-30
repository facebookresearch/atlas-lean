/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import MathlibExt.Geometry.Polytope.MomentCurve

/-!
# Fourier extension along the moment curve

`MomentCurve.extension` uses the positive Fourier character and integrates in the curve
parameter, not with respect to arc length. Both weighted norms integrate over all of `ℝⁿ`;
only the sharp norm divides the measure by the volume of the ball.
-/

public section

noncomputable section

open MathlibExt.Geometry.Polytope MeasureTheory
open scoped ENNReal

namespace MomentCurve

variable {n : ℕ}

/-- **Extension operator for the moment curve.** For `n ≥ 2`, an interval `J ⊆ [0,1]` and
an integrable complex function `g` on `[0,1]`, the value at `x ∈ ℝⁿ` is
`E_J g(x) = ∫_J g(t) exp(2πi (x₁t + x₂t² + ⋯ + xₙtⁿ)) dt`.
The input is a representative on `ℝ`. The same Lebesgue integral defines the operator in
any dimension and on any set `J`, with value zero when the integrand is not integrable on `J`.

Source: [J. Bourgain, C. Demeter and L. Guth, *Proof of the main conjecture in Vinogradov's
Mean Value Theorem for degrees higher than three*
(§1, pp. 1–2, definition of `e` and display after (1))][bourgain2016vinogradovv3]. -/
def extension (J : Set ℝ) (g : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ t in J, g t * (Real.fourierChar (inner ℝ x (momentCurve n t)) : ℂ)

lemma extension_apply (J : Set ℝ) (g : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    extension J g x = ∫ t in J, g t * (Real.fourierChar (inner ℝ x (momentCurve n t)) : ℂ) := by
  rfl

variable (c : EuclideanSpace ℝ (Fin n)) (R : Set.Ioi (0 : ℝ))

/-- **Ball weight for moment-curve decoupling.** For center `c ∈ ℝⁿ` and radius `R > 0`,
`w_B(x) = (1 + ‖x - c‖ / R)^(-100 n)` uses Euclidean distance and is defined on all of `ℝⁿ`.

Source: [J. Bourgain, C. Demeter and L. Guth, *Proof of the main conjecture in Vinogradov's
Mean Value Theorem for degrees higher than three*
(§1, p. 2, before (1))][bourgain2016vinogradovv3]. -/
def ballWeight (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (1 + dist x c / (R : ℝ)) ^ (100 * n))

lemma ballWeight_apply (x : EuclideanSpace ℝ (Fin n)) :
    ballWeight c R x = ENNReal.ofReal (1 / (1 + dist x c / (R : ℝ)) ^ (100 * n)) := by
  rfl

variable (p : Set.Ici (1 : ℝ)) (F : EuclideanSpace ℝ (Fin n) → ℂ)

/-- **Weighted norm for moment-curve decoupling.** For `B = B(c,R)` in `ℝⁿ` with `R > 0`
and `1 ≤ p < ∞`, take the `p`-th root of the integral of `|F|ᵖ` with respect to
`w_B(x) dx` on `ℝⁿ`, where `w_B` is `ballWeight` and `dx` is Lebesgue measure.
The value is `∞` if the integral diverges or if the complex function `F` is not almost
everywhere strongly measurable for this weighted measure.

Source: [J. Bourgain, C. Demeter and L. Guth, *Proof of the main conjecture in Vinogradov's
Mean Value Theorem for degrees higher than three*
(§1, p. 2, before (1))][bourgain2016vinogradovv3]. -/
def weightedLpNorm : ℝ≥0∞ :=
  eLpNorm F (ENNReal.ofReal p) (volume.withDensity (ballWeight c R))

lemma weightedLpNorm_eq :
    weightedLpNorm c R p F =
      eLpNorm F (ENNReal.ofReal p) (volume.withDensity (ballWeight c R)) := by
  rfl

/-- **Normalized weighted norm for moment-curve decoupling.** For the open Euclidean ball
`B = B(c,R)` in `ℝⁿ` with `R > 0` and `1 ≤ p < ∞`, the sharp norm is the `p`-th root of
the integral of `|F|ᵖ` over `ℝⁿ` for the measure `w_B(x) dx / |B|`. Here `w_B` is
`ballWeight` and `|B|` is the unweighted Lebesgue volume of `B`. The value is `∞` if the
integral diverges or if the complex function `F` is not almost everywhere strongly
measurable for this normalized weighted measure.

Source: [J. Bourgain, C. Demeter and L. Guth, *Proof of the main conjecture in Vinogradov's
Mean Value Theorem for degrees higher than three* (§§1–2, pp. 2–3)][bourgain2016vinogradovv3]. -/
def weightedLpNormSharp : ℝ≥0∞ :=
  eLpNorm F (ENNReal.ofReal p)
    ((volume (Metric.ball c R))⁻¹ • volume.withDensity (ballWeight c R))

lemma weightedLpNormSharp_eq :
    weightedLpNormSharp c R p F = eLpNorm F (ENNReal.ofReal p)
      ((volume (Metric.ball c R))⁻¹ • volume.withDensity (ballWeight c R)) := by
  rfl

end MomentCurve
