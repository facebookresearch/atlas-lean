/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

open MeasureTheory ProbabilityTheory
open scoped Matrix unitInterval

namespace WantedExt.Economics.PositiveHomogeneousUnbiasedEstimator

private noncomputable def normalShiftLaw {k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ)
    (h : EuclideanSpace ℝ (Fin k)) : Measure (EuclideanSpace ℝ (Fin k) × I) :=
  (multivariateGaussian h J⁻¹).prod volume

/-- In the normal shift model with symmetric positive definite precision matrix `J`, a
Borel measurable randomized estimator that is integrable and unbiased at every shift for
a positively homogeneous real estimand forces that estimand to be linear. The vector
moment `m = E₀[T(Z,U) • Z]` is integrable and the estimand equals `hᵀ J m` at every shift.
Here `I` is the closed unit interval, whose volume is its uniform probability measure;
`normalShiftLaw J h` gives independent observations with Gaussian covariance `J⁻¹`.

Source: K. Hirano and J. R. Porter, "Impossibility results for nondifferentiable
functionals", *Econometrica* 80(4), 1769–1790 (2012), §3.2, Proposition 1(a), and the
Appendix, proof of Proposition 1(a). https://doi.org/10.3982/ECTA8681 -/
public theorem_wanted homogeneousEstimand_eq_normalShiftMoment {k : ℕ}
    (J : Matrix (Fin k) (Fin k) ℝ) (hJ : J.PosDef)
    (κdot : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) × I → ℝ) (hT : Measurable T)
    (hhom : ∀ (γ : ℝ), 0 ≤ γ → ∀ h : EuclideanSpace ℝ (Fin k),
      κdot (γ • h) = γ * κdot h)
    (hInt : ∀ h : EuclideanSpace ℝ (Fin k), Integrable T (normalShiftLaw J h))
    (hUnbiased : ∀ h : EuclideanSpace ℝ (Fin k),
      (∫ x, T x ∂normalShiftLaw J h) = κdot h) :
    let m := ∫ x, T x • x.1 ∂normalShiftLaw J 0
    Integrable (fun x => T x • x.1) (normalShiftLaw J 0) ∧
      ∀ h : EuclideanSpace ℝ (Fin k), κdot h = dotProduct h (J *ᵥ m)

end WantedExt.Economics.PositiveHomogeneousUnbiasedEstimator
