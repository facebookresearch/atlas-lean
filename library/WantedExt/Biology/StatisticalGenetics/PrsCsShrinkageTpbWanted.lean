/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Gamma–gamma local shrinkage prior and the three-parameter beta law (PRS-CS)

For standardized phenotypes `y = Z β + ε` with `ε ~ N(0, σ² I)`, the PRS-CS
global–local scale-mixture prior is `β_j | σ², φ, ψ_j ~ N(0, σ² φ ψ_j / N)`
with local scales `ψ_j | δ_j ~ Gamma(a, rate δ_j)` and `δ_j ~ Gamma(b, rate 1)`,
`a, b, φ > 0`, independently over `j`. Given `(σ², φ, ψ)` the posterior mean is
`E[β | β̂] = (D + T⁻¹)⁻¹ β̂` with `β̂ = Zᵀy / N`, `D = ZᵀZ / N` and
`T = diag(φψ)`; for unlinked markers (`D = I`) this is coordinatewise shrinkage
`E[β_j | β̂_j] = (1 - τ_j) β̂_j` with `τ_j = 1 / (1 + φ ψ_j) ∈ (0, 1)`.

Recorded here: the posterior-mean identity `E[β | β̂] = (D + T⁻¹)⁻¹ β̂` in the
Gaussian model with `β ~ N(0, (σ²/N) T)` and `ε ~ N(0, σ² I)` independent, its
unlinked-marker specialization `E[β_j | β̂_j] = (1 - τ_j) β̂_j` when `D = I`
with `τ_j ∈ (0, 1)`, and the TPB representation: marginally over `δ_j`, the
shrinkage factor `τ_j` has the three-parameter beta density `f(x; a, b, φ) =
Γ(a+b) / (Γ(a) Γ(b)) · φ^b · x^(b-1) (1-x)^(a-1) (1 + (φ-1)x)^(-(a+b))` on
`0 < x < 1`, and for `φ = 1` this is `Beta(b, a)`. The interpretation of `a`
(mass near `1`, the spike at zero), `b` (mass near `0`, the tails) and `φ`
(smaller `φ` moves mass toward `1`, stronger shrinkage), and the named
parameter choices (horseshoe `a = b = 1/2`; Strawderman–Berger `a = 1, b = 1/2`
used by PRS-CS), are remarks on the stated law.

Sources: T. Ge, C.-Y. Chen, Y. Ni, Y.-C. A. Feng and J. W. Smoller, "Polygenic
prediction via Bayesian regression and continuous shrinkage priors", Nature
Communications 10 (2019), 1776, Methods "PRS-CS and PRS-CS-auto", Equations
5–11, https://doi.org/10.1038/s41467-019-09718-5; A. Armagan, D. B. Dunson and
M. Clyde, "Generalized beta mixtures of Gaussians", Advances in Neural
Information Processing Systems 24 (2011).
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.PolygenicRiskScore
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.PrsCsShrinkageTpbWanted

open MeasureTheory ProbabilityTheory Matrix

/-- The prior scale matrix `T = diag(φψ₁, …, φψ_M)` of the local scales `ψ`. -/
noncomputable def priorScale {M : ℕ} (φ : ℝ) (ψ : Fin M → ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (fun j => φ * ψ j)

/-- The marginal least-squares estimates `β̂ = Zᵀy / N` for the phenotype `y`. -/
noncomputable def marginalEstimates {N M : ℕ} (Z : Matrix (Fin N) (Fin M) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin M) :=
  (N : ℝ)⁻¹ • toEuclideanLin Zᵀ y

/-- The local shrinkage factor `τ = 1 / (1 + φ ψ)` of one marker: with unlinked
markers (`D = I`) the posterior mean is `E[β_j | β̂_j] = (1 - τ_j) β̂_j`.
For `φ, ψ > 0` it lies in `(0, 1)`. -/
noncomputable def shrinkageFactor (φ : ℝ) (ψ : ℝ) : ℝ := 1 / (1 + φ * ψ)

/-- The three-parameter beta density `f(x; a, b, φ) = Γ(a+b) / (Γ(a) Γ(b)) ·
φ^b · x^(b-1) (1-x)^(a-1) (1 + (φ-1)x)^(-(a+b))` for `0 < x < 1`, and `0`
otherwise. For `φ = 1` this is the `Beta(b, a)` density. -/
noncomputable def tpbDensityReal (a b φ x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then
    (Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b)) * φ ^ b * x ^ (b - 1) *
      (1 - x) ^ (a - 1) * (1 + (φ - 1) * x) ^ (-(a + b))
  else
    0

/-- The three-parameter beta law on `ℝ`: Lebesgue measure with density
`tpbDensityReal a b φ`, supported on `(0, 1)`. -/
noncomputable def tpbMeasure (a b φ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (tpbDensityReal a b φ x))

/-- **Posterior mean and TPB representation of the shrinkage factor** (PRS-CS):
in the Gaussian model `y = Z β + ε` with `β ~ N(0, (σ²/N) T)` and
`ε ~ N(0, σ² I)` independent, `T = diag(φψ)`, the posterior mean given the
marginal estimates `β̂ = Zᵀy / N` is `E[β | β̂] = (D + T⁻¹)⁻¹ β̂` with
`D = ZᵀZ / N`; each `τ_j = 1 / (1 + φ ψ_j)` lies in `(0, 1)`; when `D = I`
(unlinked markers) `E[β_j | β̂_j] = (1 - τ_j) β̂_j` for every `j`; and with
`ψ | δ ~ Gamma(a, rate δ)` and `δ ~ Gamma(b, rate 1)`, marginally over `δ` the
shrinkage factor `τ = 1 / (1 + φ ψ)` has the three-parameter beta law
`tpbMeasure a b φ`, which for `φ = 1` is `Beta(b, a)`. The TPB statement is for
one marker; the independence over `j` in the hierarchy is vacuous for the marginal law,
while for the posterior mean it is carried by the diagonal prior covariance and
the independence of `β` and `ε`. Ge et al. state the hierarchy with `G(α, β)` of
scale `β`; the TPB law needs the rate reading, as in Armagan–Dunson–Clyde, Proposition 1.

Sources: Ge et al., "Polygenic prediction via Bayesian regression and
continuous shrinkage priors", Nature Communications 10 (2019), 1776, Methods
"PRS-CS and PRS-CS-auto", Equations 5–11,
https://doi.org/10.1038/s41467-019-09718-5; Armagan, Dunson and Clyde,
"Generalized beta mixtures of Gaussians", Advances in Neural Information
Processing Systems 24 (2011). -/
public theorem_wanted posteriorMean_shrinkage_tpb
    (N M : ℕ) (hN : 0 < N) (hM : 0 < M)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Matrix (Fin N) (Fin M) ℝ)
    (β : Ω → EuclideanSpace ℝ (Fin M)) (ε : Ω → EuclideanSpace ℝ (Fin N))
    (hβ : Measurable β) (hε : Measurable ε) (hind : IndepFun β ε μ)
    (σ2 φ : ℝ) (ψ : Fin M → ℝ)
    (hσ2 : 0 < σ2) (hφ : 0 < φ) (hψ : ∀ j, 0 < ψ j)
    (hβl : μ.map β = multivariateGaussian 0 ((σ2 / (N : ℝ)) • priorScale φ ψ))
    (hεl : μ.map ε = multivariateGaussian 0 (σ2 • (1 : Matrix (Fin N) (Fin N) ℝ)))
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (condExp (MeasurableSpace.comap
        (fun ω => marginalEstimates Z (toEuclideanLin Z (β ω) + ε ω)) inferInstance) μ β
      =ᵐ[μ] fun ω => toEuclideanLin
        ((MathlibExt.Biology.StatisticalGenetics.PolygenicRiskScore.ldMatrix Z +
          (priorScale φ ψ)⁻¹)⁻¹)
        (marginalEstimates Z (toEuclideanLin Z (β ω) + ε ω)))
    ∧ (∀ j, 0 < shrinkageFactor φ (ψ j) ∧ shrinkageFactor φ (ψ j) < 1)
    ∧ (MathlibExt.Biology.StatisticalGenetics.PolygenicRiskScore.ldMatrix Z = 1 →
        ∀ j, condExp (MeasurableSpace.comap
            (fun ω => (marginalEstimates Z (toEuclideanLin Z (β ω) + ε ω)) j) inferInstance)
            μ (fun ω => (β ω) j)
          =ᵐ[μ] fun ω => (1 - shrinkageFactor φ (ψ j)) *
            ((marginalEstimates Z (toEuclideanLin Z (β ω) + ε ω)) j))
    ∧ (Measure.map (shrinkageFactor φ)
        ((gammaMeasure b 1).bind (fun δ => gammaMeasure a δ)) = tpbMeasure a b φ)
    ∧ tpbMeasure a b 1 = betaMeasure b a

end WantedExt.Biology.StatisticalGenetics.PrsCsShrinkageTpbWanted
