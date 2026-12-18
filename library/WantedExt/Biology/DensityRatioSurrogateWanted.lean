/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.FisherInformation
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace WantedExt.Biology.DensityRatioSurrogateWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.FisherInformation (lawOf)
open scoped Matrix.Norms.Elementwise

abbrev Vec (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Score (p : ℕ) := Fin p → ℝ
abbrev Parameter (d p : ℕ) := Vec p × Vec (d - p)
abbrev Hessian (d p : ℕ) := Matrix (Fin p ⊕ Fin (d - p)) (Fin p ⊕ Fin (d - p)) ℝ

/-- Coordinate directions in the shared and nuisance parameter blocks. -/
noncomputable def coordinate (d p : ℕ) : Fin p ⊕ Fin (d - p) → Parameter d p
  | .inl a => (WithLp.toLp 2 (Pi.single a 1), 0)
  | .inr a => (0, WithLp.toLp 2 (Pi.single a 1))

/-- The Hessian in the standard coordinates of the two parameter blocks. -/
noncomputable def hessian {d p : ℕ} (ℓ : Parameter d p → ℝ)
    (θ : Parameter d p) : Hessian d p :=
  fun a b => iteratedFDeriv ℝ 2 ℓ θ ![coordinate d p a, coordinate d p b]

noncomputable def betaScore {d p : ℕ} (ℓ : Parameter d p → ℝ)
    (θ : Parameter d p) : Score p :=
  (gradient (fun β => ℓ (β, θ.2)) θ.1).ofLp

noncomputable def gammaScore {d p : ℕ} (ℓ : Parameter d p → ℝ)
    (θ : Parameter d p) : Score (d - p) :=
  (gradient (fun γ => ℓ (θ.1, γ)) θ.2).ofLp

def betaGamma {d p : ℕ} (H : Hessian d p) : Matrix (Fin p) (Fin (d - p)) ℝ :=
  H.submatrix Sum.inl Sum.inr

def gammaGamma {d p : ℕ} (H : Hessian d p) : Matrix (Fin (d - p)) (Fin (d - p)) ℝ :=
  H.submatrix Sum.inr Sum.inr

noncomputable def localLogLikelihood {Y : Type*} {n d p : ℕ}
    (f : Parameter d p → Y → ℝ) (x : Fin n → Y) (θ : Parameter d p) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, Real.log (f θ (x i))

/-- Number of real scalars in a transcript of vector messages. -/
def scalarCount (messages : List (List ℝ)) : ℕ :=
  (messages.map List.length).sum

/-- Data for the surrogate-score construction with `K` sites of `n` observations in `Y`, parameter
dimension `d` and shared dimension `p`; no constraints are imposed here. It consists of: a
pooled log-likelihood and a pooled score of all sites' data, as functions of the shared
parameter and the site nuisance parameters; for each site, an information matrix and an
efficient score; a tilted score; for each site, a tilted Hessian built from reference-site data;
a local score of one site's data; a plug-in score, its empirical mean, and a surrogate score
built from reference-site data, initial estimates and uploaded site scores; an initial shared
vector; initial-estimate, upload and broadcast messages, each a list of reals, and a round
transcript, a list of lists of reals; and a predicate on algorithm traces. -/
structure SurrogateSystem (Y : Type*) (K n d p : ℕ) where
  pooledLikelihood : (Fin K → Fin n → Y) → Vec p → (Fin K → Vec (d - p)) → ℝ
  information : Fin K → Hessian d p
  efficient : Fin K → Y → Parameter d p → Score p
  pooled : (Fin K → Fin n → Y) → Vec p → (Fin K → Vec (d - p)) → Score p
  tilted : Y → Vec p → Score p
  tiltedHessian : (Fin n → Y) → Vec p → (Fin K → Vec (d - p)) → Fin K → Hessian d p
  localScore : (Fin n → Y) → Parameter d p → Score p
  plugin : (Fin n → Y) → Vec p → (Fin K → Vec (d - p)) → Y → Vec p → Score p
  empirical : (Fin n → Y) → Vec p → (Fin K → Vec (d - p)) → Vec p → Score p
  surrogate : (Fin n → Y) → Vec p → (Fin K → Vec (d - p)) →
    (Fin K → Score p) → Vec p → Score p
  initial : Vec p
  estimates : Fin K → List ℝ
  upload : Bool → Fin K → Vec p → (Fin K → Vec (d - p)) → List ℝ
  broadcast : Fin K → Vec p → List ℝ
  transcript : Bool → Vec p → (Fin K → Vec (d - p)) → List (List ℝ)
  trace : ℕ → (ℕ → Vec p) → (ℕ → Fin K → Vec (d - p)) → (ℕ → Vec p) → Prop

/-- **Density-ratio-tilted surrogate efficient score**, equations (2.1), (2.2), and Algorithm 1
of Duan, Ning and Chen. The construction supplies the efficient scores, their pooled score,
the fixed-true-parameter tilt, the empirical plug-in surrogate, and the message protocol.
The nuisance derivative has zero expectation at the true parameter. For every finite order
`k`, including zero, the site-1 tilt and the pooled score have the same expected derivative
whenever the order-`k` scores are smooth and integrable as specified below.

Local MLE initialization and each nuisance refit maximize the real-valued log-likelihood
only over parameters in the parameter domain with strictly positive density at every local
observation, and the selected estimates must belong to these restricted domains. This
observed-support restriction excludes impossible observations from maximization, since
`Real.log 0 = 0`.

Densities are measurable probability densities on their parameter domain. The support
condition makes every true site law dominated by the reference site's law, so zero
denominators do not discard positive mass. The twice differentiable log-likelihood,
integrable Hessian, and positive definite information express the regularity needed for
nuisance orthogonality. The derivative clause requires only its stated finite-order
regularity, and does not assume analyticity or assert that arbitrary models are infinitely
smooth. Algorithm traces describe solutions on rounds with positive observed reference
densities and nonsingular nuisance Hessian blocks; no unconditional existence or uniqueness
of likelihood maximizers or score roots is asserted. Initial local estimates precede the first
shared-vector broadcast and score uploads; later broadcasts precede nuisance-and-score uploads.
The transcript also includes the broadcast shared vector. Its actual list lengths are bounded
by `3 * K * d`, independently of `n`, giving the claimed `O(Kd)` scalars per round.

Source: R. Duan, Y. Ning and Y. Chen, "Heterogeneity-aware and communication-efficient
distributed statistical inference", Biometrika (2022),
https://doi.org/10.1093/biomet/asab007. -/
public theorem_wanted densityRatioSurrogate_exists
    {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
    (K n d p : ℕ) (hK : 0 < K) (hn : 0 < n) (hpd : p ≤ d)
    (μ : Measure Y) (P : Measure Ω) [IsProbabilityMeasure P]
    (Θ : Set (Parameter d p)) (f : Parameter d p → Y → ℝ)
    (βtrue : Vec p) (Γtrue : Fin K → Vec (d - p))
    (observations : Ω → Fin K → Fin n → Y)
    (x : Fin K → Fin n → Y)
    (βlocal : Fin K → Vec p) (Γlocal : Fin K → Vec (d - p))
    (htrue : ∀ j, (βtrue, Γtrue j) ∈ Θ)
    (hpdf : ∀ θ ∈ Θ, Measurable (f θ) ∧ (∀ y, 0 ≤ f θ y) ∧ ∫ y, f θ y ∂μ = 1)
    (hsupport : ∀ j, ∀ᵐ y ∂μ,
      f (βtrue, Γtrue ⟨0, hK⟩) y = 0 → f (βtrue, Γtrue j) y = 0)
    (hdata : ∀ j i, HasLaw (fun ω => observations ω j i)
      (lawOf μ f (βtrue, Γtrue j)) P)
    (hindependent : iIndepFun
      (fun ji : Fin K × Fin n => fun ω => observations ω ji.1 ji.2) P)
    (hlog : ∀ j, ∀ᵐ y ∂μ, ContDiffAt ℝ 2
      (fun θ => Real.log (f θ y)) (βtrue, Γtrue j))
    (hHessian : ∀ j a b, Integrable
      (fun y => hessian (fun θ => Real.log (f θ y)) (βtrue, Γtrue j) a b)
      (lawOf μ f (βtrue, Γtrue j)))
    (hInformation : ∀ j, Matrix.PosDef
      (∫ y, -hessian (fun θ => Real.log (f θ y)) (βtrue, Γtrue j)
        ∂lawOf μ f (βtrue, Γtrue j)))
    (hMLE : ∀ j,
      (βlocal j, Γlocal j) ∈ {θ ∈ Θ | ∀ i, 0 < f θ (x j i)} ∧
      IsMaxOn (localLogLikelihood f (x j))
        {θ ∈ Θ | ∀ i, 0 < f θ (x j i)} (βlocal j, Γlocal j)) :
    ∃ c : SurrogateSystem Y K n d p,
      (∀ z β Γ, c.pooledLikelihood z β Γ =
        (K : ℝ)⁻¹ * ∑ j, localLogLikelihood f (z j) (β, Γ j)) ∧
      (∀ j, c.information j =
        ∫ y, -hessian (fun θ => Real.log (f θ y)) (βtrue, Γtrue j)
          ∂lawOf μ f (βtrue, Γtrue j)) ∧
      (∀ j, c.information j =
        ∫ ω, -hessian (localLogLikelihood f (observations ω j)) (βtrue, Γtrue j) ∂P) ∧
      (∀ j y θ, c.efficient j y θ =
        betaScore (fun θ' => Real.log (f θ' y)) θ -
          (betaGamma (c.information j) * (gammaGamma (c.information j))⁻¹).mulVec
            (gammaScore (fun θ' => Real.log (f θ' y)) θ)) ∧
      (∀ j, (∫ y, fderiv ℝ (fun γ => c.efficient j y (βtrue, γ)) (Γtrue j)
        ∂lawOf μ f (βtrue, Γtrue j)) = 0) ∧
      (∀ z β Γ, c.pooled z β Γ =
        ((K * n : ℕ) : ℝ)⁻¹ • ∑ j, ∑ i, c.efficient j (z j i) (β, Γ j)) ∧
      (∀ y β, c.tilted y β =
        (K : ℝ)⁻¹ • ∑ j,
          (f (βtrue, Γtrue j) y / f (βtrue, Γtrue ⟨0, hK⟩) y) •
            c.efficient j y (β, Γtrue j)) ∧
      (∀ (k : ℕ) (β : Vec p)
        (hsmooth : ∀ j, ∀ᵐ y ∂μ,
          ContDiffAt ℝ k (fun b => c.efficient j y (b, Γtrue j)) β)
        (hderivativeMeasurable : ∀ j, AEStronglyMeasurable
          (fun y => iteratedFDeriv ℝ k (fun b => c.efficient j y (b, Γtrue j)) β) μ)
        (hderivativeIntegrable : ∀ j, Integrable
          (fun y => iteratedFDeriv ℝ k (fun b => c.efficient j y (b, Γtrue j)) β)
          (lawOf μ f (βtrue, Γtrue j))),
        ((∫ y, iteratedFDeriv ℝ k (c.tilted y) β
          ∂lawOf μ f (βtrue, Γtrue ⟨0, hK⟩)) =
          ∫ ω, iteratedFDeriv ℝ k (fun b => c.pooled (observations ω) b Γtrue) β ∂P) ∧
        (∀ i : Fin n,
          (∫ ω, iteratedFDeriv ℝ k (c.tilted (observations ω ⟨0, hK⟩ i)) β ∂P) =
            ∫ ω, iteratedFDeriv ℝ k (fun b => c.pooled (observations ω) b Γtrue) β ∂P)) ∧
      (∀ z β Γ j, c.tiltedHessian z β Γ j =
        -(n : ℝ)⁻¹ • ∑ i,
          (f (β, Γ j) (z i) / f (β, Γ ⟨0, hK⟩) (z i)) •
            hessian (fun θ => Real.log (f θ (z i))) (β, Γ j)) ∧
      (∀ z θ, c.localScore z θ =
        betaScore (localLogLikelihood f z) θ -
          (betaGamma (-hessian (localLogLikelihood f z) θ) *
            (gammaGamma (-hessian (localLogLikelihood f z) θ))⁻¹).mulVec
              (gammaScore (localLogLikelihood f z) θ)) ∧
      (∀ z βbar Γ y β, c.plugin z βbar Γ y β =
        (K : ℝ)⁻¹ • ∑ j, (f (βbar, Γ j) y / f (βbar, Γ ⟨0, hK⟩) y) •
          (betaScore (fun θ => Real.log (f θ y)) (β, Γ j) -
            (betaGamma (c.tiltedHessian z βbar Γ j) *
              (gammaGamma (c.tiltedHessian z βbar Γ j))⁻¹).mulVec
                (gammaScore (fun θ => Real.log (f θ y)) (β, Γ j)))) ∧
      (∀ z βbar Γ β, c.empirical z βbar Γ β =
        (n : ℝ)⁻¹ • ∑ i, c.plugin z βbar Γ (z i) β) ∧
      (∀ z βbar Γ scores β, c.surrogate z βbar Γ scores β =
        c.empirical z βbar Γ β + (K : ℝ)⁻¹ • ∑ j, scores j -
          c.empirical z βbar Γ βbar) ∧
      c.initial = (K : ℝ)⁻¹ • ∑ j, βlocal j ∧
      (∀ j, c.estimates j = if j = ⟨0, hK⟩ then [] else
        List.ofFn (βlocal j).ofLp ++ List.ofFn (Γlocal j).ofLp) ∧
      (∀ first j βbar Γ, c.upload first j βbar Γ =
        if j = ⟨0, hK⟩ then [] else
          (if first then [] else List.ofFn (Γ j).ofLp) ++
            List.ofFn (c.localScore (x j) (βbar, Γ j))) ∧
      (∀ j βbar, c.broadcast j βbar =
        if j = ⟨0, hK⟩ then [] else List.ofFn βbar.ofLp) ∧
      (∀ first βbar Γ, c.transcript first βbar Γ =
        (if first then List.ofFn c.estimates else []) ++
          List.ofFn (fun j => c.broadcast j βbar) ++
            List.ofFn (fun j => c.upload first j βbar Γ)) ∧
      (∀ first βbar Γ, scalarCount (c.transcript first βbar Γ) ≤ 3 * K * d) ∧
      (∀ T centers nuisances solutions, c.trace T centers nuisances solutions ↔
        centers 0 = c.initial ∧ nuisances 0 = Γlocal ∧
        (∀ t, t < T →
          (∀ i, 0 < f (centers t, nuisances t ⟨0, hK⟩) (x ⟨0, hK⟩ i)) ∧
          (∀ j, (gammaGamma
            (-hessian (localLogLikelihood f (x j)) (centers t, nuisances t j))).det ≠ 0 ∧
            (gammaGamma (c.tiltedHessian (x ⟨0, hK⟩) (centers t) (nuisances t) j)).det ≠ 0) ∧
          c.surrogate (x ⟨0, hK⟩) (centers t) (nuisances t)
            (fun j => c.localScore (x j) (centers t, nuisances t j)) (solutions t) = 0) ∧
        (∀ t, t + 1 < T →
          centers (t + 1) = solutions t ∧
          (∀ j, nuisances (t + 1) j ∈
            {γ | (centers (t + 1), γ) ∈ Θ ∧
              ∀ i, 0 < f (centers (t + 1), γ) (x j i)} ∧
            IsMaxOn (fun γ => localLogLikelihood f (x j) (centers (t + 1), γ))
              {γ | (centers (t + 1), γ) ∈ Θ ∧
                ∀ i, 0 < f (centers (t + 1), γ) (x j i)} (nuisances (t + 1) j))))

end WantedExt.Biology.DensityRatioSurrogateWanted
