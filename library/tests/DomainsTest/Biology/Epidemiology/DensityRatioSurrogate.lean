/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.DensityRatioSurrogate

/-!
# Tests for the density-ratio-tilted surrogate efficient score
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.FisherInformation (lawOf)
open WantedExt.Biology.DensityRatioSurrogateWanted
open scoped Matrix.Norms.Elementwise

-- Both parameter blocks are nonempty, and each of two sites contributes two observations.
example
    {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
    (μ : Measure Y) (P : Measure Ω) [IsProbabilityMeasure P]
    (Θ : Set (Parameter 2 1)) (f : Parameter 2 1 → Y → ℝ)
    (βtrue : Vec 1) (Γtrue : Fin 2 → Vec (2 - 1))
    (observations : Ω → Fin 2 → Fin 2 → Y)
    (x : Fin 2 → Fin 2 → Y)
    (βlocal : Fin 2 → Vec 1) (Γlocal : Fin 2 → Vec (2 - 1))
    (htrue : ∀ j, (βtrue, Γtrue j) ∈ Θ)
    (hpdf : ∀ θ ∈ Θ, Measurable (f θ) ∧ (∀ y, 0 ≤ f θ y) ∧ ∫ y, f θ y ∂μ = 1)
    (hsupport : ∀ j, ∀ᵐ y ∂μ,
      f (βtrue, Γtrue 0) y = 0 → f (βtrue, Γtrue j) y = 0)
    (hdata : ∀ j i, HasLaw (fun ω => observations ω j i)
      (lawOf μ f (βtrue, Γtrue j)) P)
    (hindependent : iIndepFun
      (fun ji : Fin 2 × Fin 2 => fun ω => observations ω ji.1 ji.2) P)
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
    ∃ c : SurrogateSystem Y 2 2 2 1,
      (∀ z β Γ, c.pooledLikelihood z β Γ =
        (localLogLikelihood f (z 0) (β, Γ 0) + localLogLikelihood f (z 1) (β, Γ 1)) / 2) ∧
      (∀ j, (∫ y, -hessian (fun θ => Real.log (f θ y)) (βtrue, Γtrue j)
        ∂lawOf μ f (βtrue, Γtrue j)) =
          ∫ ω, -hessian (localLogLikelihood f (observations ω j)) (βtrue, Γtrue j) ∂P) ∧
      (∀ j, (∫ y, fderiv ℝ (fun γ => c.efficient j y (βtrue, γ)) (Γtrue j)
        ∂lawOf μ f (βtrue, Γtrue j)) = 0) ∧
      (∀ z β Γ, c.pooled z β Γ =
        (4 : ℝ)⁻¹ • ∑ j, ∑ i,
          (betaScore (fun θ => Real.log (f θ (z j i))) (β, Γ j) -
            (betaGamma (c.information j) * (gammaGamma (c.information j))⁻¹).mulVec
              (gammaScore (fun θ => Real.log (f θ (z j i))) (β, Γ j)))) ∧
      (∀ y β, f (βtrue, Γtrue 0) y ≠ 0 →
        c.tilted y β = (2 : ℝ)⁻¹ •
          (c.efficient 0 y (β, Γtrue 0) +
            (f (βtrue, Γtrue 1) y / f (βtrue, Γtrue 0) y) • c.efficient 1 y (β, Γtrue 1))) ∧
      (∀ (k : ℕ) β,
        (∀ j, ∀ᵐ y ∂μ, ContDiffAt ℝ k (fun b => c.efficient j y (b, Γtrue j)) β) →
        (∀ j, AEStronglyMeasurable
          (fun y => iteratedFDeriv ℝ k (fun b => c.efficient j y (b, Γtrue j)) β) μ) →
        (∀ j, Integrable
          (fun y => iteratedFDeriv ℝ k (fun b => c.efficient j y (b, Γtrue j)) β)
          (lawOf μ f (βtrue, Γtrue j))) →
        (∀ i : Fin 2, (∫ ω, iteratedFDeriv ℝ k (c.tilted (observations ω 0 i)) β ∂P) =
          ∫ y, iteratedFDeriv ℝ k (c.tilted y) β ∂lawOf μ f (βtrue, Γtrue 0))) ∧
      (∀ β Γ z, (∀ i, f (β, Γ 0) (z i) ≠ 0) →
        c.tiltedHessian z β Γ 0 =
          -(2 : ℝ)⁻¹ • ∑ i, hessian (fun θ => Real.log (f θ (z i))) (β, Γ 0)) ∧
      (∀ z θ, c.localScore z θ =
        betaScore (localLogLikelihood f z) θ -
          (betaGamma (-hessian (localLogLikelihood f z) θ) *
            (gammaGamma (-hessian (localLogLikelihood f z) θ))⁻¹).mulVec
              (gammaScore (localLogLikelihood f z) θ)) ∧
      (∀ z βbar Γ β, c.empirical z βbar Γ β =
        (2 : ℝ)⁻¹ • ∑ i, (2 : ℝ)⁻¹ • ∑ j, (f (βbar, Γ j) (z i) / f (βbar, Γ 0) (z i)) •
          (betaScore (fun θ => Real.log (f θ (z i))) (β, Γ j) -
            (betaGamma (c.tiltedHessian z βbar Γ j) *
              (gammaGamma (c.tiltedHessian z βbar Γ j))⁻¹).mulVec
                (gammaScore (fun θ => Real.log (f θ (z i))) (β, Γ j)))) ∧
      (∀ z βbar Γ scores, c.surrogate z βbar Γ scores βbar = (2 : ℝ)⁻¹ • ∑ j, scores j) ∧
      c.initial = (2 : ℝ)⁻¹ • (βlocal 0 + βlocal 1) ∧
      (∀ β Γ,
        c.transcript true β Γ =
          [[], List.ofFn (βlocal 1).ofLp ++ List.ofFn (Γlocal 1).ofLp,
            [], List.ofFn β.ofLp, [], List.ofFn (c.localScore (x 1) (β, Γ 1))] ∧
        c.transcript false β Γ =
          [[], List.ofFn β.ofLp, [],
            List.ofFn (Γ 1).ofLp ++ List.ofFn (c.localScore (x 1) (β, Γ 1))] ∧
        scalarCount (c.transcript true β Γ) ≤ 12 ∧
        scalarCount (c.transcript false β Γ) ≤ 12) ∧
      (∀ centers nuisances solutions,
        c.trace 0 centers nuisances solutions ↔ centers 0 = c.initial ∧ nuisances 0 = Γlocal) ∧
      (∀ centers nuisances solutions,
        c.trace 2 centers nuisances solutions →
        centers 0 = c.initial ∧ nuisances 0 = Γlocal ∧
        (∀ i, 0 < f (centers 1, nuisances 1 0) (x 0 i)) ∧
        (∀ j, (gammaGamma
          (-hessian (localLogLikelihood f (x j)) (centers 1, nuisances 1 j))).det ≠ 0 ∧
          (gammaGamma (c.tiltedHessian (x 0) (centers 1) (nuisances 1) j)).det ≠ 0) ∧
        c.surrogate (x 0) (centers 1) (nuisances 1)
          (fun j => c.localScore (x j) (centers 1, nuisances 1 j)) (solutions 1) = 0 ∧
        centers 1 = solutions 0 ∧
        (∀ j, nuisances 1 j ∈ {γ | (centers 1, γ) ∈ Θ ∧
          ∀ i, 0 < f (centers 1, γ) (x j i)} ∧
          IsMaxOn (fun γ => localLogLikelihood f (x j) (centers 1, γ))
            {γ | (centers 1, γ) ∈ Θ ∧ ∀ i, 0 < f (centers 1, γ) (x j i)} (nuisances 1 j))) := by
  obtain ⟨c, hLikelihood, hInformationLaw, hInformationSample, hEfficient, hOrthogonal, hPooled,
    hTilted, hDerivative, hTiltedHessian, hLocal, hPlugin, hEmpirical, hSurrogate, hInitial,
    hEstimates, hUpload, hBroadcast, hTranscript, hCount, hTrace⟩ :=
    densityRatioSurrogate_exists 2 2 2 1 (by decide) (by decide) (by decide) μ P Θ f βtrue Γtrue
      observations x βlocal Γlocal htrue hpdf hsupport hdata hindependent hlog hHessian
      hInformation hMLE
  refine ⟨c, ?_, fun j => (hInformationLaw j).symm.trans (hInformationSample j), hOrthogonal,
    ?_, ?_, ?_, ?_, hLocal, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z β Γ
    rw [hLikelihood, Fin.sum_univ_two]
    ring
  · intro z β Γ
    rw [hPooled]
    simp_rw [hEfficient]
    rfl
  · intro y β hy
    rw [hTilted, Fin.sum_univ_two]
    simp [hy]
  · intro k β hs hm hi i
    obtain ⟨hMean, hReference⟩ := hDerivative k β hs hm hi
    exact (hReference i).trans hMean.symm
  · intro β Γ z hz
    rw [hTiltedHessian]
    change -(2 : ℝ)⁻¹ • ∑ i, (f (β, Γ 0) (z i) / f (β, Γ 0) (z i)) •
      hessian (fun θ => Real.log (f θ (z i))) (β, Γ 0) = _
    apply congrArg (-(2 : ℝ)⁻¹ • ·)
    exact Finset.sum_congr rfl fun i _ => by rw [div_self (hz i), one_smul]
  · intro z βbar Γ β
    rw [hEmpirical]
    simp_rw [hPlugin]
    rfl
  · intro z βbar Γ scores
    rw [hSurrogate, add_sub_cancel_left]
    rfl
  · rw [hInitial, Fin.sum_univ_two]
    rfl
  · intro β Γ
    refine ⟨?_, ?_, hCount true β Γ, hCount false β Γ⟩
    · simp [hTranscript, hEstimates, hBroadcast, hUpload, List.ofFn_succ]
    · simp [hTranscript, hBroadcast, hUpload, List.ofFn_succ]
  · intro centers nuisances solutions
    simpa using hTrace 0 centers nuisances solutions
  · intro centers nuisances solutions ht
    obtain ⟨hc, hn, hRound, hRefit⟩ := (hTrace 2 centers nuisances solutions).1 ht
    obtain ⟨hPositive, hInvertible, hRoot⟩ := hRound 1 (by decide)
    obtain ⟨hNext, hMax⟩ := hRefit 0 (by decide)
    exact ⟨hc, hn, hPositive, hInvertible, hRoot, hNext, hMax⟩
