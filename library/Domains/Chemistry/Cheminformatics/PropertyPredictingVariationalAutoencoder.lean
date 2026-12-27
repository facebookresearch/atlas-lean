/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! # Property-predicting variational autoencoder: mathematical specification -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Domains.Chemistry.Cheminformatics.PropertyPredictingVAE

/-- A measurable, normalized density on `Fin d → ℝ` with respect to product Lebesgue measure.

Source: Kingma and Welling, *Auto-Encoding Variational Bayes*, §2.1,
<https://arxiv.org/abs/1312.6114v11> (continuous latent distributions). -/
structure LatentDensity (d : ℕ) where
  density : (Fin d → ℝ) → ℝ≥0∞
  measurable : Measurable density
  lintegral_eq_one : (∫⁻ z, density z) = 1

/-- The measure obtained by weighting product Lebesgue measure by the given latent density.

Source: Kingma and Welling, *Auto-Encoding Variational Bayes*, §2.2, Eq. (3),
<https://arxiv.org/abs/1312.6114v11> (the expectation under the encoder distribution). -/
noncomputable def LatentDensity.law {d : ℕ} (f : LatentDensity d) : Measure (Fin d → ℝ) :=
  volume.withDensity f.density

/-- The law of a normalized latent density is a probability measure.

Source: Derived here from normalization of the density. -/
instance {d : ℕ} (f : LatentDensity d) : IsProbabilityMeasure f.law where
  measure_univ := by
    rw [LatentDensity.law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact f.lintegral_eq_one

/-- A fixed-parameter variational autoencoder with a property predictor. Observations are
strings over a finite alphabet. The prior and encoder are latent densities; the decoder
assigns a probability mass function on strings to each latent point. The code, predictor
viewed as a function, and nonnegative regression loss are separate parameters of the interface.
For each observation the encoder law is absolutely continuous with respect to the prior law.
The decoder mass of that observation is positive almost everywhere under the encoder law,
and the log likelihood and log density ratio are integrable under that law.

Source: Gómez-Bombarelli et al., *Automatic Chemical Design Using a Data-Driven Continuous
Representation of Molecules*, Introduction, p. 4 of <https://arxiv.org/abs/1610.02415v3>
(the sentence on joint property prediction); Kingma and Welling, *Auto-Encoding
Variational Bayes*, §2.2, Eq. (3), <https://arxiv.org/abs/1312.6114v11>.
The measure-theoretic conditions specify the finite real-valued expectation case. -/
structure Model (A : Type*) [Finite A] (d p : ℕ) where
  prior : LatentDensity d
  encoder : List A → LatentDensity d
  decoder : (Fin d → ℝ) → PMF (List A)
  code : List A → (Fin d → ℝ)
  predictor : (Fin d → ℝ) → (Fin p → ℝ)
  regressionLoss : (Fin p → ℝ) → (Fin p → ℝ) → ℝ≥0
  encoder_absolutelyContinuous : ∀ x, (encoder x).law ≪ prior.law
  decoder_mass_pos : ∀ x, ∀ᵐ z ∂((encoder x).law), 0 < decoder z x
  integrable_log_likelihood : ∀ x,
    Integrable (fun z => Real.log (decoder z x).toReal) (encoder x).law
  integrable_log_density_ratio : ∀ x,
    Integrable (llr (encoder x).law prior.law) (encoder x).law

variable {A : Type*} [Finite A] {d p : ℕ}

/-- The reconstruction term: the encoder-law expectation of the log decoder mass of `x`.

Source: Kingma and Welling, *Auto-Encoding Variational Bayes*, §2.2, Eq. (3),
<https://arxiv.org/abs/1312.6114v11>. -/
noncomputable def Model.reconstruction (m : Model A d p) (x : List A) : ℝ :=
  ∫ z, Real.log (m.decoder z x).toReal ∂((m.encoder x).law)

/-- The divergence term is the real-valued Kullback–Leibler divergence `KL(q(· | x) ‖ p)`:
the encoder law of `x` is the first argument to Mathlib's `klDiv`, and the prior law is the
second. The model's absolute-continuity and integrability conditions make the extended-real
divergence finite.

Source: Kingma and Welling, *Auto-Encoding Variational Bayes*, §2.2, Eq. (3),
<https://arxiv.org/abs/1312.6114v11>. -/
noncomputable def Model.divergence (m : Model A d p) (x : List A) : ℝ :=
  (InformationTheory.klDiv (m.encoder x).law m.prior.law).toReal

/-- The variational term is reconstruction minus divergence.

Source: Kingma and Welling, *Auto-Encoding Variational Bayes*, §2.2, Eq. (3),
<https://arxiv.org/abs/1312.6114v11>. -/
noncomputable def Model.elbo (m : Model A d p) (x : List A) : ℝ :=
  m.reconstruction x - m.divergence x

/-- One choice of a stage summand: negative reconstruction, plus `β` times divergence,
plus `γ` times the regression loss of the prediction on the code and the label.

Source: Gómez-Bombarelli et al., Introduction, p. 4 of <https://arxiv.org/abs/1610.02415v3>,
for adding regression error to the variational terms; the two weights are choices of this
mathematical specification, not attributed to the paper. -/
noncomputable def Model.stageLoss (m : Model A d p) (β γ : ℝ≥0)
    (xy : List A × (Fin p → ℝ)) : ℝ :=
  -m.reconstruction xy.1 + (β : ℝ) * m.divergence xy.1 +
    (γ : ℝ) * (m.regressionLoss (m.predictor (m.code xy.1)) xy.2 : ℝ)

/-- A probability law on labelled observations, with the discrete measurable space on strings,
nonnegative stage weights, and an integrable stage summand.

Source: Gómez-Bombarelli et al., Introduction, p. 4 of <https://arxiv.org/abs/1610.02415v3>,
for the joint use of variational and regression terms. The law and the weights specify one
mathematical formulation of a stage, not a schedule. -/
structure LossStage [space : MeasurableSpace (List A)] (m : Model A d p) where
  observations_discrete : space = ⊤
  law : Measure (List A × (Fin p → ℝ))
  probability : IsProbabilityMeasure law
  divergenceWeight : ℝ≥0
  propertyWeight : ℝ≥0
  integrable : Integrable (m.stageLoss divergenceWeight propertyWeight) law

/-- The stage objective is the expectation of that stage's summand under its labelled law.

Source: Gómez-Bombarelli et al., Introduction, p. 4 of <https://arxiv.org/abs/1610.02415v3>,
for combining the variational and property terms; the weighted expectation is a modelling
choice of this mathematical specification. -/
noncomputable def LossStage.objective [MeasurableSpace (List A)] {m : Model A d p}
    (stage : LossStage m) : ℝ :=
  ∫ xy, m.stageLoss stage.divergenceWeight stage.propertyWeight xy ∂stage.law

end Domains.Chemistry.Cheminformatics.PropertyPredictingVAE
