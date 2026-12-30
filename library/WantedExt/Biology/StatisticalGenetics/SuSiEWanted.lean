/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.FineMapping
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import MathlibExt.Probability.Distributions.Multinomial

/-!
# Sum of Single Effects regression

A target for the joint law, variational family, evidence lower bound and credible sets.
-/

public section

namespace MathlibExt.Biology.StatisticalGenetics.FineMapping

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal ENNReal Matrix

/-- **Sum of Single Effects (SuSiE) model and factored variational family.**
For a design matrix `X` with `n` rows and `p` columns and an observation `y`, take `L ≥ 1`
effects, strictly positive normalized weights `w`, positive effect variances `v₀ l` and
positive noise variance `v`. These restrictions specify the model even where the formulas
also make sense for degenerate inputs.

The joint law pairs the effects with the response. Each effect has at most one nonzero
coordinate: it is a one-trial multinomial selector with weights `w` times a centered
Gaussian of variance `v₀ l`. The selectors, sizes and noise are mutually independent.
The response is `X` times the sum of the effects plus centered Gaussian noise with
covariance `v I`. The variational family consists of all products of probability laws
on the individual effect vectors, with no independence requirement within a vector.

For factors with finite second moments the ELBO is the expected Gaussian log likelihood
minus the sum of the divergences from the corresponding effect priors. It is negative
infinity if any divergence is infinite. When the product law `Q` has a density relative to
the product prior, the ELBO also equals the expected log joint density minus the expected
log variational density. Relative to the product prior on effects and Lebesgue measure on
responses, the joint density is the Gaussian likelihood. The expected log density of `Q`
relative to that prior is `klDiv Q prior`.

The posterior is the product prior reweighted by the likelihood at `y` and normalized to
unit mass. A set is credible at level `ρ` exactly when the posterior probability that it
contains an index `j` with `∑ l, b l j ≠ 0` is at least `ρ`.

Source: [G. Wang, A. Sarkar, P. Carbonetto and M. Stephens, *A Simple New Approach to
Variable Selection in Regression, with Application to Genetic Fine Mapping*, Journal of
the Royal Statistical Society Series B 82 (2020), pp. 1273–1300 (PMC10201948)][wang2020susie]
(not read; unverified). -/
def_wanted sumOfSingleEffects {n p L : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (_hL : 1 ≤ L) (v : ℝ≥0) (_hv : 0 < v) (v₀ : Fin L → ℝ≥0) (_hv₀ : ∀ l, 0 < v₀ l)
    (w : PriorWeights (Fin p)) (_hw : ∀ j, 0 < w j) :
    let Factors := {q : Fin L → Measure (Fin p → ℝ) //
      ∀ l, IsProbabilityMeasure (q l) ∧ MemLp id 2 (q l)}
    {out : Measure ((Fin L → Fin p → ℝ) × (Fin n → ℝ)) ×
        Set (Measure (Fin L → Fin p → ℝ)) × (Factors → EReal) × (ℝ → Set (Finset (Fin p))) //
      let joint := out.1
      let family := out.2.1
      let elbo := out.2.2.1
      let credible := out.2.2.2
      let selector := (multinomial 1 w.weight w.weight_nonneg w.sum_weight).toMeasure
      let g := fun l => (selector.prod (gaussianReal 0 (v₀ l))).map
        (fun z j => (z.1 j : ℝ) * z.2)
      let prior := Measure.pi g
      let noise := Measure.pi fun _ : Fin n => gaussianReal 0 v
      let total := fun b : Fin L → Fin p → ℝ => ∑ l, b l
      let mean := fun b => X *ᵥ total b
      let likelihood := fun b => ∏ i, gaussianPDFReal (mean b i) v (y i)
      let weighted := prior.withDensity fun b => ENNReal.ofReal (likelihood b)
      joint = (prior.prod noise).map (fun z => (z.1, mean z.1 + z.2)) ∧
      (∀ l, ∀ᵐ b ∂g l, {j | b j ≠ 0}.Subsingleton) ∧
      family = {Q | ∃ q : Fin L → Measure (Fin p → ℝ),
        (∀ l, IsProbabilityMeasure (q l)) ∧ Q = Measure.pi q} ∧
      (∀ q : Factors,
        let Q := Measure.pi q.val
        let logJoint : EReal := ↑(∫ b, Real.log (likelihood b) ∂Q)
        elbo q = logJoint - (∑ l, klDiv (q.val l) (g l)).toEReal ∧
        (Q ≪ prior → elbo q = logJoint - (klDiv Q prior).toEReal) ∧
        ((∃ l, klDiv (q.val l) (g l) = ∞) → elbo q = ⊥)) ∧
      (∀ ρ S, S ∈ credible ρ ↔
        ρ ≤ weighted.real {b | ∃ j ∈ S, total b j ≠ 0} / weighted.real Set.univ)}

end MathlibExt.Biology.StatisticalGenetics.FineMapping
