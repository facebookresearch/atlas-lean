/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Defs

/-!
# Posterior sampling preserves the conditional model law

Two random models with a common regular conditional law given a sub-σ-algebra have the same
conditional expectation, given that sub-σ-algebra, of every bounded function of the outcome and
the model that is measurable for the product of the sub-σ-algebra and the σ-algebra of models.
A model drawn from the posterior of another model given some information is the main example.
-/

public section

namespace ProbabilityTheory

open MeasureTheory

/-- **Posterior sampling preserves the conditional model law.** Let `P` be a probability measure
on `Ω`, let `m ≤ mΩ` be a sub-σ-algebra, and let `X Y : Ω → E` be measurable random models. Let
`κ` be a Markov kernel from `Ω`, with the σ-algebra `m`, to `E` that is a common regular
conditional law of `X` and `Y` given `m`: for every measurable set `B ⊆ E`, the function
`ω ↦ (κ ω B).toReal` is almost surely equal to the conditional expectation given `m` of the
indicator of `X ∈ B`, and also to that of the indicator of `Y ∈ B`. Then for every bounded
function `g : Ω × E → ℝ` that is measurable for the product of `m` and the σ-algebra of `E`, the
conditional expectations given `m` of `ω ↦ g (ω, X ω)` and of `ω ↦ g (ω, Y ω)` are almost surely
equal, and the two functions have the same expectation. The models need not be conditionally
independent.

Source: the ATLAS roadmap page *Posterior sampling preserves the conditional model law*, for this
formulation; I. Osband, D. Russo and B. Van Roy, *(More) Efficient Reinforcement Learning via
Posterior Sampling*, arXiv:1306.0940v5 (2013), §4, Lemma 1, equation (2) and the remark after it
on expectations (p. 5); published at NeurIPS 2013 (not read; unverified). -/
theorem_wanted condExp_comp_ae_eq_of_condLaw_eq {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    {mE : MeasurableSpace E} {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {X Y : Ω → E} (hX : Measurable X) (hY : Measurable Y)
    (κ : Kernel[m] Ω E) [IsMarkovKernel κ]
    (hκX : ∀ B : Set E, MeasurableSet B →
      (fun ω ↦ (κ ω B).toReal) =ᵐ[P] P[(X ⁻¹' B).indicator fun _ ↦ (1 : ℝ) | m])
    (hκY : ∀ B : Set E, MeasurableSet B →
      (fun ω ↦ (κ ω B).toReal) =ᵐ[P] P[(Y ⁻¹' B).indicator fun _ ↦ (1 : ℝ) | m])
    (g : Ω × E → ℝ) (hg : Measurable[m.prod mE] g) (hgb : ∃ C : ℝ, ∀ z, |g z| ≤ C) :
    P[fun ω ↦ g (ω, X ω) | m] =ᵐ[P] P[fun ω ↦ g (ω, Y ω) | m] ∧
      ∫ ω, g (ω, X ω) ∂P = ∫ ω, g (ω, Y ω) ∂P

end ProbabilityTheory
