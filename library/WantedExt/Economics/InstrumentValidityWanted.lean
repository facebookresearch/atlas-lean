/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Causality.PotentialOutcomes

@[expose] public section

namespace WantedExt.Economics.InstrumentValidityWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization

/-- IV validity in the local average treatment effect model with binary instrument and treatment,
a Borel outcome domain, and nondegenerate instrument assignment. The defining conditions are
almost-sure exclusion for each treatment, joint independence of the instrument from all potential
treatments and outcomes, and almost-sure monotonicity. Treatment relevance is not required.
The common outcome `Y_d` can be represented by `M.outcome false d`, with almost-sure equality to
`M.outcome true d`.

Source: T. Kitagawa, "A test for instrument validity", Econometrica 83(5), 2043–2063 (2015),
Section 1 ("IV validity for binary Z") and footnote 2, https://doi.org/10.3982/ECTA11974. -/
def_wanted iv_validity (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : PotentialOutcomes Ω)
    (𝒴 : Set ℝ) (h𝒴 : MeasurableSet 𝒴)
    (hY : ∀ (z d : Bool) (ω : Ω), M.outcome z d ω ∈ 𝒴)
    (hZ_pos : 0 < μ (M.instrument ⁻¹' {true}))
    (hZ_lt_one : μ (M.instrument ⁻¹' {true}) < 1) :
    {valid : Prop // valid ↔
      (∀ d : Bool, ∀ᵐ ω ∂μ, M.outcome true d ω = M.outcome false d ω) ∧
      M.Independence μ ∧
      (∀ᵐ ω ∂μ, M.treatment false ω ≤ M.treatment true ω)}

end WantedExt.Economics.InstrumentValidityWanted
