/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.FreeBindingSiteOffspring

open MathlibExt.Probability

namespace DomainsTest.Biology.Epidemiology.FreeBindingSiteOffspringTest

open Domains.Biology.Epidemiology.BindingSiteBranchingProcess
open Domains.Biology.Epidemiology.FreeBindingSiteOffspring

example {μ σ β ρ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β) (hρ : 0 < ρ) :
    lifecycleOffspringLaw μ σ β ρ (freeSiteFractionRoot ρ σ) =
      offspringLaw β σ μ (freeSiteFractionRoot ρ σ) := by
  have hF := freeSiteFractionRoot_spec hρ hσ
  exact lifecycleOffspringLaw_eq hμ hσ hβ hρ hF.1.1 hF.1.2 hF.2

example {μ σ β ρ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β) (hρ : 0 < ρ) :
    GaltonWatson.mean (offspringLaw β σ μ (freeSiteFractionRoot ρ σ)) =
      ENNReal.ofReal (offspringMeanFormula β σ μ (freeSiteFractionRoot ρ σ)) := by
  have hF := freeSiteFractionRoot_spec hρ hσ
  exact mean_offspringLaw hμ hσ hβ hF.1.2

example {μ σ β ρ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β) (hρ : 0 < ρ) :
    GaltonWatson.extinctionProb
        (lifecycleOffspringLaw μ σ β ρ (freeSiteFractionRoot ρ σ)) =
      minorOutbreakProb β σ μ (freeSiteFractionRoot ρ σ) := by
  have hF := freeSiteFractionRoot_spec hρ hσ
  exact extinctionProb_lifecycleOffspringLaw hμ hσ hβ hρ hF.1.1 hF.1.2 hF.2

#print axioms lifecycleOffspringLaw_eq
#print axioms extinctionProb_offspringLaw
#print axioms extinctionProb_lifecycleOffspringLaw
#print axioms individualExtinctionProbability_comparison
#lint only unusedArguments in Domains.Biology.Epidemiology.FreeBindingSiteOffspring

end DomainsTest.Biology.Epidemiology.FreeBindingSiteOffspringTest
