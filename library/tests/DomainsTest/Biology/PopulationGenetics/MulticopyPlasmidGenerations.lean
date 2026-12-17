/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.MulticopyPlasmidGenerations

/-! # Tests for Domains.Biology.PopulationGenetics.MulticopyPlasmidGenerations -/

namespace DomainsTest.Biology.PopulationGenetics.MulticopyPlasmidGenerations

open WantedExt.Biology.MulticopyPlasmidEstablishmentWanted

/-- Generation zero keeps the mutant founders, as a point mass. -/
example (n : ℕ) (birth death : ℕ → ℝ) (founders : Population) :
    generationLaw n birth death 0 founders =
      MeasureTheory.Measure.dirac (founders.filter fun i => 0 < i) := rfl

/-- Establishment is the limit of the nonempty-generation probabilities from one mutant copy. -/
example (n : ℕ) (birth death : ℕ → ℝ) :
    establishmentProb n birth death =
      (⨅ g : ℕ, generationLaw n birth death g [1] {cells | cells ≠ []}).toReal := rfl

end DomainsTest.Biology.PopulationGenetics.MulticopyPlasmidGenerations
