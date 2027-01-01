/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.StateDependentGaltonWatson

/-!
# Tests for state-dependent multitype Galton–Watson processes and immigration

The two transition kernels are Markov kernels for offspring and immigration laws that are
probability measures. The state-dependent kernel sends the zero generation to the Dirac mass at
`0`. With no immigration, the immigration kernel is the state-dependent kernel of
state-independent offspring laws.
-/

namespace MathlibExtTest.Probability.BranchingProcess.StateDependentGaltonWatson

open MeasureTheory ProbabilityTheory MathlibExt.Probability.MultitypeGaltonWatson

variable {ι : Type*} [Fintype ι]

/-- For offspring laws `ν i z` that are probability measures, `stateDependentKernel ν` is a
Markov kernel. -/
example (ν : ι → (ι → ℕ) → Measure (ι → ℕ)) [∀ i z, IsProbabilityMeasure (ν i z)] :
    IsMarkovKernel (stateDependentKernel ν) :=
  inferInstance

/-- For offspring laws `ν i` and an immigration law `ρ` that are probability measures,
`immigrationKernel ν ρ` is a Markov kernel. -/
example (ν : ι → Measure (ι → ℕ)) (ρ : Measure (ι → ℕ)) [∀ i, IsProbabilityMeasure (ν i)]
    [IsProbabilityMeasure ρ] : IsMarkovKernel (immigrationKernel ν ρ) :=
  inferInstance

/-- For any offspring laws `ν i z`, the state-dependent kernel sends the zero generation to the
Dirac mass at `0`. -/
example (ν : ι → (ι → ℕ) → Measure (ι → ℕ)) : stateDependentKernel ν 0 = Measure.dirac 0 := by
  rw [stateDependentKernel_apply, offspringSum]
  have : IsEmpty (Σ j : ι, Fin ((0 : ι → ℕ) j)) := ⟨fun p => p.2.elim0⟩
  rw [Measure.pi_of_empty, Measure.map_dirac' (measurable_of_countable _)]
  simp

/-- With no immigration (the immigration law `δ_0`), the immigration kernel of offspring laws
`ν i` that are probability measures is the state-dependent kernel of the offspring laws
`ν i z = ν i`. -/
example (ν : ι → Measure (ι → ℕ)) [∀ i, IsProbabilityMeasure (ν i)] :
    immigrationKernel ν (Measure.dirac 0) = stateDependentKernel fun i _ => ν i := by
  ext1 z
  rw [immigrationKernel_apply, stateDependentKernel_apply, Measure.conv_dirac]
  simp

end MathlibExtTest.Probability.BranchingProcess.StateDependentGaltonWatson
