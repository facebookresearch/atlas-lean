/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Kernel.Basic
public import MathlibExt.Probability.BranchingProcess.MultitypeGaltonWatson

/-!
# State-dependent multitype Galton–Watson processes and immigration

A multitype Galton–Watson process with a finite set `ι` of types is a Markov chain on the
generation vectors `z : ι → ℕ`, whose entry `z i` counts the individuals of type `i`. In a
state-dependent process the offspring law of a type-`i` individual is a law `ν i z` on `ι → ℕ`
that may depend on the current generation `z`; given the generation `z`, the next generation is
the sum of independent offspring vectors, one for each individual, with law
`offspringSum (fun i => ν i z) z`. In a process with immigration the offspring laws `ν i` do not
depend on the state, and an independent immigration vector with law `ρ` is added to every new
generation.

## Main definitions

* `stateDependentKernel ν`: the transition kernel of the state-dependent multitype Galton–Watson
  process with offspring laws `ν`.
* `immigrationKernel ν ρ`: the transition kernel of the multitype Galton–Watson process with
  offspring laws `ν` and immigration law `ρ`.

## References

* [E. Adam, *Criterion for unlimited growth of critical multidimensional stochastic models*
  (§3.1 and §3.2)][adam2016unlimited]
-/

public section

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability.MultitypeGaltonWatson

variable {ι : Type*} [Fintype ι]

/-- **Transition kernel of a state-dependent multitype Galton–Watson process.** For offspring
laws `ν i z`, the law of the offspring vector of an individual of type `i` when the current
generation is `z : ι → ℕ`, the kernel sending `z` to `offspringSum (fun i => ν i z) z`: the law of
the sum of independent offspring vectors, one for each of the `z i` individuals of each type `i`,
the one of an individual of type `i` with law `ν i z`.

Source: [E. Adam, *Criterion for unlimited growth of critical multidimensional stochastic models*
(§3.2, the definition of state-dependent multitype Galton–Watson processes)][adam2016unlimited]. -/
noncomputable def stateDependentKernel (ν : ι → (ι → ℕ) → Measure (ι → ℕ)) :
    Kernel (ι → ℕ) (ι → ℕ) :=
  Kernel.ofFunOfCountable fun z => offspringSum (fun i => ν i z) z

/-- The kernel `stateDependentKernel ν` sends a generation `z` to
`offspringSum (fun i => ν i z) z`. -/
theorem stateDependentKernel_apply (ν : ι → (ι → ℕ) → Measure (ι → ℕ)) (z : ι → ℕ) :
    stateDependentKernel ν z = offspringSum (fun i => ν i z) z := by
  rw [stateDependentKernel]
  rfl

/-- The transition kernel `stateDependentKernel ν` is a Markov kernel when every offspring law
`ν i z` is a probability measure. -/
instance isMarkovKernel_stateDependentKernel (ν : ι → (ι → ℕ) → Measure (ι → ℕ))
    [∀ i z, IsProbabilityMeasure (ν i z)] : IsMarkovKernel (stateDependentKernel ν) :=
  ⟨fun z => by
    rw [stateDependentKernel_apply]
    exact isProbabilityMeasure_offspringSum _ z⟩

/-- **Transition kernel of a multitype Galton–Watson process with immigration.** For offspring
laws `ν i`, the law of the offspring vector of an individual of type `i`, and an immigration law
`ρ` on `ι → ℕ`, the kernel sending a generation `z : ι → ℕ` to the convolution
`offspringSum ν z ∗ ρ`: the law of the sum of the total offspring of `z` and an independent
immigration vector with law `ρ`.

Source: [E. Adam, *Criterion for unlimited growth of critical multidimensional stochastic models*
(§3.1, the definition of multitype Galton–Watson processes with immigration)][adam2016unlimited]. -/
noncomputable def immigrationKernel (ν : ι → Measure (ι → ℕ)) (ρ : Measure (ι → ℕ)) :
    Kernel (ι → ℕ) (ι → ℕ) :=
  Kernel.ofFunOfCountable fun z => offspringSum ν z ∗ ρ

/-- The kernel `immigrationKernel ν ρ` sends a generation `z` to `offspringSum ν z ∗ ρ`. -/
theorem immigrationKernel_apply (ν : ι → Measure (ι → ℕ)) (ρ : Measure (ι → ℕ)) (z : ι → ℕ) :
    immigrationKernel ν ρ z = offspringSum ν z ∗ ρ := by
  rw [immigrationKernel]
  rfl

/-- The transition kernel `immigrationKernel ν ρ` is a Markov kernel when every offspring law
`ν i` and the immigration law `ρ` are probability measures. -/
instance isMarkovKernel_immigrationKernel (ν : ι → Measure (ι → ℕ)) (ρ : Measure (ι → ℕ))
    [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure ρ] :
    IsMarkovKernel (immigrationKernel ν ρ) :=
  ⟨fun z => by
    rw [immigrationKernel_apply]
    infer_instance⟩

end MathlibExt.Probability.MultitypeGaltonWatson
