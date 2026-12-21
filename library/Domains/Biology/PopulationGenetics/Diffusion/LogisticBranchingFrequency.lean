/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.GeneralDiffusion
public import Domains.Biology.PopulationGenetics.Diffusion.Generator
public import MathlibExt.Probability.BranchingProcess.LogisticTwoType
import Mathlib.Tactic.FieldSimp

/-!
# The frequency diffusion of two-type logistic branching with equal offspring variances

In the two-type logistic branching process with mutation of Dai Pra and Kern (2026)
(`MathlibExt.Probability.LogisticBranching.rateMeasure`), the limit of the fraction of type `-` on
the time scale `K` has the Gillespie–Wright–Fisher generator
(`MathlibExt.Probability.LogisticBranching.gillespieWrightFisherGenerator`; Kern 2025,
Theorem 7.2, and the proof of Dai Pra and Kern 2026, Theorem 2, whose statement prints a minus sign
in the squared noise coefficient). When both types have the same offspring variance `v`, this
generator is `m + v` times the generator `selectionMutationGenerator α θ₁ θ₂` of the
Wright–Fisher diffusion with genic selection and two-way mutation, for the frequency `x` of type
`-`, with

* scaled selection coefficient `α = -(sp - sm) / (m + v)` of type `-`,
* scaled mutation rates `θ₁ = 2 θp / (m + v)` towards type `-` (from `+` to `-`) and
  `θ₂ = 2 θm / (m + v)` away from it

(`gillespieWrightFisherGenerator_eq_selectionMutationGenerator`). In the units of
`Domains/Biology/README.md`, where `x (1 - x) / 2 · f''` is the neutral generator and mutations
fall on a lineage at rate `θ / 2`, one time unit of the Gillespie–Wright–Fisher generator is
`m + v` units of `selectionMutationGenerator`, which is how `α`, `θ₁` and `θ₂` relate to the
parameters `sp - sm`, `θp` and `θm` of the branching process.

With coalescence rate `1` and killing rate `0`, the generator `dualGenerator 1 0 σ` of the dual
chain is the generator `asgGenerator σ` of the line-counting process of the ancestral selection
graph (`dualGenerator_one_zero`).

## References

* M. Dai Pra and J. Kern, *Multi-type logistic branching processes with selection: frequency
  process and genealogy for large carrying capacities*, Electron. J. Probab. 31 (2026),
  doi:10.1214/26-EJP1592; theorems numbered as in arXiv:2507.12601v1.
* J. Kern, *Scaling limits in interacting particle systems*, PhD thesis, Technische Universität
  Berlin (2025), doi:10.14279/depositonce-23341, Chapter 7.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.Diffusion.LogisticBranchingFrequency

open MathlibExt.Probability.LogisticBranching
open MathlibExt.Biology.PopulationGenetics.Diffusion (asgGenerator selectionMutationGenerator)

/-- **Equal offspring variances give the Wright–Fisher diffusion with selection and mutation.**
For `m + v ≠ 0`, the Gillespie–Wright–Fisher generator with competition parameter `m`, selection
parameters `sp`, `sm`, equal offspring variances `vp = vm = v` and mutation parameters `θp`, `θm`
is `m + v` times the Wright–Fisher generator with genic selection and two-way mutation
`selectionMutationGenerator (-(sp - sm) / (m + v)) (2 θp / (m + v)) (2 θm / (m + v))`, for every
function `f` and every `w`. -/
theorem gillespieWrightFisherGenerator_eq_selectionMutationGenerator (m sp sm v θp θm : ℝ)
    (h : m + v ≠ 0) (f : ℝ → ℝ) (w : ℝ) :
    gillespieWrightFisherGenerator m sp sm v v θp θm f w =
      (m + v) * selectionMutationGenerator (-(sp - sm) / (m + v)) (2 * θp / (m + v))
        (2 * θm / (m + v)) f w := by
  rw [gillespieWrightFisherGenerator, selectionMutationGenerator]
  field_simp
  ring

/-- With coalescence rate `1` and killing rate `0`, the generator `dualGenerator 1 0 σ` is
`asgGenerator σ`: `dualGenerator 1 0 σ f n = asgGenerator σ f n` for every `σ`, `f` and `n`. -/
theorem dualGenerator_one_zero (σ : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    dualGenerator 1 0 σ f n = asgGenerator σ f n := by
  rw [dualGenerator, asgGenerator]
  ring

end Domains.Biology.PopulationGenetics.Diffusion.LogisticBranchingFrequency
