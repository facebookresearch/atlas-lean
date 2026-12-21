/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.Generator
public import Domains.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess

/-!
# Martingale problem for the Wright–Fisher diffusion with selection and two-way mutation

With time in units of `2N` generations, scaled genic selection `α = 2Ns` and scaled mutation
rates `θ₁ = 4Nu₁` (towards the counted allele) and `θ₂ = 4Nu₂` (away from it), the Wright–Fisher
diffusion with selection and two-way mutation is specified by the martingale problem of Stroock
and Varadhan for the generator `selectionMutationGenerator α θ₁ θ₂`,

`(L f)(x) = x (1 - x) / 2 · f''(x) + (α x (1 - x) + (θ₁ (1 - x) - θ₂ x) / 2) · f'(x)`:

a continuous `[0, 1]`-valued process `X`, adapted to a filtration `ℱ` indexed by `t : ℝ≥0`, such
that for every `C²` test function `f` the process `f (X t) - f (X 0) - ∫₀ᵗ (L f) (X s) ds` is an
`ℱ`-martingale (`IsSelectionMutationSolution`). This is the selection-only notion
`KimuraFixationProcess.IsWrightFisherSolution` with the mutation drift added; for
`θ₁ = θ₂ = 0` the two coincide (`isSelectionMutationSolution_zero_zero_iff`).

## Main definitions

* `IsSelectionMutationSolution`: the martingale problem.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley
  (1986), ch. 4 (martingale problems) and ch. 10 (Wright–Fisher diffusions).
* D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Springer (1979).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace Domains.Biology.PopulationGenetics.Diffusion

open MathlibExt.Biology.PopulationGenetics.Diffusion (selectionMutationGenerator
  selectionMutationGenerator_zero_zero)
open MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
  (IsWrightFisherSolution)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `X` solves the **martingale problem for the Wright–Fisher diffusion with genic selection
`α` and two-way mutation `θ₁`, `θ₂`** (time in units of `2N` generations, `α = 2Ns`,
`θ₁ = 4Nu₁` towards the counted allele and `θ₂ = 4Nu₂` away from it) with respect to the
filtration `ℱ` and the measure `μ`: `X` takes values in `[0, 1]` and has continuous paths at
every sample point, is adapted to `ℱ`, and for every `C²` function `f : ℝ → ℝ` the process
`f (X t) - f (X 0) - ∫₀ᵗ selectionMutationGenerator α θ₁ θ₂ f (X s) ds` is an `ℱ`-martingale
under `μ`, where `selectionMutationGenerator α θ₁ θ₂ f x` is
`x (1 - x) / 2 · f''(x) + (α x (1 - x) + (θ₁ (1 - x) - θ₂ x) / 2) · f'(x)`.
The definition asserts neither that a solution exists nor that it is unique. -/
def IsSelectionMutationSolution (α θ₁ θ₂ : ℝ) (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ t ω, X t ω ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ ω, Continuous fun t => X t ω) ∧
    StronglyAdapted ℱ X ∧
    ∀ f : ℝ → ℝ, ContDiff ℝ 2 f →
      Martingale (fun t ω => f (X t ω) - f (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), selectionMutationGenerator α θ₁ θ₂ f (X (Real.toNNReal s) ω))
        ℱ μ

-- Without mutation the martingale problem is the selection-only one,
-- `KimuraFixationProcess.IsWrightFisherSolution α`, on the same filtered space.
theorem isSelectionMutationSolution_zero_zero_iff {α : ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {μ : Measure Ω} {X : ℝ≥0 → Ω → ℝ} :
    IsSelectionMutationSolution α 0 0 ℱ μ X ↔ IsWrightFisherSolution α ℱ μ X := by
  simp only [IsSelectionMutationSolution, IsWrightFisherSolution,
    selectionMutationGenerator_zero_zero]

end Domains.Biology.PopulationGenetics.Diffusion
