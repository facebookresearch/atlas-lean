/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranchingSubcriticalReduction

/-!
# Tests for the reduction of the subcritical quasi-stationary law to `α = -1/2`

* One type, `α = -1`: the laws of Feller's branching diffusion with growth rate `-1` started at
  `1`, and with growth rate `-1/2` started at `2`, satisfy the hypotheses of
  `quasiStationaryLaplace_subcriticalReduction`, so their Laplace transforms given survival, at `φ`
  and at `φ / 2`, have the same limit whenever both limits exist.
* `α = -1/2`, any number of types and any stochastic `P`: the reduction is the identity, and says
  that two solutions of the same forward equation have the same quasi-stationary Laplace transform.
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix
open scoped NNReal

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.MultitypeBranchingSubcriticalReduction

open WantedExt.Biology.PopulationGenetics.Diffusion.MultitypeBranchingSubcriticalReductionWanted
open MathlibExt.Probability.MultitypeFellerDiffusion
open MathlibExt.Probability.FellerBranchingDiffusion
open Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching

/-! ### One type: Feller's branching diffusion with growth rate `-1` -/

/-- The laws, read on `ℝ^1`, of Feller's branching diffusion with diffusion coefficient `1/2`,
growth rate `r`, started at `x` (`FellerBranchingDiffusion.transitionKernel`). -/
noncomputable def fellerLaws (r : ℝ) (x : ℝ≥0) (t : ℝ) : Measure (Fin 1 → ℝ) :=
  (transitionKernel (1 / 2) r t x).map fun (y : ℝ≥0) (_ : Fin 1) => (y : ℝ)

/-- With one type and `P = 1`, there is no mutation, and the laws of Feller's branching diffusion
solve the forward equation for every overall mutation rate `θ`. -/
theorem solvesForwardEquation_fellerLaws (r : ℝ) (x : ℝ≥0) (θ : ℝ) :
    SolvesForwardEquation (1 / 2) r (mutationRateMatrix θ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => (x : ℝ)) (fellerLaws r x) := by
  have h : mutationRateMatrix θ (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    simp [mutationRateMatrix]
  rw [h]
  exact solvesForwardEquation_transitionKernel (by norm_num) r x

/-- **The reduction for one type with `α = -1`.** The Laplace transform at `φ`, given survival, of
Feller's branching diffusion with growth rate `-1` started at `1`, and that at `φ / 2` of the
diffusion with growth rate `-1/2` started at `2`, have the same limit when both converge. -/
theorem fellerLaws_reduction (φ : Fin 1 → ℝ) (hφ : 0 < φ 0) {ζ ζ' : ℝ}
    (hζ : Tendsto (fun t => survivalLaplace (fellerLaws (-1) 1 t) φ) atTop (𝓝 ζ))
    (hζ' : Tendsto (fun t => survivalLaplace (fellerLaws (-1 / 2) 2 t) (fun i => φ i / 2))
      atTop (𝓝 ζ')) :
    ζ = ζ' := by
  have habs : 2 * |(-1 : ℝ)| = 2 := by norm_num
  have hμ := solvesForwardEquation_fellerLaws (-1) 1 1
  simp only [NNReal.coe_one] at hμ
  have hμ' := solvesForwardEquation_fellerLaws (-1 / 2) 2 (1 / (2 * |(-1 : ℝ)|))
  refine quasiStationaryLaplace_subcriticalReduction (1 : Matrix (Fin 1) (Fin 1) ℝ) (one_mem _)
    (fun _ => 1) (fun _ => zero_le_one) (by simp) (-1) 1 (by norm_num) one_pos
    (fellerLaws (-1) 1) hμ φ (fun i => by fin_cases i; exact hφ) ζ hζ (fellerLaws (-1 / 2) 2)
    ?_ ζ' ?_
  · convert hμ' using 2
    rw [habs, mul_one, NNReal.coe_ofNat]
  · rw [habs]
    exact hζ'

/-! ### `α = -1/2`: uniqueness of the quasi-stationary Laplace transform -/

/-- **For `α = -1/2` the reduction is a uniqueness statement.** For any number of types, any
stochastic `P`, any `θ > 0` and any starting point `x₀` in the simplex, two solutions of the same
forward equation (diffusion coefficient `1/2`, growth parameter `-1/2`, mutation rate matrix
`½ θ (P - 1)`) whose Laplace transforms at `φ` given survival converge have the same limit. -/
theorem quasiStationaryLaplace_unique {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (hP : P ∈ rowStochastic ℝ (Fin d)) (x₀ : Fin d → ℝ) (hx₀_nonneg : ∀ i, 0 ≤ x₀ i)
    (hx₀_sum : ∑ i, x₀ i = 1) (θ : ℝ) (hθ : 0 < θ) (μ μ' : ℝ → Measure (Fin d → ℝ))
    (hμ : SolvesForwardEquation (1 / 2) (-1 / 2) (mutationRateMatrix θ P) x₀ μ)
    (hμ' : SolvesForwardEquation (1 / 2) (-1 / 2) (mutationRateMatrix θ P) x₀ μ')
    (φ : Fin d → ℝ) (hφ : ∀ i, 0 < φ i) {ζ ζ' : ℝ}
    (hζ : Tendsto (fun t => survivalLaplace (μ t) φ) atTop (𝓝 ζ))
    (hζ' : Tendsto (fun t => survivalLaplace (μ' t) φ) atTop (𝓝 ζ')) :
    ζ = ζ' := by
  have habs : 2 * |(-1 / 2 : ℝ)| = 1 := by norm_num [abs_of_neg]
  refine quasiStationaryLaplace_subcriticalReduction P hP x₀ hx₀_nonneg hx₀_sum (-1 / 2) θ
    (by norm_num) hθ μ hμ φ hφ ζ hζ μ' ?_ ζ' ?_
  · rw [habs]
    simpa using hμ'
  · rw [habs]
    simpa using hζ'

/-- The two-type instance with mutation between the types, `P = !![0, 1; 1, 0]`: the
quasi-stationary Laplace transform with `α = -1/2` does not depend on the solution of the forward
equation. -/
example (x₀ : Fin 2 → ℝ) (hx₀_nonneg : ∀ i, 0 ≤ x₀ i) (hx₀_sum : ∑ i, x₀ i = 1)
    (μ μ' : ℝ → Measure (Fin 2 → ℝ))
    (hμ : SolvesForwardEquation (1 / 2) (-1 / 2) (mutationRateMatrix 2 !![0, 1; 1, 0]) x₀ μ)
    (hμ' : SolvesForwardEquation (1 / 2) (-1 / 2) (mutationRateMatrix 2 !![0, 1; 1, 0]) x₀ μ')
    {ζ ζ' : ℝ}
    (hζ : Tendsto (fun t => survivalLaplace (μ t) (fun _ => 1)) atTop (𝓝 ζ))
    (hζ' : Tendsto (fun t => survivalLaplace (μ' t) (fun _ => 1)) atTop (𝓝 ζ')) :
    ζ = ζ' := by
  have hP : !![(0 : ℝ), 1; 1, 0] ∈ rowStochastic ℝ (Fin 2) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_⟩ <;> fin_cases i <;> try fin_cases j
    all_goals simp
  exact quasiStationaryLaplace_unique _ hP x₀ hx₀_nonneg hx₀_sum 2 two_pos μ μ' hμ hμ'
    (fun _ => 1) (fun _ => one_pos) hζ hζ'

end DomainsTest.Biology.PopulationGenetics.Diffusion.MultitypeBranchingSubcriticalReduction
