/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.MemoryDrivenSVQIExistsIsLocallyAsymptoticallyStableEndemic

/-!
# Tests for the stability of the endemic equilibrium for small behavioral sensitivities

This module exercises `exists_isLocallyAsymptoticallyStable_endemic`, in the namespace
`WantedExt.Biology.Epidemiology.MemoryDrivenSVQIWanted`, on `twoEquilibriaParams` (`R₀ = 9`),
which has exactly two endemic equilibria at its own sensitivities `q₁ = 50`, `q₂ = 27`, with the
uniform kernel on `(1, 3)` (window `1 + 2`). Below the threshold, here also at the distinct
sensitivities `η / 2` and `η / 3`, the model has exactly one endemic equilibrium; it has positive
prevalence, it is Lyapunov stable, and it attracts every solution whose history is close enough
to it.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.MemoryDrivenSVQIExistsIsLocallyAsymptoticallyStableEndemic

open Filter
open scoped Topology
open Domains.Biology.Epidemiology.MemoryDrivenSVQI
open MathlibExt.Dynamics.DelayEquilibriumStability
open WantedExt.Biology.Epidemiology.MemoryDrivenSVQIWanted

/-- The threshold for `twoEquilibriaParams` with the uniform kernel on `(1, 3)`. -/
private theorem threshold :
    ∃ η > 0, ∀ q₁ q₂ : ℝ, 0 < q₁ → q₁ < η → 0 < q₂ → q₂ < η →
      ∃ x, {y | IsEndemicEquilibrium { twoEquilibriaParams with q₁ := q₁, q₂ := q₂ } y} = {x} ∧
        IsLocallyAsymptoticallyStable
          (IsSolution { twoEquilibriaParams with q₁ := q₁, q₂ := q₂ } (uniformKernel 1 2)
            (1 + 2)) x :=
  exists_isLocallyAsymptoticallyStable_endemic twoEquilibriaParams_admissible
    (by rw [reproductionNumber_twoEquilibriaParams]; norm_num)
    (isMemoryKernel_uniformKernel (by norm_num) (by norm_num))

/-- At its own sensitivities the parameters have two endemic equilibria, so the smallness of the
sensitivities is what makes the equilibrium unique. -/
example : {x | IsEndemicEquilibrium twoEquilibriaParams x}.encard = 2 :=
  encard_setOf_isEndemicEquilibrium_twoEquilibriaParams

/-- Below the threshold, at the distinct sensitivities `η / 2` and `η / 3`, there is exactly one
endemic equilibrium and it is locally asymptotically stable. -/
example : ∃ η > 0, ∃! x,
    IsEndemicEquilibrium { twoEquilibriaParams with q₁ := η / 2, q₂ := η / 3 } x ∧
      IsLocallyAsymptoticallyStable
        (IsSolution { twoEquilibriaParams with q₁ := η / 2, q₂ := η / 3 } (uniformKernel 1 2)
          (1 + 2)) x := by
  obtain ⟨η, hη, h⟩ := threshold
  obtain ⟨x, hset, hlas⟩ := h (η / 2) (η / 3) (by positivity) (by linarith) (by positivity)
    (by linarith)
  refine ⟨η, hη, x, ⟨?_, hlas⟩, fun y hy => ?_⟩
  · have hx : x ∈ {y | IsEndemicEquilibrium
        { twoEquilibriaParams with q₁ := η / 2, q₂ := η / 3 } y} := by
      rw [hset]
      exact Set.mem_singleton x
    exact hx
  · have hy' : y ∈ {y | IsEndemicEquilibrium
        { twoEquilibriaParams with q₁ := η / 2, q₂ := η / 3 } y} := hy.1
    rw [hset] at hy'
    exact hy'

/-- Below the threshold the set of endemic equilibria has exactly one element, and its
prevalence is positive. -/
example : ∃ η > 0, ∀ q₁ q₂ : ℝ, 0 < q₁ → q₁ < η → 0 < q₂ → q₂ < η →
    {y | IsEndemicEquilibrium { twoEquilibriaParams with q₁ := q₁, q₂ := q₂ } y}.encard = 1 ∧
      ∃ x, IsEndemicEquilibrium { twoEquilibriaParams with q₁ := q₁, q₂ := q₂ } x ∧
        0 < x 3 := by
  obtain ⟨η, hη, h⟩ := threshold
  refine ⟨η, hη, fun q₁ q₂ h1 h2 h3 h4 => ?_⟩
  obtain ⟨x, hset, -⟩ := h q₁ q₂ h1 h2 h3 h4
  have hx : x ∈ {y | IsEndemicEquilibrium { twoEquilibriaParams with q₁ := q₁, q₂ := q₂ } y} := by
    rw [hset]
    exact Set.mem_singleton x
  exact ⟨by rw [hset, Set.encard_singleton], x, hx, hx.2⟩

/-- Lyapunov stability below the threshold: solutions whose history stays within `δ` of the
equilibrium stay within `ε` of it. -/
example : ∃ η > 0, ∀ q₁ q₂ : ℝ, 0 < q₁ → q₁ < η → 0 < q₂ → q₂ < η →
    ∃ x, IsEndemicEquilibrium { twoEquilibriaParams with q₁ := q₁, q₂ := q₂ } x ∧
      ∀ ε > 0, ∃ δ > 0, ∀ u : ℝ → Fin 4 → ℝ,
        IsSolution { twoEquilibriaParams with q₁ := q₁, q₂ := q₂ } (uniformKernel 1 2) (1 + 2)
          u → (∀ s ≤ 0, dist (u s) x < δ) → ∀ t, 0 ≤ t → dist (u t) x < ε := by
  obtain ⟨η, hη, h⟩ := threshold
  refine ⟨η, hη, fun q₁ q₂ h1 h2 h3 h4 => ?_⟩
  obtain ⟨x, hset, hlas⟩ := h q₁ q₂ h1 h2 h3 h4
  have hx : x ∈ {y | IsEndemicEquilibrium { twoEquilibriaParams with q₁ := q₁, q₂ := q₂ } y} := by
    rw [hset]
    exact Set.mem_singleton x
  exact ⟨x, hx, hlas.1⟩

/-- Attractivity below the threshold: every solution whose history is close enough to the
equilibrium converges to it. -/
example : ∃ η > 0, ∀ q₁ q₂ : ℝ, 0 < q₁ → q₁ < η → 0 < q₂ → q₂ < η →
    ∃ x, IsEndemicEquilibrium { twoEquilibriaParams with q₁ := q₁, q₂ := q₂ } x ∧
      ∃ δ > 0, ∀ u : ℝ → Fin 4 → ℝ,
        IsSolution { twoEquilibriaParams with q₁ := q₁, q₂ := q₂ } (uniformKernel 1 2) (1 + 2)
          u → (∀ s ≤ 0, dist (u s) x < δ) → Tendsto u atTop (𝓝 x) := by
  obtain ⟨η, hη, h⟩ := threshold
  refine ⟨η, hη, fun q₁ q₂ h1 h2 h3 h4 => ?_⟩
  obtain ⟨x, hset, hlas⟩ := h q₁ q₂ h1 h2 h3 h4
  have hx : x ∈ {y | IsEndemicEquilibrium { twoEquilibriaParams with q₁ := q₁, q₂ := q₂ } y} := by
    rw [hset]
    exact Set.mem_singleton x
  exact ⟨x, hx, hlas.2⟩

end DomainsTest.Biology.Epidemiology.MemoryDrivenSVQIExistsIsLocallyAsymptoticallyStableEndemic
