/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.TypeGraphHittingTimeAeTendstoPopulation
import Mathlib.Tactic.NormNum

/-!
# Growth along a path of three types

The root divides at rate two and dies at rate one. It seeds an intermediate type of
fitness zero at rate three. Both limits use the same random variable, and the second
limit is three times the first.
-/

namespace DomainsTest.Biology.CancerGenomics.TypeGraphHittingTimeAeTendstoPopulation

open MeasureTheory ProbabilityTheory Filter Real Topology
open Domains.Biology.CancerGenomics.TypeGraphHittingTime
open WantedExt.Biology.CancerGenomics.TypeGraphHittingTimeWanted

private noncomputable def chain : Model (Fin 3) :=
  pathModel 1 (fun i => if i = 0 then 2 else 1) (fun _ => 1) (fun _ => 3)

private lemma chainAssumptions : chain.Assumptions := by
  constructor
  · exact Digraph.pathGraph_isAcyclic 2
  · decide
  · norm_num [chain, pathModel, Model.rootFitness, Model.fitness]
  · intro x hx _
    have h : x ≠ (0 : Fin 3) := hx
    norm_num [chain, pathModel, Model.rootFitness, Model.fitness, h]

example : ∃ W, HasLaw W (binomialErlangMeasure 2 (1 / 2) (1 / 2)) chain.inputMeasure ∧
    ∀ᵐ ω ∂chain.inputMeasure,
      Tendsto (fun t : ℝ => exp (-t) * (chain.population 2 ω t 0 : ℝ)) atTop (𝓝 (W ω)) ∧
      Tendsto (fun t : ℝ => exp (-t) * (chain.population 2 ω t 1 : ℝ)) atTop (𝓝 (W ω * 3)) := by
  have hs : ∀ y, ¬ chain.graph.Adj chain.target y := by
    intro y
    change y.val ≠ 2 + 1
    omega
  have hf : chain.rootFitness = 1 := by
    norm_num [chain, pathModel, Model.rootFitness, Model.fitness]
  have hb : (chain.birth chain.root : ℝ) = 2 := by norm_num [chain, pathModel]
  have h₀ : chain.growthAmplitude 0 = 1 := by simp [Model.growthAmplitude, chain, pathModel]
  have h₁ : chain.growthAmplitude 1 = 3 := by
    unfold chain
    rw [Model.growthAmplitude_pathModel]
    norm_num
  obtain ⟨W, hW, hlim⟩ := ae_tendsto_population chain chainAssumptions hs 2
  refine ⟨W, by simpa only [hf, hb] using hW, ?_⟩
  filter_upwards [hlim] with ω hω
  constructor
  · simpa only [hf, h₀, one_mul, mul_one] using hω 0 (by decide)
  · simpa only [hf, h₁, one_mul] using hω 1 (by decide)

end DomainsTest.Biology.CancerGenomics.TypeGraphHittingTimeAeTendstoPopulation
