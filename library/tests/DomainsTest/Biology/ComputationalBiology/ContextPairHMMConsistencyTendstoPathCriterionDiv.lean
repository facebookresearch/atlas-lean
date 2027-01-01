/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.ContextPairHMMConsistencyTendstoPathCriterionDiv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.NormNum

/-!
# Convergence of the normalized criterion: examples

The examples check that the parameter set `Θ₀` is not empty over the binary alphabet, by a
parameter with uniform transitions, uniform gap laws, a match law favouring equal letters and a
context kernel favouring them more, and derive two consequences of
`WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted.tendsto_pathCriterion_div`:
the normalized criterion converges in probability, and the limit is determined by the
expectations.

Source: A. Arribas-Gil and C. Matias, arXiv:1107.2798 (2011), Section 3, Theorem, part i).
-/

namespace DomainsTest.Biology.ComputationalBiology
namespace ContextPairHMMConsistencyTendstoPathCriterionDiv

open MeasureTheory Filter Topology
open Cslib.Bioinformatics.HMM Cslib.Bioinformatics.HMM.ContextPairHMM
open WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted

/-- A parameter over the binary alphabet: uniform transitions and gap laws, a match law with
weight `3/8` on equal letters, and a context kernel with weight `7/16` on equal letters. -/
private noncomputable def θBool : Param Bool where
  trans _ _ := 1 / 3
  f _ := 1 / 2
  g _ := 1 / 2
  h a b := if a = b then 3 / 8 else 1 / 8
  hCtx a b _ _ := if a = b then 7 / 16 else 1 / 16

/-- The binary parameter lies in `Θ₀`: it is stochastic, identifiable and positive. -/
example : InThetaZero θBool := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s; norm_num [θBool]
  · norm_num [θBool]
  · norm_num [θBool]
  · norm_num [θBool]
  · intro c d; norm_num [θBool]
  · exact ⟨true, true, by norm_num [θBool]⟩
  · exact ⟨true, true, true, true, by norm_num [θBool]⟩
  · exact ⟨true, true, true, true, by norm_num [θBool]⟩
  · intro s t; norm_num [θBool]
  · intro a; norm_num [θBool]
  · intro b; norm_num [θBool]
  · intro a b; by_cases hab : a = b <;> simp [θBool, hab]
  · intro a b c d; by_cases hab : a = b <;> simp [θBool, hab]

/-- **Convergence in probability.** Under the hypotheses of `tendsto_pathCriterion_div`, the
normalized criterion `t⁻¹ w_t(θ)` converges in probability to the limit `w`. -/
example {α : Type*} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {θ₀ θ : Param α} (h₀ : InThetaZero θ₀) (hθ : InThetaZero θ)
    {e : Ω → ℕ → PairState} {x y : Ω → ℕ → α} (hlaw : IsPathLaw θ₀ P e x y) :
    ∃ w : ℝ, TendstoInMeasure P (fun (t : ℕ) ω => θ.pathCriterion (e ω) (x ω) (y ω) t / t)
      atTop fun _ => w := by
  obtain ⟨w, hint, -, hae, -⟩ := tendsto_pathCriterion_div P h₀ hθ hlaw
  exact ⟨w, tendstoInMeasure_of_tendsto_ae
    (fun t => ((hint t).div_const _).aestronglyMeasurable) hae⟩

/-- **The limit is the limit of the expectations.** Any `w'` that is the limit of the normalized
expectations `t⁻¹ E w_t(θ)` is also the almost sure limit of `t⁻¹ w_t(θ)`. -/
example {α : Type*} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {θ₀ θ : Param α} (h₀ : InThetaZero θ₀) (hθ : InThetaZero θ)
    {e : Ω → ℕ → PairState} {x y : Ω → ℕ → α} (hlaw : IsPathLaw θ₀ P e x y) {w' : ℝ}
    (hw' : Tendsto (fun t : ℕ => (∫ ω, θ.pathCriterion (e ω) (x ω) (y ω) t ∂P) / t) atTop
      (𝓝 w')) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => θ.pathCriterion (e ω) (x ω) (y ω) t / t) atTop (𝓝 w') := by
  obtain ⟨w, -, hexp, hae, -⟩ := tendsto_pathCriterion_div P h₀ hθ hlaw
  rwa [tendsto_nhds_unique hw' hexp]

end ContextPairHMMConsistencyTendstoPathCriterionDiv
end DomainsTest.Biology.ComputationalBiology
