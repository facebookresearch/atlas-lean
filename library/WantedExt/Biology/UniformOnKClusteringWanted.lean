/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.UniformOnKClusteringDefs
public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Order.Partition.Finpartition
public import MathlibExt.Probability.Distributions.Dirichlet

@[expose] public section

namespace WantedExt.Biology.UniformOnKClusteringWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- For positive Dirichlet parameters `α` and counts `q`,
`∫ ∏ₐ θₐ ^ qₐ dDir(α)(θ) = B(α + q) / B(α)`, where `B` is the multivariate Beta function
`multiBeta`. -/
theorem siteIntegral_eq_multiBeta {m : ℕ} (α : Fin (m + 1) → ℝ)
    (q : Fin (m + 1) → ℕ) (hα : ∀ a, 0 < α a) :
    (∫⁻ θ, ∏ a, ENNReal.ofReal (θ a) ^ q a ∂dirichletMeasure α) =
      ENNReal.ofReal (multiBeta (fun a ↦ α a + q a) / multiBeta α) := by
  have : IsProbabilityMeasure (dirichletMeasure (fun a ↦ α a + q a)) :=
    isProbabilityMeasure_dirichletMeasure (fun a ↦ by have := hα a; positivity)
  have h := congrArg (fun μ : Measure (Fin (m + 1) → ℝ) ↦ μ Set.univ)
    (withDensity_prod_pow_dirichletMeasure hα q)
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_apply, measure_univ, smul_eq_mul, mul_one] using h


end WantedExt.Biology.UniformOnKClusteringWanted
