/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.ScottishBook186

namespace MathlibExt.Analysis.FunctionalAnalysis.ScottishBook186Wanted.Tests

open MeasureTheory

private noncomputable abbrev μ := volume.restrict (Set.Icc (0 : ℝ) 1)

-- The same system gives a normalized orthogonal pair, separates nonzero inputs,
-- and has unbounded partial sums for the constant function one.
example : ∃ φ : ℕ → ℝ → ℝ,
    AEStronglyMeasurable (φ 0) μ ∧ MemLp (φ 1) 2 μ ∧
    (∫ x, φ 0 x * φ 0 x ∂μ) = 1 ∧ (∫ x, φ 0 x * φ 1 x ∂μ) = 0 ∧
    (∀ g : ℝ → ℝ, MemLp g 2 μ → ¬ g =ᵐ[μ] 0 →
      ∃ i, (∫ x, g x * φ i x ∂μ) ≠ 0) ∧
    ∀ᵐ t ∂μ, ∀ M : ℝ, ∃ N : ℕ, M < |∑ i ∈ Finset.range N, (∫ x, φ i x ∂μ) * φ i t| := by
  obtain ⟨φ, hm, ho, hc, hd⟩ := banach186_orthonormal_system_divergent_ae
  refine ⟨φ, (hm 0).1, (hm 1).2, ?_, ?_, ?_, ?_⟩
  · simpa [μ] using ho 0 0
  · simpa [μ] using ho 0 1
  · intro g hg hn
    by_contra! hz
    exact hn (hc g hg hz)
  · rw [μ, ae_restrict_iff' measurableSet_Icc]
    simpa using hd (1 : C(ℝ, ℝ)) ⟨1, by simp, by simp⟩

end MathlibExt.Analysis.FunctionalAnalysis.ScottishBook186Wanted.Tests
