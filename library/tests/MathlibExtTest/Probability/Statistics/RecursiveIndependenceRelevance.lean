/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.RecursiveIndependenceRelevance

/-! # Tests for relevance under PCWT laws -/

namespace MathlibExtTest.Probability.RecursiveIndependenceRelevance

open MeasureTheory ProbabilityTheory MathlibExt.Probability.RecursiveIndependence

variable {V : Type*} [Fintype V] [DecidableEq V] {E : V → Type*}
  [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
  (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ] (ν : ∀ i, Measure (E i))
  [∀ i, SigmaFinite (ν i)]

-- Two marginal dependencies `y — w — k` make `k` relevant to `y`, although `y` and `k` may be
-- marginally independent.
example (h : IsPCWT μ ν) {y w k : V} (hky : k ≠ y) (h₁ : MarginalEdge μ y w)
    (h₂ : MarginalEdge μ w k) : Relevant μ y k :=
  (relevant_iff_marginal_path μ ν h y k).2 ⟨hky, .tail (.single h₁) h₂⟩

-- An observation with no marginal dependence at all is not relevant to any response: no context
-- makes it dependent on the response.
example (h : IsPCWT μ ν) {y k : V} (hk : ∀ i, ¬ MarginalEdge μ i k) : ¬ Relevant μ y k := by
  rw [relevant_iff_marginal_path μ ν h]
  rintro ⟨hky, hr⟩
  rcases Relation.ReflTransGen.cases_tail hr with hyk | ⟨i, -, hi⟩
  · exact hky hyk
  · exact hk i hi

-- Under a PCWT law relevance is symmetric, because marginal dependence is.
example (h : IsPCWT μ ν) (y k : V) : Relevant μ y k ↔ Relevant μ k y := by
  have : Std.Symm (MarginalEdge μ) := ⟨fun i j hij => (marginalEdge_comm μ i j).1 hij⟩
  rw [relevant_iff_marginal_path μ ν h, relevant_iff_marginal_path μ ν h]
  exact ⟨fun ⟨hne, hr⟩ => ⟨hne.symm, Std.Symm.symm _ _ hr⟩,
    fun ⟨hne, hr⟩ => ⟨hne.symm, Std.Symm.symm _ _ hr⟩⟩

end MathlibExtTest.Probability.RecursiveIndependenceRelevance
