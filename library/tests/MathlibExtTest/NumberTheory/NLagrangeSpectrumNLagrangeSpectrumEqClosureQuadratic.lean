/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NLagrangeSpectrumNLagrangeSpectrumEqClosureQuadratic

namespace MathlibExtTest.NumberTheory.NLagrangeSpectrumNLagrangeSpectrumEqClosureQuadratic

open Filter Topology MetaMathlibExt

example {α ε : ℝ} (hα : α ∈ nLagrangeSpectrum 2) (hε : 0 < ε) :
    ∃ ξ β : ℝ, Irrational ξ ∧
      (∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * ξ ^ 2 + b * ξ + c = 0) ∧
      nLagrangeApproximability 2 ξ = β ∧ |α - β| < ε := by
  rw [nLagrangeSpectrum_eq_closure_quadratic 2 (by decide)] at hα
  obtain ⟨β, ⟨ξ, hξ, hquad, hval⟩, hdist⟩ := Metric.mem_closure_iff.mp hα ε hε
  exact ⟨ξ, β, hξ, hquad, hval, by simpa [Real.dist_eq, abs_sub_comm] using hdist⟩

example {α : ℝ} {ξ β : ℕ → ℝ} (hβ : Tendsto β atTop (𝓝 α))
    (hξ : ∀ k, Irrational (ξ k))
    (hquad : ∀ k, ∃ a b c : ℤ, a ≠ 0 ∧
      (a : ℝ) * ξ k ^ 2 + b * ξ k + c = 0)
    (hval : ∀ k, nLagrangeApproximability 2 (ξ k) = β k) :
    ∃ y : ℝ, Irrational y ∧ nLagrangeApproximability 2 y = α := by
  apply (mem_nLagrangeSpectrum 2 α).mp
  rw [nLagrangeSpectrum_eq_closure_quadratic 2 (by decide)]
  exact isClosed_closure.mem_of_tendsto hβ
    (.of_forall fun k => subset_closure ⟨ξ k, hξ k, hquad k, hval k⟩)

end MathlibExtTest.NumberTheory.NLagrangeSpectrumNLagrangeSpectrumEqClosureQuadratic
