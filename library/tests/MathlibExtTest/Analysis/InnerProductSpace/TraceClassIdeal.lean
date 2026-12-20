/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.TraceClassIdeal

/-! # Tests for the trace on the trace-class ideal -/

open scoped ENNReal InnerProductSpace lp
open ContinuousLinearMap InnerProductSpace

-- The abstract trace takes the value `I`, not its conjugate, on multiplication by `I`.
example : ∃ (J : Submodule ℂ (ℂ →L[ℂ] ℂ)) (tr : J →ₗ[ℂ] ℂ)
    (h : Complex.I • (1 : ℂ →L[ℂ] ℂ) ∈ J), tr ⟨_, h⟩ = Complex.I := by
  obtain ⟨J, tr, hJ, _, h⟩ := exists_traceClass_ideal_trace ℂ
  let A : ℂ →L[ℂ] ℂ := Complex.I • 1
  have hA : A ∈ J := (hJ A).2 (isTraceClass_of_finiteDimensional A)
  let b := (OrthonormalBasis.singleton Unit ℂ).toHilbertBasis
  obtain ⟨_, hb⟩ := (h ⟨A, hA⟩).2.2.1 Unit b
  exact ⟨J, tr, hA, hb.symm.trans (by simp [HilbertBasis.basisTrace, A, b])⟩

-- On a space with uncountably many coordinates, the two products may be traced in
-- different bases. There is no trace-class assumption on the second factor.
example {ι κ : Type} (b : HilbertBasis ι ℂ ℓ²(ℝ, ℂ)) (c : HilbertBasis κ ℂ ℓ²(ℝ, ℂ))
    (x y : ℓ²(ℝ, ℂ)) (B : ℓ²(ℝ, ℂ) →L[ℂ] ℓ²(ℝ, ℂ)) :
    ∃ hb hc, b.basisTrace (rankOne ℂ x y * B) hb = c.basisTrace (B * rankOne ℂ x y) hc := by
  obtain ⟨J, _, hJ, _, h⟩ := exists_traceClass_ideal_trace ℓ²(ℝ, ℂ)
  have hA := (hJ _).2 (isTraceClass_rankOne x y)
  obtain ⟨hAB, hBA, hcyc⟩ := (h ⟨_, hA⟩).2.2.2 B
  obtain ⟨hb, h₁⟩ := (h ⟨_, hAB⟩).2.2.1 ι b
  obtain ⟨hc, h₂⟩ := (h ⟨_, hBA⟩).2.2.1 κ c
  exact ⟨hb, hc, h₁.trans (hcyc.trans h₂.symm)⟩
