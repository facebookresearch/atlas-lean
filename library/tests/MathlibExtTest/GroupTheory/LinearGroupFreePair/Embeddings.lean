/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LinearGroupFreePair.Embeddings

open MathlibExt.GroupTheory.LinearGroupFreePair

example (h : Uncountable ℂ) (σ : ℚ →+* ℂ) :
    ∃ τ : ℚ →+* ℂ, ∀ x, τ (algebraMap ℚ ℚ x) = σ x :=
  extend_embedding ℚ h σ

example {K : Type} [Field K] [CharZero K] [Countable K] (x : K)
    (hx : Transcendental ℚ x) : ∃ σ : K →+* ℂ, σ x ≠ 0 := by
  obtain ⟨σ, h⟩ := transcendental_embedding hx
  exact ⟨σ, fun he ↦ by norm_num [he] at h⟩
