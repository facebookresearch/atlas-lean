/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.TwoDelayGlucoseInsulin
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Tests of the two-delay glucose–insulin model

A constant response function is regular, and a solution of the model has the prescribed initial
values and histories.
-/

namespace DomainsTest.Biology.Physiology.TwoDelayGlucoseInsulin

open Filter Topology Set WantedExt.Biology.TwoDelayGlucoseInsulinWanted

example (c : ℝ) : IsResponseRegular (fun _ => c) :=
  ⟨continuousOn_const, contDiffOn_const⟩

section

variable (f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ)
    (G_in d_i τ₁ τ₂ G₀ I₀ : ℝ)
    (m₁ M₁ M₁' M₂ M₂' k₃ m₄ M₄ M₄' M₅ M₅' : ℝ)
    (hG_in : 0 < G_in) (hd_i : 0 < d_i)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hG₀ : 0 < G₀) (hI₀ : 0 < I₀)
    (hregular₁ : IsResponseRegular f₁) (hregular₂ : IsResponseRegular f₂)
    (hregular₃ : IsResponseRegular f₃) (hregular₄ : IsResponseRegular f₄)
    (hregular₅ : IsResponseRegular f₅)
    (hf₁_pos : ∀ x : ℝ, 0 < x → 0 < f₁ x)
    (hf₁_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₁ x)
    (hf₁_limit : Tendsto f₁ atTop (𝓝 M₁))
    (hM₁' : 0 < M₁')
    (hf₁_deriv_bound : ∀ x : ℝ, 0 < x → |deriv f₁ x| ≤ M₁')
    (hf₁_zero : f₁ 0 = m₁) (hm₁ : 0 < m₁)
    (hf₂_zero : f₂ 0 = 0)
    (hf₂_pos : ∀ x : ℝ, 0 < x → 0 < f₂ x)
    (hf₂_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₂ x)
    (hf₂_limit : Tendsto f₂ atTop (𝓝 M₂))
    (hf₂_deriv_bound : ∀ x : ℝ, 0 < x → deriv f₂ x < M₂')
    (hf₃_zero : f₃ 0 = 0)
    (hf₃_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₃ x)
    (hf₃_pos : ∀ x : ℝ, 0 < x → 0 < f₃ x)
    (hk₃ : 0 < k₃)
    (hf₃_growth : ∀ x : ℝ, 0 < x → f₃ x ≤ k₃ * x)
    (hf₄_zero : f₄ 0 = m₄) (hm₄ : 0 < m₄)
    (hf₄_pos : ∀ x : ℝ, 0 < x → 0 < f₄ x)
    (hf₄_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₄ x)
    (hf₄_limit : Tendsto f₄ atTop (𝓝 M₄)) (hM₄ : 0 < M₄)
    (hM₄' : 0 < M₄')
    (hf₄_deriv_bound : ∀ x : ℝ, 0 < x → deriv f₄ x < M₄')
    (hf₅_zero_pos : 0 < f₅ 0)
    (hf₅_pos : ∀ x : ℝ, 0 < x → 0 < f₅ x)
    (hf₅_deriv_neg : ∀ x : ℝ, 0 < x → deriv f₅ x < 0)
    (hf₅_limit : Tendsto f₅ atTop (𝓝 0))
    (hM₅ : 0 < M₅) (hM₅' : 0 < M₅')
    (hf₅_bound : ∀ x : ℝ, 0 < x → f₅ x ≤ M₅)
    (hf₅_deriv_bound : ∀ x : ℝ, 0 < x → |deriv f₅ x| ≤ M₅')

/-- A solution starts at the prescribed values and keeps the prescribed histories. -/
example (G I : ℝ → ℝ)
    (h : (twoDelayGlucoseInsulinModel f₁ f₂ f₃ f₄ f₅ G_in d_i τ₁ τ₂ G₀ I₀
      m₁ M₁ M₁' M₂ M₂' k₃ m₄ M₄ M₄' M₅ M₅' hG_in hd_i hτ₁ hτ₂ hG₀ hI₀
      hregular₁ hregular₂ hregular₃ hregular₄ hregular₅
      hf₁_pos hf₁_deriv_pos hf₁_limit hM₁' hf₁_deriv_bound hf₁_zero hm₁
      hf₂_zero hf₂_pos hf₂_deriv_pos hf₂_limit hf₂_deriv_bound
      hf₃_zero hf₃_deriv_pos hf₃_pos hk₃ hf₃_growth
      hf₄_zero hm₄ hf₄_pos hf₄_deriv_pos hf₄_limit hM₄ hM₄' hf₄_deriv_bound
      hf₅_zero_pos hf₅_pos hf₅_deriv_neg hf₅_limit hM₅ hM₅' hf₅_bound
      hf₅_deriv_bound).1 G I) :
    G 0 = G₀ ∧ I 0 = I₀ ∧ G (-τ₁) = G₀ ∧ I (-τ₂) = I₀ := by
  obtain ⟨hG, hI, hGhist, hIhist, -⟩ :=
    ((twoDelayGlucoseInsulinModel f₁ f₂ f₃ f₄ f₅ G_in d_i τ₁ τ₂ G₀ I₀
      m₁ M₁ M₁' M₂ M₂' k₃ m₄ M₄ M₄' M₅ M₅' hG_in hd_i hτ₁ hτ₂ hG₀ hI₀
      hregular₁ hregular₂ hregular₃ hregular₄ hregular₅
      hf₁_pos hf₁_deriv_pos hf₁_limit hM₁' hf₁_deriv_bound hf₁_zero hm₁
      hf₂_zero hf₂_pos hf₂_deriv_pos hf₂_limit hf₂_deriv_bound
      hf₃_zero hf₃_deriv_pos hf₃_pos hk₃ hf₃_growth
      hf₄_zero hm₄ hf₄_pos hf₄_deriv_pos hf₄_limit hM₄ hM₄' hf₄_deriv_bound
      hf₅_zero_pos hf₅_pos hf₅_deriv_neg hf₅_limit hM₅ hM₅' hf₅_bound
      hf₅_deriv_bound).2 G I).mp h
  exact ⟨hG, hI, hGhist _ ⟨le_rfl, neg_nonpos.mpr hτ₁.le⟩, hIhist _ ⟨le_rfl, neg_nonpos.mpr hτ₂.le⟩⟩

end

end DomainsTest.Biology.Physiology.TwoDelayGlucoseInsulin
