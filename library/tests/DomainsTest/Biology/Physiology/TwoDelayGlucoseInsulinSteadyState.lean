/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.TwoDelayGlucoseInsulinSteadyState
import Mathlib.Tactic.NormNum

/-!
# Tests for the unique positive steady state of the two-delay glucose–insulin model

* With constant response functions the steady-state equations are explicit.
* `H(0) = G_in + f₅(f₁(0) / d_i)` when `f₂(0) = f₃(0) = 0`.
* When `f₃` tends to `+∞` and the theorem's other hypotheses hold, there is a steady state
  `(G, I)` with `G > 0` and `I = f₁(G) / d_i`.
-/

namespace DomainsTest.Biology.Physiology.TwoDelayGlucoseInsulinSteadyState

open Domains.Biology.Physiology.TwoDelayGlucoseInsulinSteadyState
open WantedExt.Biology.TwoDelayGlucoseInsulinWanted
open Filter Topology Set

/-- With `f₁ ≡ 2`, `f₂ ≡ 1`, `f₃ ≡ 1`, `f₄ ≡ 2`, `f₅ ≡ 0`, `G_in = 3` and `d_i = 1`, the pair
`(G, 2)` is a steady state for every `G`. -/
example (G : ℝ) :
    IsSteadyState (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 0) 3 1 G 2 := by
  norm_num [IsSteadyState]

/-- `H(0) = G_in + f₅(f₁(0) / d_i)` when `f₂(0) = f₃(0) = 0`. -/
example (f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ) (G_in d_i : ℝ) (h₂ : f₂ 0 = 0) (h₃ : f₃ 0 = 0) :
    steadyStateFunction f₁ f₂ f₃ f₄ f₅ G_in d_i 0 = G_in + f₅ (f₁ 0 / d_i) := by
  simp [steadyStateFunction, h₂, h₃]

/-- When `f₃` tends to `+∞` and the other hypotheses of `existsUnique_positive_steadyState`
hold, there is a steady state `(G, I)` with `G > 0` and `I = f₁(G) / d_i`. -/
example (f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ) (G_in d_i m₁ M₂ m₄ M₅ : ℝ) (hG_in : 0 < G_in)
    (hd_i : 0 < d_i)
    (hregular₁ : IsResponseRegular f₁) (hregular₂ : IsResponseRegular f₂)
    (hregular₃ : IsResponseRegular f₃) (hregular₄ : IsResponseRegular f₄)
    (hregular₅ : IsResponseRegular f₅)
    (hf₁_pos : ∀ x : ℝ, 0 < x → 0 < f₁ x)
    (hf₁_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₁ x)
    (hf₁_zero : f₁ 0 = m₁) (hm₁ : 0 < m₁) (hf₂_zero : f₂ 0 = 0)
    (hf₂_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₂ x)
    (hf₂_limit : Tendsto f₂ atTop (𝓝 M₂)) (hf₃_zero : f₃ 0 = 0)
    (hf₃_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₃ x)
    (hf₃_pos : ∀ x : ℝ, 0 < x → 0 < f₃ x)
    (hf₄_zero : f₄ 0 = m₄) (hm₄ : 0 < m₄)
    (hf₄_pos : ∀ x : ℝ, 0 < x → 0 < f₄ x)
    (hf₄_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₄ x)
    (hf₅_pos : ∀ x : ℝ, 0 < x → 0 < f₅ x)
    (hf₅_deriv_neg : ∀ x : ℝ, 0 < x → deriv f₅ x < 0)
    (hf₅_bound : ∀ x : ℝ, 0 < x → f₅ x ≤ M₅)
    (hL : Tendsto (fun x ↦ (f₃ x : EReal)) atTop (𝓝 ⊤)) :
    ∃ G I : ℝ, 0 < G ∧ I = f₁ G / d_i ∧ IsSteadyState f₁ f₂ f₃ f₄ f₅ G_in d_i G I := by
  obtain ⟨⟨⟨G, I⟩, ⟨hG, hI, hs⟩, -⟩, hall⟩ :=
    existsUnique_positive_steadyState hG_in hd_i hregular₁ hregular₂ hregular₃ hregular₄
      hregular₅ hf₁_pos hf₁_deriv_pos hf₁_zero hm₁ hf₂_zero hf₂_deriv_pos hf₂_limit hf₃_zero
      hf₃_deriv_pos hf₃_pos hf₄_zero hm₄ hf₄_pos hf₄_deriv_pos hf₅_pos hf₅_deriv_neg hf₅_bound
      hL (EReal.coe_lt_top _)
  exact ⟨G, I, hG, (hall G I hG hI hs).2.2, hs⟩

end DomainsTest.Biology.Physiology.TwoDelayGlucoseInsulinSteadyState
