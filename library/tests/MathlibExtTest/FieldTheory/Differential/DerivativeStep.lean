/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Differential.DerivativeStep

open Differential IntermediateField

/-- At index zero a nonconstant element alone generates a degree-$p$ extension of the constants. -/
example {K : Type*} [Field K] [Differential K] {p : ℕ} [CharP K p] (hp : p.Prime)
    (a : K) (ha : a′ ≠ 0) : Module.finrank (constants K) (constants K)⟮a⟯ = p := by
  let F (n : ℕ) := adjoin (constants K) ((fun j : ℕ ↦ deriv^[j] a) '' Set.Iio n)
  have h₀ : F 0 = ⊥ := by simp [F]
  have h₁ : F 1 = (constants K)⟮a⟯ := by simp [F, show Set.Iio (1 : ℕ) = {0} by ext; simp]
  have h : F 0 < F 1 := by
    rw [h₀, h₁, bot_lt_iff_ne_bot, Ne, adjoin_simple_eq_bot_iff, mem_bot]
    rintro ⟨b, rfl⟩
    exact ha b.property
  have tower : Module.finrank (constants K) (F 0) * p = Module.finrank (constants K) (F 1) := by
    rw [← finrank_adjoin_deriv_iterate_succ hp a 0 h]
    exact Module.finrank_mul_finrank (constants K) (F 0) (extendScalars h.le)
  rwa [h₀, h₁, IntermediateField.finrank_bot, one_mul, eq_comm] at tower
