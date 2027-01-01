/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.IntegralProjective.Telescope

open IntegralProjective

example : ∃ f : (ℕ →₀ ℕ →₀ ℤ) →ₗ[ℤ] ℕ →₀ ℕ →₀ ℤ, ∃ x, f x = x ∧ x ≠ 0 := by
  have fg : ((⊤ : Ideal ℤ).restrictScalars ℤ).FG := by
    change (⊤ : Submodule ℤ ℤ).FG
    exact ⟨{1}, by simp⟩
  obtain ⟨e, he, ⟨y, hy⟩, _⟩ := exists_projection (I := (⊤ : Ideal ℤ))
    (by simp) top_ne_bot fg ⊤ (fun _ _ _ _ => Submodule.mem_top)
  exact ⟨e, e y, he y, hy⟩
