/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Scale

open MathlibExt.GraphTheory.CayleyReturn
open scoped Pointwise

-- Without quadratic growth the lower bound holds at every sufficiently large scale.
example {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (hs : Steps S)
    (hg : spanSteps S = ⊤) (h : ¬Quadratic S) :
    ∃ p n₀ : ℕ, 0 < p ∧ ∀ n ≥ n₀, (2 ^ (n * p)) ^ 30 < (S ^ ((2 ^ (n * p)) ^ 12)).card := by
  obtain ⟨p,n₀,hp,hh⟩ := one_scale
  exact ⟨p,n₀,hp,fun n hn ↦ lt_of_not_ge fun hv ↦ h (hh n hn S hs hg hv)⟩
