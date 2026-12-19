/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.Int.TypeTags
import MathlibExt.GroupTheory.InfiniteCyclicSemidirect

/-! Test the opposite choice of generator of the infinite cyclic group. -/

open Multiplicative SemidirectProduct

/-- Prescribing `α` at `-1` makes `1` act by the inverse automorphism. -/
example {N : Type*} [Group N] (α : MulAut N) :
    ∃ θ : Multiplicative ℤ →* MulAut N, θ (ofAdd 1) = α⁻¹ ∧
      ∀ n : N, MulAut.conj (inr (ofAdd (-1)) : N ⋊[θ] Multiplicative ℤ) (inl n) =
        inl (α n) := by
  have hgen : ∀ c : Multiplicative ℤ, c ∈ Subgroup.zpowers (ofAdd (-1 : ℤ)) := by
    intro c
    refine ⟨-c.toAdd, toAdd.injective ?_⟩
    rw [Int.toAdd_zpow, toAdd_ofAdd, neg_mul_neg, one_mul]
  obtain ⟨hex, hconj⟩ := existsUnique_action_conj_inr α hgen
  obtain ⟨θ, hθ, -⟩ := hex
  refine ⟨θ, ?_, (hconj θ hθ).2.2⟩
  rw [← hθ, ← map_inv, ← ofAdd_neg, neg_neg]
