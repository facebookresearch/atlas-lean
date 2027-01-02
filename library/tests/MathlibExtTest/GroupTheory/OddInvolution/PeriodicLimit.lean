/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.OrderOfElement
import MathlibExt.GroupTheory.OddInvolution.PeriodicLimit

open MathlibExt.GroupTheory.OddInvolution

-- The distinguished product really has order two and commutes with the entire group.
-- Its centrality follows by applying the odd-power assertion to the product itself.
example :
    ∃ (E : Type) (_ : Group E) (a b c : E), (∀ x : E, IsOfFinOrder x) ∧
      orderOf (a ^ 2 * b ^ 2 * c ^ 2) = 2 ∧
      ∀ y, (a ^ 2 * b ^ 2 * c ^ 2) * y = y * (a ^ 2 * b ^ 2 * c ^ 2) := by
  obtain ⟨E, _, a, b, c, hn, hs, hp⟩ := exists_three_squares
  refine ⟨E, inferInstance, a, b, c, ?_, orderOf_eq_prime hs hn, ?_⟩
  · intro x
    obtain ⟨m, ⟨k, rfl⟩, he, _⟩ := hp x
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨(2 * k + 1) * 2, by omega, by rw [pow_mul, he]⟩
  · obtain ⟨m, ⟨k, rfl⟩, _, h⟩ := hp (a ^ 2 * b ^ 2 * c ^ 2)
    rw [pow_succ _ (2 * k), pow_mul, hs, one_pow, one_mul] at h
    exact h
