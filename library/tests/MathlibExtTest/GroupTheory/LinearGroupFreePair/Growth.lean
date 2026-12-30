/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LinearGroupFreePair.Growth

open MathlibExt.GroupTheory.LinearGroupFreePair

example : ∃ (F : Type) (_ : NormedField F) (σ : ℚ →+* F),
    CompactSubfields F ∧ 1 < ‖σ 2‖ := by
  refine expanding_embedding (by decide : (2 : ℚ) ≠ 0) ?_
  intro h
  obtain ⟨n, hn, he⟩ := h.exists_pow_eq_one
  exact (one_lt_pow₀ (by decide : (1 : ℚ) < 2) hn.ne').ne he.symm
