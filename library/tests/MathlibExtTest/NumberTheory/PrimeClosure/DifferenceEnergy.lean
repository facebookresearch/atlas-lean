/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.DifferenceEnergy

open Finset MathlibExt.NumberTheory.PrimeClosure

example {N : ℕ} [NeZero N] (m : ZMod (3 * N) → ℝ) (h : ZMod N → ℝ)
    (hm : ∑ d, corr m d ^ 2 ≤ 2 * ((3 * N : ℕ) : ℝ) ^ 3)
    (hh : ∑ d, corr h d ^ 2 ≤ 2 * (N : ℝ) ^ 3) (B : Finset (ZMod N))
    (hb : ∀ t x, m t ≠ 0 → h x ≠ 0 → (t.val : ZMod N) - 1 - x ∈ B)
    (hp : 0 < (∑ t, m t) * ∑ x, h x) : B.Nonempty := by
  have he := difference_energy m h hm hh B hb
  by_contra! h₀
  rw [h₀, card_empty, Nat.cast_zero, zero_mul] at he
  exact (sq_pos_of_pos hp).not_ge he
