/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ErdosProblem92.Growth

open MathlibExt.Geometry.Equidistance

-- The selected scale forces the size past any prescribed cutoff, here with `c = 1`.
example (n₀ : ℕ) : ∃ r : ℕ, 1000 ≤ r ∧ ∀ N p B M k n : ℕ, N = 2 ^ r * 2 ^ (2 ^ r) →
    r ^ 5 * N ≤ 8 * p → 0 < B → 0 < M → Real.log B ≤ 1000 * (r : ℝ) ^ 3 →
    Real.log M ≤ 10000 * (r : ℝ) ^ 15 → k ≤ n → 2 ^ p ≤ 2 * k * (528 * B ^ 3) ^ N →
    (n : ℝ) ≤ (16 * B * Real.sqrt M + 1) ^ N → n₀ ≤ n := by
  obtain ⟨r, hr, h⟩ := choose_scale (c := 1) one_pos n₀
  exact ⟨r, hr, fun _ _ _ _ _ _ hd hp hb hm hl hl' hkn hk hn ↦
    (h _ _ _ _ _ _ hd hp hb hm hl hl' hkn hk hn).1⟩

#print axioms MathlibExt.Geometry.Equidistance.choose_scale
