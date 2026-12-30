/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.SquarefreeThree

/-! # Indices, real cutoffs and the squarefree Euler product -/

open Filter Topology SquarefreeThree

example : 1 ∈ Q ∧ 0 ∉ Q ∧ 4 ∉ Q := by
  refine ⟨squarefree_series.1, fun h => lt_irrefl 0 h.1, ?_⟩
  exact fun h => h.2 2 Nat.prime_two (by decide)

example : 3 ∈ Nat.primesLE ⌊(3 : ℝ)⌋₊ ∧ 3 ∉ Nat.primesLE ⌊(5 / 2 : ℝ)⌋₊ := by
  rw [← Finset.mem_coe, ← Finset.mem_coe, primesLE_floor, primesLE_floor]
  norm_num [Nat.prime_three]

example : (Nat.primesLE ⌊(-1 : ℝ)⌋₊ : Set ℕ) = ∅ := by
  rw [primesLE_floor]
  ext p
  simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
  exact fun h => (not_lt_of_ge (Nat.cast_nonneg p)) (h.2.trans_lt (by norm_num))

example : Tendsto (fun x : ℝ => ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + 1 / (p : ℝ) ^ 3))
    atTop (𝓝 (zeta 3 / zeta 6)) := by
  obtain ⟨_, _, _, h, _, e⟩ := squarefree_series
  exact e ▸ h

example : Complex.ofReal (∑' b : Q, 1 / (b.val : ℝ) ^ 3) = riemannZeta 3 / riemannZeta 6 := by
  rw [squarefree_series.2.2.2.2.2, Complex.ofReal_div, ofReal_zeta (by norm_num),
    ofReal_zeta (by norm_num)]
  norm_num
