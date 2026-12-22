/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.GridLRamseyThree493

/-! # The three-color L bound on a zero-based board -/

namespace MetaMathlibExt

-- Test the orientation and equal, nonwrapping side lengths using only the finite board.
example (c : Fin 493 × Fin 493 → Fin 3) :
    ∃ x y u v : Fin 493, x < u ∧ y < v ∧ u.val - x.val = v.val - y.val ∧
      c (x, y) = c (u, y) ∧ c (u, y) = c (u, v) := by
  let idx (t : ℕ) := Fin.ofNat 493 (t - 1)
  obtain ⟨x, y, d, hx, hy, hd, hu, hv, h₁, h₂⟩ :=
    gridLRamseyProperty_three_493 fun (a, b) => c (idx a, idx b)
  have val (t : ℕ) (ht : t ≤ 493) : (idx t).val = t - 1 :=
    Nat.mod_eq_of_lt (by omega)
  refine ⟨idx x, idx y, idx (x + d), idx (y + d), ?_, ?_, ?_, h₁, h₂⟩
  all_goals
    simp only [Fin.lt_def, val x (by omega), val y (by omega), val _ hu, val _ hv]
    omega

end MetaMathlibExt
