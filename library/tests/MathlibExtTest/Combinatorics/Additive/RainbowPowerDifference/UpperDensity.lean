/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.RainbowPowerDifference.UpperDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The joint density criterion at the smallest exponent

For a periodic coloring, each complete period contributes a point of every color to
one and the same prefix. We use the criterion at `k = 2`, where the threshold is `1/4`.
-/

namespace MathlibExtTest.RainbowPowerDifference

open Finset

private def cycle (n : ℕ) : Fin 3 := ⟨(n - 1) % 3, Nat.mod_lt _ (by decide)⟩

private lemma count_cycle (t : ℕ) (i : Fin 3) :
    t ≤ ((Icc 1 (3 * t)).filter fun x => cycle x = i).card := by
  have h := card_le_card_of_injOn (s := range t)
    (t := (Icc 1 (3 * t)).filter fun x => cycle x = i) (fun a => 3 * a + i.val + 1) (by
      intro a ha
      have ha' := mem_range.mp ha
      change 3 * a + i.val + 1 ∈ (Icc 1 (3 * t)).filter (fun x => cycle x = i)
      refine mem_filter.mpr ⟨mem_Icc.mpr (by omega), ?_⟩
      apply Fin.ext
      change (3 * a + i.val + 1 - 1) % 3 = i.val
      omega) (by intro a _ b _ h; dsimp only at h; omega)
  simpa only [card_range] using h

example : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x = y + z ^ 2 ∧
    cycle x ≠ cycle y ∧ cycle y ≠ cycle z ∧ cycle x ≠ cycle z := by
  apply MetaMathlibExt.exists_rainbow_powDiff_of_upperDensity 2 (by decide)
  refine ⟨1 / 24, by norm_num, fun n => ⟨3 * (n + 1), by omega, fun i => ?_⟩⟩
  have h : ((n + 1 : ℕ) : ℝ) ≤ ((Icc 1 (3 * (n + 1))).filter fun x => cycle x = i).card := by
    exact_mod_cast count_cycle (n + 1) i
  rw [lt_div_iff₀ (by positivity)]
  push_cast at h ⊢
  norm_num
  linarith [Nat.cast_nonneg (α := ℝ) n]

end MathlibExtTest.RainbowPowerDifference
