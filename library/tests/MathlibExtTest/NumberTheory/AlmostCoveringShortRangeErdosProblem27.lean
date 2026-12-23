/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AlmostCoveringShortRangeErdosProblem27
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Tests for almost covering systems with moduli in a short range

For every `C > 1` the uncovered density of the systems with moduli in some interval `[N, C N]` is
bounded below by a positive constant. The interval depends on `C`: a covering system with distinct
moduli in `[2, 12]` has uncovered density `0`.
-/

namespace MathlibExtTest.NumberTheory.AlmostCoveringShortRangeErdosProblem27

open MathlibExt.NumberTheory.AlmostCoveringShortRangeErdosProblem27Wanted

example (C : ℝ) (hC : 1 < C) : ∃ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ (S : Finset ℕ) (a : ℕ → ℤ),
    (∀ n ∈ S, N ≤ n ∧ (n : ℝ) ≤ C * N) → ε < uncoveredDensity S a := by
  have h := almostCoveringInShortRange_refuted
  unfold almostCoveringInShortRange at h
  push Not at h
  exact h C hC

/-- The residues of the covering system `0 (mod 2)`, `0 (mod 3)`, `1 (mod 4)`, `5 (mod 6)`,
`7 (mod 12)`. -/
private def residue : ℕ → ℤ
  | 4 => 1
  | 6 => 5
  | 12 => 7
  | _ => 0

example : uncoveredDensity {2, 3, 4, 6, 12} residue = 0 := by
  unfold uncoveredDensity
  rw [Finset.filter_eq_empty_iff.mpr, Finset.card_empty, Nat.cast_zero, zero_div]
  intro x _ h
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, residue,
    Int.ModEq] at h
  omega

example : uncoveredDensity {2} residue = 1 / 2 := by
  unfold uncoveredDensity
  rw [Finset.prod_singleton, Finset.card_eq_one.mpr ⟨1, ?_⟩]
  · norm_num
  · ext x
    simp only [Finset.mem_filter, Finset.bind_def, Finset.mem_sup, Finset.pure_def,
      Finset.mem_singleton, Finset.mem_range, forall_eq, residue, Int.ModEq]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h⟩
      omega
    · rintro rfl
      exact ⟨⟨1, by decide, rfl⟩, by decide⟩

-- The value at a system containing the modulus `0` is `0` by convention.
example : uncoveredDensity {0} residue = 0 := by simp [uncoveredDensity]

end MathlibExtTest.NumberTheory.AlmostCoveringShortRangeErdosProblem27
