/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MonochromaticCoveringSystemErdosProblem8

/-!
# Tests for covering systems with monochromatic moduli (Erdős Problem 8)

With one color a monochromatic covering system with distinct moduli exists, so a coloring without
one uses at least two colors. With repeated moduli allowed, every coloring has a monochromatic
covering system.
-/

namespace MathlibExtTest.NumberTheory.MonochromaticCoveringSystemErdosProblem8

open MathlibExt.NumberTheory.MonochromaticCoveringSystemErdosProblem8Wanted

-- With one color, `0 mod 2`, `0 mod 3`, `1 mod 4`, `5 mod 6` and `7 mod 12` meet every condition.
private theorem one_color (col : ℕ → Fin 1) : ∃ (classes : Finset (ℤ × ℕ)) (i : Fin 1),
    Int.IsCoveringSystem classes ∧ (∀ c ∈ classes, 2 ≤ c.2 ∧ col c.2 = i) ∧
      ∀ c ∈ classes, ∀ d ∈ classes, c.2 = d.2 → c = d := by
  refine ⟨{(0, 2), (0, 3), (1, 4), (5, 6), (7, 12)}, 0, fun z => ?_,
    fun c hc => ⟨?_, Subsingleton.elim _ _⟩, by decide⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      Int.ModEq]
    omega
  · revert c
    decide

-- Some coloring, necessarily with at least two colors, has no monochromatic covering system.
example : ∃ (k : ℕ) (col : ℕ → Fin k), 2 ≤ k ∧ ∀ (classes : Finset (ℤ × ℕ)) (i : Fin k),
    Int.IsCoveringSystem classes → (∀ c ∈ classes, ∀ d ∈ classes, c.2 = d.2 → c = d) →
      (∀ c ∈ classes, 2 ≤ c.2) → ∃ c ∈ classes, col c.2 ≠ i := by
  have h := monochromaticCoveringSystem_refuted
  unfold monochromaticCoveringSystem at h
  push Not at h
  obtain ⟨k, col, hcol⟩ := h
  refine ⟨k, col, ?_, fun classes i hcov hdist htwo => ?_⟩
  · by_contra! hk
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact (col 0).elim0
    · obtain ⟨classes, i, hcov, hcolor, hdist⟩ := one_color col
      obtain ⟨c, hc, d, hd, heq, hne⟩ := hcol classes i hcov hcolor
      exact hne (hdist c hc d hd heq)
  · by_contra! hcolor
    obtain ⟨c, hc, d, hd, heq, hne⟩ := hcol classes i hcov fun c hc => ⟨htwo c hc, hcolor c hc⟩
    exact hne (hdist c hc d hd heq)

-- Distinctness of the moduli matters: `0 mod 2` and `1 mod 2` cover for every coloring.
example (k : ℕ) (col : ℕ → Fin k) : ∃ (classes : Finset (ℤ × ℕ)) (i : Fin k),
    Int.IsCoveringSystem classes ∧ ∀ c ∈ classes, 2 ≤ c.2 ∧ col c.2 = i := by
  refine ⟨{(0, 2), (1, 2)}, col 2, fun z => ?_, by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, Int.ModEq]
  omega

end MathlibExtTest.NumberTheory.MonochromaticCoveringSystemErdosProblem8
