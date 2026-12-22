/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.MaximalCliqueSizeCount

/-!
# Tests for the distinct maximal clique sizes problem

Check the empty graph, the strict stopping threshold for the logarithm, and the
counterexample quantifiers of the refutation.
-/

namespace MathlibExtTest.GraphTheory.MaximalCliqueSizeCount

open MathlibExt.GraphTheory.MaximalCliqueSizeCountErdosProblem927Wanted

-- The empty clique is maximal on the empty vertex set, so there is one size, not zero.
private theorem count_empty : maxCliqueSizeCount 0 = 1 := by
  have sizes (G : SimpleGraph (Fin 0)) : G.maximalCliqueSizes = {0} := by
    ext k
    constructor
    · rintro ⟨s, _, rfl⟩
      rw [Subsingleton.elim s ∅]
      simp
    · rintro rfl
      exact ⟨∅, ⟨by simp, fun t _ _ => le_of_eq (Subsingleton.elim t ∅)⟩, rfl⟩
  simp [maxCliqueSizeCount, sizes]

private theorem log_at_one : iteratedLog 1 = 1 := by
  let s := {k : ℕ | Real.log^[k] 1 < 1}
  have h : 1 ∈ s := by simp [s]
  change sInf s = 1
  have hm := Nat.sInf_mem (show s.Nonempty from ⟨1, h⟩)
  have hn : sInf s ≠ 0 := by
    intro hz
    rw [hz] at hm
    simp [s] at hm
  exact le_antisymm (Nat.sInf_le h) (Nat.one_le_iff_ne_zero.mpr hn)

private theorem counterexamples (C : ℝ) (N : ℕ) :
    ∃ n ≥ N, C < |(maxCliqueSizeCount n : ℝ) - (n - Real.logb 2 n - iteratedLog n)| := by
  by_contra! h
  exact cliqueSizeCountAsymptotic_refuted ⟨C, Filter.eventually_atTop.mpr ⟨N, h⟩⟩

end MathlibExtTest.GraphTheory.MaximalCliqueSizeCount
