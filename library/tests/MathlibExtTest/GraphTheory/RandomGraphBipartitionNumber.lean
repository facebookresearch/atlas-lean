/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.RandomGraphBipartitionNumber

/-!
# Tests for the bipartition number of a random graph

The empty graph cannot be a piece, but admits the empty decomposition. The refutation
rules out even eventual equality of the proportion to one.
-/

open Filter MathlibExt.GraphTheory.RandomGraphBipartitionNumberErdosProblem807Wanted

example (n : ℕ) : ¬ IsCompleteBipartite (⊥ : SimpleGraph (Fin n)) := by
  rintro ⟨L, R, _, ⟨x, hx⟩, ⟨y, hy⟩, h⟩
  exact (h x y).mpr (.inl ⟨hx, hy⟩)

example (n : ℕ) : bipartitionNumber (⊥ : SimpleGraph (Fin n)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩

example : ∃ᶠ n in atTop, bipartitionEqualityProportion n ≠ 1 := by
  by_contra h
  have he : bipartitionEqualityProportion =ᶠ[atTop] fun _ => 1 := by
    simpa [EventuallyEq] using not_frequently.mp h
  exact bipartitionNumberAlmostSurelyEq_refuted (tendsto_const_nhds.congr' he.symm)
