/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.FieldTheory.Finite.GaloisField
import MathlibExt.Combinatorics.SimpleGraph.Extremal.ProjectiveNormGraph

/-! Tests for adjacency and the cubic projective norm graph count. -/

open SimpleGraph

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

set_option maxHeartbeats 100000 in
private theorem adjacent_over_zmod :
    (projectiveNormGraph (ZMod 5) (ZMod 5)).Adj (0, 1) (1, 1) := by
  apply projectiveNormGraph_adj.mpr
  refine ⟨by decide, ?_⟩
  rw [Algebra.norm_self]
  decide

-- The norm equation holds at this vertex. Dropping distinctness would admit a loop.
set_option maxHeartbeats 100000 in
private theorem no_norm_loop :
    Algebra.norm (ZMod 5) ((3 : ZMod 5) + 3) = 1 * 1 ∧
      ¬ (projectiveNormGraph (ZMod 5) (ZMod 5)).Adj (3, 1) (3, 1) := by
  constructor
  · rw [Algebra.norm_self]
    decide
  · intro h
    exact (projectiveNormGraph_adj.mp h).1 rfl

-- Distinct vertices can still fail the norm equation.
set_option maxHeartbeats 100000 in
private theorem nonadjacent_over_zmod :
    ¬ (projectiveNormGraph (ZMod 5) (ZMod 5)).Adj (0, 1) (2, 1) := by
  intro h
  have hnorm := (projectiveNormGraph_adj.mp h).2
  rw [Algebra.norm_self] at hnorm
  exact (by decide : ¬ ((0 : ZMod 5) + 2 = 1 * 1)) hnorm

set_option maxHeartbeats 100000 in
private theorem count_over_five :
    50096 ≤ Nat.card {st : Finset (GaloisField 5 3 × (ZMod 5)ˣ) ×
        Finset (GaloisField 5 3 × (ZMod 5)ˣ) //
      st.1.card = 4 ∧ st.2.card = 6 ∧
        (projectiveNormGraph (ZMod 5) (GaloisField 5 3)).IsCompleteBetween ↑st.1 ↑st.2} :=
  projectiveNormGraph_card_isCompleteBetween_ge 5 1 (by decide) (by decide)
    (ZMod 5) (GaloisField 5 3) (Nat.card_eq_fintype_card.trans (ZMod.card 5))
    (GaloisField.card 5 3 (by decide))
