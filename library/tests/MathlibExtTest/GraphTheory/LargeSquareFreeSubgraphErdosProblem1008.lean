/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.LargeSquareFreeSubgraphErdosProblem1008

/-! # Checks for four-cycle-free subgraphs -/

namespace MathlibExtTest.GraphTheory.LargeSquareFreeSubgraph

open SimpleGraph MathlibExt.GraphTheory.LargeSquareFreeSubgraphErdosProblem1008Wanted

-- The empty vertex type admits the empty edge set; the positive constant costs no edges.
example : ∃ H ≤ (⊥ : SimpleGraph (Fin 0)), (cycleGraph 4).Free H ∧ H.edgeSet.ncard = 0 := by
  obtain ⟨_, _, h⟩ := squareFreeSubgraphTwoThirds_holds
  obtain ⟨H, hH, hf, _⟩ := h (Fin 0) ⊥
  exact ⟨H, hH, hf, by simp [le_bot_iff.mp hH]⟩

-- A chord does not destroy a square: a complete graph on four vertices is not free of C₄.
example : ¬ (cycleGraph 4).Free (⊤ : SimpleGraph (Fin 4)) :=
  not_free.mpr (IsContained.of_le le_top)

-- Apply the uniform result to K₄: the witness must both retain an edge and omit one.
example : ∃ H < (⊤ : SimpleGraph (Fin 4)), (cycleGraph 4).Free H ∧ 0 < H.edgeSet.ncard := by
  obtain ⟨c, hc, h⟩ := squareFreeSubgraphTwoThirds_holds
  obtain ⟨H, hle, hf, hcount⟩ := h (Fin 4) ⊤
  have hn : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
    decide
  rw [hn] at hcount
  have hp : 0 < c * (↑(6 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨H, lt_of_le_of_ne hle (fun he => ?_), hf, ?_⟩
  · exact (not_free.mpr (IsContained.of_le le_top)) (he ▸ hf)
  · exact_mod_cast hp.trans_le hcount

-- Every simple graph on just three vertices is square-free, even the complete triangle.
example : (cycleGraph 4).Free (⊤ : SimpleGraph (Fin 3)) := by
  rintro ⟨f⟩
  have h := Fintype.card_le_of_injective _ f.injective
  simp at h

/--
info: 'MathlibExt.GraphTheory.LargeSquareFreeSubgraphErdosProblem1008Wanted.squareFreeSubgraphTwoThirds_holds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squareFreeSubgraphTwoThirds_holds

end MathlibExtTest.GraphTheory.LargeSquareFreeSubgraph
