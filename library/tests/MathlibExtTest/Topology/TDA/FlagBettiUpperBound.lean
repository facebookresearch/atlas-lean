/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.TDA.FlagBettiUpperBound
import MathlibExt.Combinatorics.AcyclicLinksIntervalDecomposition
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

open MathlibExt.Topology.TDA MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open Matrix SimpleGraph

-- The upper bound and the explicit witness give a maximum, not merely a supremum.
example (n : ℕ) (hn : 0 < n) :
    IsGreatest (Set.range (flagBettiOne (n := n))) (flagPairBound n) := by
  refine ⟨⟨balancedFlagGraph n, flagBettiOne_balancedFlagGraph n hn⟩, ?_⟩
  rintro _ ⟨G, rfl⟩
  exact flagBettiOne_le_flagPairBound n hn G

-- On three vertices no simple graph, connected or not, has nonzero first flag homology.
example (G : SimpleGraph (Fin 3)) : flagBettiOne G = 0 := by
  have hu := flagBettiOne_le_flagPairBound 3 (by decide) G
  rw [show flagPairBound 3 = 0 by decide] at hu
  refine le_antisymm hu ?_
  have hl := Matrix.rank_add_rank_le_card_of_mul_eq_zero
    (boundaryMatrix_mul_succ (flagFaces G) (flagFaces_isSimplicialComplex G) 1)
  rw [Fintype.card_coe] at hl
  change (boundaryMatrix (flagFaces G) 1).rank + (boundaryMatrix (flagFaces G) 2).rank ≤
    (facesOfCard (flagFaces G) 2).card at hl
  change 0 ≤ ((facesOfCard (flagFaces G) 2).card : ℤ) - (boundaryMatrix (flagFaces G) 1).rank -
    (boundaryMatrix (flagFaces G) 2).rank
  omega

-- The thinning of the tetrahedron graph must remove at least two of its six edges.
example : 2 ≤ (boundaryMatrix (flagFaces (⊤ : SimpleGraph (Fin 4))) 2).rank := by
  classical
  obtain ⟨H, _, hf, _, hc⟩ := exists_cliqueFree_three_flagBettiOne_ge (⊤ : SimpleGraph (Fin 4))
  have hh := hf.card_edgeFinset_le (r := 2)
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, Fintype.card_fin, turanNumber_two]
    at hh
  have ht : Nat.card (⊤ : SimpleGraph (Fin 4)).edgeSet = 6 := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  omega
