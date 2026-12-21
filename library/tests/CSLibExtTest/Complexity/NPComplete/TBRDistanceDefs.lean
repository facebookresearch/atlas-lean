/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TBRDistanceDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.TBRDistance

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : TBRDistanceInstance) :
    tbrDistanceDec (bitEncode i) = true ↔ WellFormed i ∧ TBRDistanceFeasible i := by
  simp [tbrDistanceDec, bitDecode_bitEncode]

/-- The star with centre `0` and leaves `1`, `2`, `3`, labelled in that order. -/
private abbrev star : TreeData := (4, [(0, 1), (0, 2), (0, 3)], [1, 2, 3])

/-- The adjacency of an edge-list graph is decided by the instance this module provides. -/
example : (graph star).Adj 0 2 ∧ ¬ (graph star).Adj 1 2 := by decide

/-- The star is connected: every vertex is the centre or next to it. -/
private theorem connected_star : (graph star).Connected := by
  have hr : ∀ v : Fin 4, (graph star).Reachable 0 v := by
    intro v
    fin_cases v
    · rfl
    all_goals exact SimpleGraph.Adj.reachable (by decide)
  exact ⟨fun u v => (hr u).symm.trans (hr v)⟩

open Classical in
/-- The star is an unrooted binary phylogenetic tree on three taxa. -/
private theorem isPhyloTree_star : IsPhyloTree 3 star where
  simple := by decide
  isTree := by
    refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨connected_star, ?_⟩
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    decide
  length := rfl
  lt := by decide
  nodup := by decide
  leaf := by decide
  three := by decide

/-- A star and itself agree on one component, so their distance is `0`. -/
example : tbrDistanceDec (bitEncode ((3, star, star, 0) : TBRDistanceInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨⟨le_rfl, isPhyloTree_star, isPhyloTree_star⟩, isPhyloTree_star,
    isPhyloTree_star, Finpartition.indiscrete Finset.univ_nonempty.ne_empty, by simp,
    fun L _ a _ b _ c _ d _ _ => Iff.rfl, fun L hL L' hL' hne => ?_⟩
  simp only [Finpartition.indiscrete_parts, Finset.mem_singleton] at hL hL'
  exact absurd (hL.trans hL'.symm) hne

/-- Two taxa are too few for the problem, so a two-leaf tree is malformed, although it agrees
with itself. -/
example :
    tbrDistanceDec (bitEncode ((2, (2, [(0, 1)], [0, 1]), (2, [(0, 1)], [0, 1]), 0) :
      TBRDistanceInstance)) = false := by
  have hw : ¬ WellFormed ((2, (2, [(0, 1)], [0, 1]), (2, [(0, 1)], [0, 1]), 0) :
      TBRDistanceInstance) := fun h => absurd h.1 (by decide)
  simp [tbrDistanceDec, bitDecode_bitEncode, hw]

/-- A leaf list that misses a degree-one vertex is not a phylogenetic tree. -/
example : ¬ IsPhyloTree 2 (4, [(0, 1), (0, 2), (0, 3)], [1, 2]) := fun h =>
  absurd ((h.leaf 3).1 (by decide)) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : tbrDistanceDec [true] = false := by
  have h : bitDecode (α := TBRDistanceInstance) [true] = none := rfl
  simp [tbrDistanceDec, h]

end MetaMathlibExt.Complexity.NPComplete.TBRDistance
