/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupAction.SubsetPairRank

/-! # Tests for the symmetric group on pairs of subsets -/

open Equiv MulAction Set

private def a : powersetCard (Fin 4) 2 := ⟨{0, 1}, by rw [powersetCard.mem_iff]; decide⟩
private def b : powersetCard (Fin 4) 2 := ⟨{1, 2}, by rw [powersetCard.mem_iff]; decide⟩
private def c : powersetCard (Fin 4) 2 := ⟨{2, 3}, by rw [powersetCard.mem_iff]; decide⟩

-- Two overlapping pairs are equivalent, but a disjoint pair is not equivalent to them.
example : orbitRel (Perm (Fin 4)) _ (a, b) (b, c) := by
  apply (powersetCard.subsetPairRank (X := Fin 4) (k := 2) (by rw [Nat.card_fin]; decide)).1
    a b b c |>.mpr
  decide

example : ¬orbitRel (Perm (Fin 4)) _ (a, b) (a, c) := by
  rw [(powersetCard.subsetPairRank (X := Fin 4) (k := 2) (by rw [Nat.card_fin]; decide)).1]
  decide

example : ∃ t : powersetCard (Fin 4) 2, (a.val \ t.val).card = 2 := by
  rw [(powersetCard.subsetPairRank (X := Fin 4) (k := 2) (by rw [Nat.card_fin]; decide)).2.1,
    Nat.card_fin]
  decide

-- Above the middle level the complement size controls the rank.
example : Nat.card (Quotient (orbitRel (Perm (Fin 5))
    (powersetCard (Fin 5) 4 × powersetCard (Fin 5) 4))) = 2 := by
  rw [(powersetCard.subsetPairRank (X := Fin 5) (k := 4) (by rw [Nat.card_fin]; decide)).2.2,
    Nat.card_fin]
  decide

example : Nat.card (Quotient (orbitRel (Perm (Fin 0))
    (powersetCard (Fin 0) 0 × powersetCard (Fin 0) 0))) = 1 := by
  rw [(powersetCard.subsetPairRank (X := Fin 0) (k := 0) (Nat.zero_le _)).2.2, Nat.card_fin]
  decide

example : Nat.card (Quotient (orbitRel (Perm (Fin 3))
    (powersetCard (Fin 3) 3 × powersetCard (Fin 3) 3))) = 1 := by
  rw [(powersetCard.subsetPairRank (X := Fin 3) (k := 3) (Nat.card_fin 3).ge).2.2, Nat.card_fin]
  decide
