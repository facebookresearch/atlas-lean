/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.KrauszRoots

open SimpleGraph SimpleGraph.Krausz Finset

-- K₃ has two reduced partitions: a single triple or its three pairs. In the first root
-- there are three leaves and a shared center; in the second every node is a block node.
private abbrev triangle : SimpleGraph (Fin 3) := ⊤
private abbrev triple : Finset (Finset (Fin 3)) := {univ}
private abbrev pairs : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
example : certificates triangle = {triple, pairs} ∧ orders triangle = {3, 4} := by decide +kernel
private lemma tripleOK : Partition triangle triple := (check_spec ..).mp (by decide +kernel)
example : let w : Node triple := Sum.inl ⟨univ, by decide⟩
          ((univ : Finset (Node triple)).filter ((rootOf triple).Adj w)).card = 3 := by
  decide +kernel
-- Verify all adjacencies of the two roots, not only their orders or one vertex degree.
example : ∀ x y : Node pairs, (rootOf pairs).Adj x y ↔ x ≠ y := by decide +kernel
example : let center : Node triple := Sum.inl ⟨univ, by decide⟩
          ∀ x y, (rootOf triple).Adj x y ↔ x ≠ y ∧ (x = center ∨ y = center) := by decide +kernel
example : MetaMathlibExt.SimpleGraph.IsLineGraph triangle :=
  (recognize_spec _).mp (by decide +kernel)
example : starFamily triangle (root triangle tripleOK) (reconstruction triangle tripleOK) =
    triple :=
  (round_trip triangle tripleOK).trans (by decide +kernel)
-- One extra singleton block is harmless. After discarding singleton blocks, the two private
-- labels of an isolated input vertex become the endpoints of an isolated root edge, not a loop.
private abbrev triPlus : SimpleGraph (Fin 4) := fromRel fun a b => a.val < 3 ∧ b.val < 3
private instance : DecidableRel triPlus.Adj := inferInstanceAs
  (DecidableRel fun a b : Fin 4 => a ≠ b ∧ ((a.val < 3 ∧ b.val < 3) ∨ (b.val < 3 ∧ a.val < 3)))
example : check triPlus {{0, 1, 2}, {3}} = true ∧ orders triPlus = {5, 6} := by decide +kernel
example : orders (⊥ : SimpleGraph (Fin 3)) = {6} ∧ orders (⊥ : SimpleGraph (Fin 0)) = {0} := by
  decide +kernel
-- The diamond's two reduced partitions give roots of the same order, unlike the triangle.
private abbrev diamond : SimpleGraph (Fin 4) := fromRel fun a b => a.val < 2 ∨ b.val < 2
private instance : DecidableRel diamond.Adj := inferInstanceAs
  (DecidableRel fun a b : Fin 4 => a ≠ b ∧ ((a.val < 2 ∨ b.val < 2) ∨ (b.val < 2 ∨ a.val < 2)))
example : (certificates diamond).card = 2 ∧ orders diamond = {4} := by decide +kernel
-- A cover (instead of a partition) would falsely accept both triangles of the diamond.
example : check diamond {{0, 1, 2}, {0, 1, 3}} = false := by decide +kernel
private abbrev claw : SimpleGraph (Fin 4) := fromRel fun a b => a = 0 ∨ b = 0
private instance : DecidableRel claw.Adj := inferInstanceAs
  (DecidableRel fun a b : Fin 4 => a ≠ b ∧ ((a = 0 ∨ b = 0) ∨ (b = 0 ∨ a = 0)))
example : ¬ MetaMathlibExt.SimpleGraph.IsLineGraph claw := by
  rw [← recognize_spec]; decide +kernel

-- K₅ minus an edge has two different four-cliques sharing three vertices. Any purported
-- partition must put each four-clique in a block, and those blocks must be the same. It
-- would then have to contain the two nonadjacent vertices. This avoids exhaustive search.
private abbrev almost : SimpleGraph (Fin 5) := fromRel fun a b => a.val < 3 ∨ b.val < 3
private instance : DecidableRel almost.Adj := inferInstanceAs
  (DecidableRel fun a b : Fin 5 => a ≠ b ∧ ((a.val < 3 ∨ b.val < 3) ∨ (b.val < 3 ∨ a.val < 3)))
private abbrev L : Finset (Fin 5) := {0, 1, 2, 3}
private abbrev R : Finset (Fin 5) := {0, 1, 2, 4}
example : ¬ MetaMathlibExt.SimpleGraph.IsLineGraph almost := by
  rw [recognition]; rintro ⟨F, h⟩
  have lc : almost.IsClique (L : Set _) := by decide +kernel
  have rc : almost.IsClique (R : Set _) := by decide +kernel
  obtain ⟨B, left, _⟩ := large_clique almost h lc (by decide)
  obtain ⟨D, right, _⟩ := large_clique almost h rc (by decide)
  have same := (h.2.1 (show almost.Adj 0 1 by decide)).unique
    ⟨left (by decide), left (by decide)⟩ ⟨right (by decide), right (by decide)⟩
  subst D; exact (by decide : ¬almost.Adj 3 4)
     (h.1 _ B.prop (left (by decide)) (right (by decide)) (by decide))
