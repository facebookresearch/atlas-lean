/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.TreeHomDuality
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

open Digraph.TreeDuality SimpleGraph Finset

-- A branching tree with both directions at the center: 0 → 1 ← 3 and 1 → 2.
private abbrev fork : Digraph (Fin 4) := Digraph.mk' fun u v =>
  decide (((u = 0 ∨ u = 3) ∧ v = 1) ∨ (u = 1 ∧ v = 2))
private instance : DecidableRel fork.toSimpleGraphInclusive.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (fork.Adj u v ∨ fork.Adj v u)))
private theorem fork_tree : OrientedTree fork := by
  refine ⟨isTree_iff_connected_and_card.mpr ⟨by decide +kernel, ?_⟩, ?_⟩
  · simp only [Nat.card_eq_fintype_card]; decide +kernel
  · decide +kernel

-- All leaves have just one possible choice; only the center contributes a factor of 3.
example : Nat.card (Choices fork) = 3 := by rw [card_choices]; decide +kernel
example : ¬Maps fork (dual fork) := avoids fork fork_tree

private abbrev path3 : Digraph (Fin 3) := Digraph.mk' fun u v => decide (u.val + 1 = v.val)
private abbrev path2 : Digraph (Fin 2) := Digraph.mk' fun u v => decide (u.val + 1 = v.val)
-- Two incoming branches can share the same image. In the three-vertex directed path
-- the possible images of the fork center are exactly {1}, with no injectivity assumption.
example : images fork path3 3 1 = {1} := by decide +kernel
example : ∃ f : fork.Adj →r path3.Adj, f 1 = 1 :=
  (images_exact fork path3 fork_tree 1 1).mp (by decide +kernel)
example : ¬Maps path3 (dual fork) := fun h => (hom_duality fork path3 fork_tree).mp h
  ((accepts_iff fork path3 fork_tree 1).mp (by decide +kernel))

-- A single directed arc cannot accommodate both an incoming and an outgoing arc at
-- its center. The rejected-input certificate sends the ends to distinct dual states.
example : accepts fork path2 1 = false ∧ rejectionValue fork path2 3 1 0 = some 0 ∧
    rejectionValue fork path2 3 1 1 = some 2 := by decide +kernel
example : ∃ f : path2.Adj →r (dual fork).Adj, (f 0 1).val = 0 ∧ (f 1 1).val = 2 := by
  obtain ⟨f, cert⟩ := rejection_certificate fork path2 fork_tree (r := 1) (by decide +kernel)
  refine ⟨f, ?_, ?_⟩
  · exact Option.some.inj ((cert 0 1).symm.trans (by decide +kernel))
  · exact Option.some.inj ((cert 1 1).symm.trans (by decide +kernel))

-- A looped target accepts the constant homomorphism, so it cannot map to the dual.
example : ¬Maps (⊤ : Digraph (Fin 1)) (dual fork) :=
  no_dual_of_loop fork _ fork_tree (x := 0) trivial

-- Check the two full rows without invoking the solver. Changing the center choice
-- in the row for the terminal vertex to 0 invalidates the certificate on the arc 0→1.
private def table (x : Fin 2) (u : Fin 4) : Fin 4 :=
  if u = 1 then (if x = 0 then 0 else 2) else 1
example : checkTable fork path2 table = true := by decide +kernel
example : checkTable fork path2 (fun _ => table 0) = false := by decide +kernel

-- A single-vertex obstruction has an empty dual, not a single looped dual vertex.
private abbrev point := (⊥ : Digraph (Fin 1))
private instance : DecidableRel point.toSimpleGraphInclusive.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (False ∨ False)))
example : Nat.card (Choices point) = 0 := by rw [card_choices]; decide +kernel

-- Forgetting directions can hide a 2-cycle: the underlying graph here is a tree,
-- yet this digon is not an oriented tree and the construction is not its dual.
private abbrev digon : Digraph (Fin 2) := Digraph.mk' (fun u v => decide (u ≠ v))
private instance : DecidableRel digon.toSimpleGraphInclusive.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (digon.Adj u v ∨ digon.Adj v u)))
example : digon.toSimpleGraphInclusive.IsTree ∧ ¬OrientedTree digon := by
  refine ⟨isTree_iff_connected_and_card.mpr ⟨by decide +kernel, ?_⟩, fun h => ?_⟩
  · simp only [Nat.card_eq_fintype_card]; decide +kernel
  · exact h.2 (u := 0) (v := 1) (by decide +kernel) (by decide +kernel)
example : ¬Maps digon path2 ∧ ¬Maps path2 (dual digon) := by
  constructor
  · rintro ⟨f⟩; have a := f.map_rel' (show digon.Adj 0 1 by decide)
    have b := f.map_rel' (show digon.Adj 1 0 by decide)
    change decide ((f 0).val + 1 = (f 1).val) = true at a
    change decide ((f 1).val + 1 = (f 0).val) = true at b
    simp only [decide_eq_true_eq] at a b; omega
  · rintro ⟨f⟩
    have bad := (f.map_rel' (show path2.Adj 0 1 by decide)) (show digon.Adj 0 1 by decide)
    apply bad; constructor
    · have h := (f 0 0).prop; change (0 : Fin 2) ≠ (f 0 0).val ∧ _ at h
      exact (by decide : ∀ j : Fin 2, 0 ≠ j → j = 1) _ h.1
    · have h := (f 1 1).prop; change (1 : Fin 2) ≠ (f 1 1).val ∧ _ at h
      exact (by decide : ∀ j : Fin 2, 1 ≠ j → j = 0) _ h.1
