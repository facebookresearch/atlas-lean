/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith

/-!
# Edge counts under one vertex move

Moving one vertex changes the crossing count by the difference of its two degrees into the cut.
In the ordered internal edge count each incident internal edge occurs twice.
-/

namespace SimpleGraph
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The ordered rectangle edge count is the sum of the degrees into the target set. -/
public theorem card_interedges_eq_sum_card_neighbors (A B : Finset V) :
    (G.interedges A B).card = ∑ v ∈ A, (G.neighborFinset v ∩ B).card := by
  rw [interedges_def, card_filter, sum_product]
  apply sum_congr rfl
  intro v _
  rw [← card_filter]
  congr 1
  ext x
  simp [and_comm]

/-- Adding a new vertex to the left side adds exactly its neighbours on the right. -/
public theorem card_interedges_insert_left {A : Finset V} (B : Finset V) {v : V} (hv : v ∉ A) :
    (G.interedges (insert v A) B).card =
      (G.interedges A B).card + (G.neighborFinset v ∩ B).card := by
  rw [card_interedges_eq_sum_card_neighbors, sum_insert hv, add_comm,
    ← card_interedges_eq_sum_card_neighbors]

omit [Fintype V] [DecidableEq V] in
private theorem swap_count (A B : Finset V) :
    (G.interedges A B).card = (G.interedges B A).card := by
  have hsym := G.symm
  exact Rel.card_interedges_comm A B

/-- Adding a new vertex to the right side adds exactly its neighbours on the left. -/
public theorem card_interedges_insert_right (A : Finset V) {B : Finset V} {v : V} (hv : v ∉ B) :
    (G.interedges A (insert v B)).card =
      (G.interedges A B).card + (G.neighborFinset v ∩ A).card := by
  rw [swap_count G A (insert v B), card_interedges_insert_left G A hv, swap_count G B A]

private theorem neighbors_insert_self (A : Finset V) (v : V) :
    G.neighborFinset v ∩ insert v A = G.neighborFinset v ∩ A := by
  ext z
  by_cases hv : z = v <;> simp [hv]

/-- Moving a vertex into a cut side changes its crossing edge count by the difference
between the old and the new cross-degrees of that vertex. -/
public theorem card_crossing_move {A : Finset V} {v : V} (hv : v ∉ A) :
    (G.interedges (insert v A) (insert v A)ᶜ).card + (G.neighborFinset v ∩ A).card =
      (G.interedges A Aᶜ).card + (G.neighborFinset v ∩ Aᶜ).card := by
  let B := (insert v A)ᶜ
  have hb : v ∉ B := by simp [B]
  have hu : insert v B = Aᶜ := insert_compl_insert hv
  have hl := G.card_interedges_insert_left B hv
  have hr := G.card_interedges_insert_right A hb
  rw [hu] at hr
  have hd : G.neighborFinset v ∩ Aᶜ = G.neighborFinset v ∩ B := hu ▸ neighbors_insert_self G B v
  change (G.interedges (insert v A) B).card + _ = _
  rw [hl, hr, hd]
  omega

/-- Adding a vertex adds twice its degree into the old set to the ordered internal edge count. -/
public theorem card_internal_insert {A : Finset V} {v : V} (hv : v ∉ A) :
    (G.interedges (insert v A) (insert v A)).card =
      (G.interedges A A).card + 2 * (G.neighborFinset v ∩ A).card := by
  rw [card_interedges_insert_left G _ hv, card_interedges_insert_right G _ hv,
    neighbors_insert_self]
  omega

end SimpleGraph
