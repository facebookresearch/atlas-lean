/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.MulticolorStarRamsey
import Mathlib.Data.Fin.VecNotation

open SimpleGraph Finset

-- Exactly two even targets: (2,4,3) forces at 7, rather than 8.
example : IsLeast {n | ForcesStars n ![2, 4, 3]} 7 := by
  convert burrRoberts_starRamsey ![2, 4, 3] (by decide) using 1; decide

-- Exactly one even target: (2,3,3) does not receive the parity improvement.
example : IsLeast {n | ForcesStars n ![2, 3, 3]} 7 := by
  convert burrRoberts_starRamsey ![2, 3, 3] (by decide) using 1; decide

-- Three targets of three leaves: color the edges on seven vertices by undirected cyclic
-- distance. Every vertex has exactly two neighbors of each color; eight vertices force a claw.
private def distColor (x y : Fin 7) : Fin 3 :=
  ⟨(min (x - y).val (y - x).val - 1) % 3, Nat.mod_lt _ (by decide)⟩

private def cyclic : TopEdgeLabeling (Fin 7) (Fin 3) :=
  EdgeLabeling.mk (fun x y _ => distColor x y) (by intro x y _; simp [distColor, min_comm])

private lemma cyclic_degree (i : Fin 3) (v : Fin 7) : (cyclic.labelGraph i).degree v = 2 := by
  have adj (w : Fin 7) : (cyclic.labelGraph i).Adj v w ↔ v ≠ w ∧ distColor v w = i := by
    rw [TopEdgeLabeling.labelGraph_adj]
    change (∃ _ : v ≠ w, distColor v w = i) ↔ _
    simp
  have eq : (cyclic.labelGraph i).neighborFinset v =
      univ.filter fun w => v ≠ w ∧ distColor v w = i := by
    ext w; simp only [mem_neighborFinset, mem_filter, mem_univ, true_and, adj]
  rw [← card_neighborFinset_eq_degree, eq]
  exact (by decide +kernel : ∀ (v : Fin 7) (i : Fin 3),
    (univ.filter fun w => v ≠ w ∧ distColor v w = i).card = 2) v i

example : ForcesStars 8 (fun _ : Fin 3 => 3) ∧
    ∀ i, ¬Nonempty ((starGraph (none : Option (Fin 3))).Copy (cyclic.labelGraph i)) := by
  constructor
  · exact (show IsLeast {n | ForcesStars n (fun _ : Fin 3 => 3)} 8 by
      convert burrRoberts_starRamsey (fun _ : Fin 3 => 3) (by decide) using 1; decide).1
  · rintro i ⟨f⟩
    have h := Fintype.card_le_of_embedding (f.mapNeighborSet none)
    rw [card_neighborSet_eq_degree, degree_starGraph_center, card_neighborSet_eq_degree,
      cyclic_degree] at h
    exact (by decide : ¬(Fintype.card (Option (Fin 3)) - 1 ≤ 2)) h
