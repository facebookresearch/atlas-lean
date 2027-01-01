/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPathHardness
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # SAT reduces to HAMILTONIAN PATH on line graphs of bipartite graphs: tests -/

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPath

open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.BitstringEncoding (bitEncode)

-- The complete bipartite graph between the vertices `k, k + 1, k + 2` and the next three.
private abbrev block (k : ℕ) : List (ℕ × ℕ) :=
  [(k, k + 3), (k, k + 4), (k, k + 5), (k + 1, k + 3), (k + 1, k + 4), (k + 1, k + 5),
    (k + 2, k + 3), (k + 2, k + 4), (k + 2, k + 5)]

private instance (n : ℕ) (es : List (ℕ × ℕ)) : DecidableRel (edgeGraph n es).Adj :=
  fun _ _ => decidable_of_iff _ adj_iff.symm

-- Nine edges, a pendant edge at each of the six vertices, and three edges for the ends of the path.
example : (root 6 (block 0)).length = 18 := by decide

example : root 6 (block 0) = block 0 ++ [(0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11),
    (6, 12), (0, 13), (13, 14)] := by decide

-- The degrees can be computed, whichever instance their definition uses.
private theorem regular {n : ℕ} {es : List (ℕ × ℕ)} {i : (edgeGraph n es).LocallyFinite}
    (h : ∀ v, (Finset.univ.filter fun u => (edgeGraph n es).Adj v u).card = 3) :
    @SimpleGraph.IsRegularOfDegree _ (edgeGraph n es) i 3 := fun v => by
  rw [← h v, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp

-- The complete bipartite graph `block 0` has the Hamiltonian circuit `0, 3, 1, 4, 2, 5`.
example : bipartiteLineGraphHamiltonianPathDec (bitEncode (toInstance (6, block 0))) = true := by
  have hw : Simple 6 (block 0) := by unfold Simple GraphColoring.WellFormed; decide
  have hd : ∀ v, (Finset.univ.filter fun u => (edgeGraph 6 (block 0)).Adj v u).card = 3 := by
    decide +kernel
  exact (dec_iff hw (by decide) (regular hd)
    ((isBipartite_iff hw).2 ⟨fun v => decide (v < 3), by decide⟩)).2
      (.of_cyclic_list _ [0, 3, 1, 4, 2, 5, 0] (by decide) rfl (by decide +kernel) (by decide)
        (by decide) (by decide))

-- Two disjoint copies of this graph have no Hamiltonian circuit.
example : bipartiteLineGraphHamiltonianPathDec
    (bitEncode (toInstance (12, block 0 ++ block 6))) = false := by
  have hw : Simple 12 (block 0 ++ block 6) := by unfold Simple GraphColoring.WellFormed; decide
  have hd : ∀ v, (Finset.univ.filter fun u =>
      (edgeGraph 12 (block 0 ++ block 6)).Adj v u).card = 3 := by decide +kernel
  rw [Bool.eq_false_iff, ne_eq, dec_iff hw (by decide) (regular hd)
    ((isBipartite_iff hw).2 ⟨fun v => decide (v % 6 < 3), by decide⟩)]
  intro h
  have side : ∀ u v : Fin 12, (edgeGraph 12 (block 0 ++ block 6)).Adj u v → (u < 6 ↔ v < 6) := by
    decide +kernel
  have sides {u v : Fin 12} (p : (edgeGraph 12 (block 0 ++ block 6)).Walk u v) :
      u < 6 ↔ v < 6 := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (side _ _ h).trans ih
  obtain ⟨p⟩ := h.connected.preconnected 0 6
  exact absurd (sides p) (by decide)

-- The problem is NP-hard.
example : Cslib.Complexity.NPHard bipartiteLineGraphHamiltonianPathDec :=
  .of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_bipartiteLineGraphHamiltonianPath

end MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPath
