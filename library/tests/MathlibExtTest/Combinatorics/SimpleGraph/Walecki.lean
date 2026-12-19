/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.Walecki
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange

open SimpleGraph SimpleGraph.Walecki Finset

-- In K₆ the paths have orders (0,1,5,2,4,3), (1,2,0,3,5,4), and (2,3,1,4,0,5).
-- Their six endpoints are all different. Closing the paths through ∞ gives three
-- seven-cycles, not just a 2-regular graph in each color class.
example : (∀ r : Fin 3, (pathFactor 6 r.val).edgeFinset.card = 5) ∧
    (∀ x : Fin 6, ∃! r : Fin 3, (pathFactor 6 r.val).degree x = 1) ∧
    (∀ r : Fin 3, (cycleFactor 6 r.val).edgeFinset.card = 7) := by
  simp only [ExistsUnique]; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

example (r : Fin 3) : ∃ w : (cycleFactor 6 r.val).Walk none none, w.IsHamiltonianCycle := by
  obtain ⟨e⟩ := (odd_cycles 3).1 r
  obtain ⟨u, w, hw⟩ := isHamiltonian_cycleGraph (by decide : 3 ≤ 7) (by decide)
  have h := (hw.map (f := e.toHom) e.bijective).isHamiltonian
  exact h.exists_isHamiltonianCycle none

-- In K₈ the unused edges are ∞--3, 0--6, 1--5 and 2--4: one edge at each vertex.
private def mate8 : Option (Fin 7) → Option (Fin 7)
  | none => some 3
  | some i => ![some 6, some 5, some 4, none, some 2, some 1, some 0] i

example : ∃ M : (⊤ : SimpleGraph (Option (Fin 7))).Subgraph, M.IsPerfectMatching ∧
    (∀ x y, M.Adj x y ↔ mate8 x = y) ∧
    ∀ r : Fin 3, (cycleFactor 7 r.val).edgeFinset.card = 8 := by
  obtain ⟨M, perfect, _, disjoint, cover⟩ := even_cycles_with_matching 3
  refine ⟨M, perfect, ?_, by decide +kernel⟩
  have check : ∀ x y : Option (Fin 7), mate8 x = y ↔
      x ≠ y ∧ ∀ r : Fin 3, ¬(cycleFactor 7 r.val).Adj x y := by decide +kernel
  intro x y; rw [check]; constructor
  · intro edge; exact ⟨M.adj_sub edge, disjoint x y edge⟩
  · rintro ⟨ne, unused⟩; by_contra missing
    obtain ⟨r, edge, _⟩ := cover x y ne missing; exact unused r edge

-- At order two the cycle family is empty. The edge is genuinely matched, not uncovered.
example : ∃ M : (⊤ : SimpleGraph (Option (Fin 1))).Subgraph,
    M.IsPerfectMatching ∧ M.Adj none (some 0) := by
  obtain ⟨M, perfect, _, _, cover⟩ := even_cycles_with_matching 0
  refine ⟨M, perfect, ?_⟩; by_contra missing
  obtain ⟨r, _, _⟩ := cover none (some 0) (by decide) missing; exact r.elim0

-- Every factor really supplies a Mathlib Hamiltonian *path*, not just an edge count.
example (m : ℕ) (r : Fin m) :
    ∃ u v, ∃ p : (pathFactor (2 * m) r.val).Walk u v, p.IsHamiltonian := by
  obtain ⟨e⟩ := (even_paths m).1 r
  let l := List.finRange (2 * m)
  have hn : l ≠ [] := by
    intro h; have he := congrArg List.length h
    simp only [l, List.length_finRange, List.length_nil] at he; have := r.isLt; omega
  have hc : l.IsChain (pathGraph (2 * m)).Adj := by
    rw [List.isChain_iff_getElem]; intro i hi; simp [l, pathGraph_adj]
  let p := Walk.ofSupport l hn hc
  have hp : p.IsHamiltonian := by intro v; simp [p, l, List.count_finRange]
  exact ⟨_, _, p.map e.toHom, hp.map e.bijective⟩

-- Transport an edge partition, not just a Hamiltonian walk, to a different vertex type.
example {V : Type*} (m : ℕ) (e : V ≃ Option (Fin (2 * m))) :
    ∀ edge ∈ (⊤ : SimpleGraph V).edgeSet, ∃! r : Fin m,
      edge ∈ ((cycleFactor (2 * m) r.val).comap e).edgeSet := by
  rintro edge; induction edge using Sym2.ind with | _ x y =>
    intro he; change x ≠ y at he
    exact (odd_cycles m).2 (e x) (e y) (e.injective.ne he)

-- The last factor in K₈ is the matching, not another cycle.
example : (SimpleGraph.toSubgraph (G := ⊤) (cycleFactor 7 3) le_top).IsPerfectMatching :=
  lastFactor_isPerfectMatching 3

-- At orders zero and one the edge partition has no factors.
example : ∀ x y : Fin 0, x ≠ y → ∃! r : Fin 0, (pathFactor 0 r.val).Adj x y :=
  (even_paths 0).2

example : ∀ x y : Option (Fin 0), x ≠ y → ∃! r : Fin 0, (cycleFactor 0 r.val).Adj x y :=
  (odd_cycles 0).2

-- The index does not wrap: past the last sum class there are no edges.
example : pathFactor 6 3 = ⊥ := by
  ext x y
  exact (by decide +kernel : ∀ x y : Fin 6, (pathFactor 6 3).Adj x y ↔ False) x y
