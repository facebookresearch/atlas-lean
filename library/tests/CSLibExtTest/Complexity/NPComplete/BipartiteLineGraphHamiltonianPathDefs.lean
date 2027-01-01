/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPathDefs
import CSLibExt.Complexity.NPComplete.ChromaticNumberLineGraphsHardness
import MathlibExt.Combinatorics.SimpleGraph.ClawFreeDomination
import MathlibExt.Combinatorics.SimpleGraph.ClawFreeIndependencePoly

/-! # HAMILTONIAN PATH on line graphs of bipartite graphs: tests of the definitions -/

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPath

open HamiltonianPathUndirected
open ChromaticNumberLineGraphs (linePairs exists_linePairs_iso)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

-- On a decoded instance the decision problem is well-formedness and feasibility.
private theorem dec_eq (i : HamiltonianPathUndirectedInstance) :
    bipartiteLineGraphHamiltonianPathDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianPathUndirectedFeasible i := by
  simp [bipartiteLineGraphHamiltonianPathDec, bitDecode_bitEncode]

-- `linePairs es` gives the line graph of a bipartite graph if every edge in `es` joins an even
-- vertex to an odd one.
private theorem isBipartiteLineGraph (n : ℕ) (es : List (ℕ × ℕ))
    (h : GraphColoring.WellFormed (n, es, 0)) (hc : ∀ e ∈ es, e.1 % 2 ≠ e.2 % 2) :
    IsBipartiteLineGraph (Graph (es.length, linePairs es)) := by
  obtain ⟨φ, -⟩ := exists_linePairs_iso h
  refine ⟨n, _, ⟨.mk (fun v => ⟨v % 2, Nat.mod_lt _ two_pos⟩) fun {u v} huv h' => ?_⟩, ⟨φ⟩⟩
  have h₁ : (u : ℕ) % 2 = v % 2 := congrArg Fin.val h'
  exact huv.2.elim (fun h => hc _ h h₁) fun h => hc _ h h₁.symm

-- The path `0, 1, 2` is the line graph of the path `0, 1, 2, 3`.
private theorem path_wellFormed : WellFormed (3, [(0, 1), (1, 2)]) :=
  ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, isBipartiteLineGraph 4
    [(0, 1), (1, 2), (2, 3)] (by unfold GraphColoring.WellFormed; decide) (by decide)⟩

private theorem path_feasible (es : List (ℕ × ℕ)) (h : (0, 1) ∈ es) (h' : (1, 2) ∈ es) :
    HamiltonianPathUndirectedFeasible (3, es) := by
  let p : List (Fin 3) := [0, 1, 2]
  refine ⟨p, (by decide : p.Nodup), rfl, (by decide : ∀ v, v ∈ p), fun j hj => ?_⟩
  rcases j with _ | _ | j
  · exact ⟨(by decide : (0 : Fin 3) ≠ 1), .inl h⟩
  · exact ⟨(by decide : (1 : Fin 3) ≠ 2), .inl h'⟩
  · have : j + 3 < 3 := hj
    omega

example : bipartiteLineGraphHamiltonianPathDec (bitEncode (3, [(0, 1), (1, 2)])) = true :=
  (dec_eq _).2 ⟨path_wellFormed, path_feasible _ (by decide) (by decide)⟩

-- Two edges without a common end have a line graph without edges, which has no Hamiltonian path.
example : WellFormed (2, []) ∧ bipartiteLineGraphHamiltonianPathDec (bitEncode
    ((2, []) : HamiltonianPathUndirectedInstance)) = false := by
  refine ⟨⟨by unfold HamiltonianPathUndirected.WellFormed; decide, isBipartiteLineGraph 4
    [(0, 1), (2, 3)] (by unfold GraphColoring.WellFormed; decide) (by decide)⟩, ?_⟩
  rw [Bool.eq_false_iff, ne_eq, dec_eq]
  rintro ⟨-, p, -, hp, -, h⟩
  have := (h 0 (by omega)).2
  simp at this

-- A repeated edge is malformed, although the graph has a Hamiltonian path.
example : HamiltonianPathUndirectedFeasible (3, [(0, 1), (0, 1), (1, 2)]) ∧
    bipartiteLineGraphHamiltonianPathDec (bitEncode (3, [(0, 1), (0, 1), (1, 2)])) = false := by
  refine ⟨path_feasible _ (by decide) (by decide), ?_⟩
  rw [Bool.eq_false_iff, ne_eq, dec_eq]
  exact fun h => absurd h.1.1 (by unfold HamiltonianPathUndirected.WellFormed; decide)

-- The claw is not a line graph.
example : ¬IsBipartiteLineGraph (SimpleGraph.starGraph (0 : Fin 4)) := by
  rintro ⟨k, H, -, ⟨φ⟩⟩
  exact H.lineGraph.isClawFree_iff_not_isIndContained.1 H.isClawFree_lineGraph φ.isIndContained

-- A lone continuation bit decodes to no instance.
example : bipartiteLineGraphHamiltonianPathDec [true] = false := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [true] = none := rfl
  simp [bipartiteLineGraphHamiltonianPathDec, h]

end MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPath
