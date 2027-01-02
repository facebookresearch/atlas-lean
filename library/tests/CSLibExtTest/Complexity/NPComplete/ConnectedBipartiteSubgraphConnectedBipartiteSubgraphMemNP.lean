/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConnectedBipartiteSubgraphConnectedBipartiteSubgraphMemNP
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases

/-!
# CONNECTED BIPARTITE SUBGRAPH: NP membership tests

The tests decide the path `0 - 1 - 2` with bound `2` (accepted, with all its edges), the
triangle with bound `3` (rejected: its only subgraph with `3` edges is not bipartite), a graph
with an isolated vertex (rejected: no spanning subgraph is connected), the path with bound `0`
(malformed) and an undecodable bit string, and they extract from NP membership a verifier that
accepts a short certificate for the path and rejects every short certificate for the triangle.
-/

namespace CSLibExtTest.Complexity.NPComplete.ConnectedBipartiteSubgraphConnectedBipartiteSubgraphMemNP

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.Complexity.NPComplete.ConnectedBipartiteSubgraph

/-- The path `0 - 1 - 2` with bound `2`. -/
private abbrev path : ConnectedBipartiteSubgraphInstance := (3, [(0, 1), (1, 2)], 2)

/-- The triangle on `0, 1, 2` with bound `3`. -/
private abbrev triangle : ConnectedBipartiteSubgraphInstance := (3, [(0, 1), (1, 2), (0, 2)], 3)

/-- The edge `0 - 1` and the isolated vertex `2`, with bound `1`. -/
private abbrev isolated : ConnectedBipartiteSubgraphInstance := (3, [(0, 1)], 1)

private theorem path_accepted : connectedBipartiteSubgraphDec (bitEncode path) = true := by
  classical
  simp only [connectedBipartiteSubgraphDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, ⟨[(0, 1), (1, 2)], List.Sublist.refl _, by decide, ?_,
    ⟨?_⟩⟩⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    have h01 : (edgeGraph 3 [(0, 1), (1, 2)]).Adj (1 : Fin 3) 0 :=
      ⟨by decide, Or.inr (by simp)⟩
    have h12 : (edgeGraph 3 [(0, 1), (1, 2)]).Adj (1 : Fin 3) 2 :=
      ⟨by decide, Or.inl (by simp)⟩
    refine ⟨1, fun w => ?_⟩
    fin_cases w
    · exact h01.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact h12.reachable
  · refine SimpleGraph.Coloring.mk (fun v => if v.val = 1 then 1 else 0) fun {u v} h => ?_
    change u ≠ v ∧ ((u.val, v.val) ∈ [(0, 1), (1, 2)] ∨ (v.val, u.val) ∈ [(0, 1), (1, 2)])
      at h
    fin_cases u <;> fin_cases v <;> simp at h ⊢

private theorem triangle_rejected :
    connectedBipartiteSubgraphDec (bitEncode triangle) = false := by
  classical
  simp only [connectedBipartiteSubgraphDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, es, hsub, hlen, -, ⟨c⟩⟩
  have hes : es = [(0, 1), (1, 2), (0, 2)] := hsub.eq_of_length_le hlen
  subst hes
  have h01 := c.valid (show (edgeGraph 3 [(0, 1), (1, 2), (0, 2)]).Adj (0 : Fin 3) 1 from
    ⟨by decide, Or.inl (by simp)⟩)
  have h12 := c.valid (show (edgeGraph 3 [(0, 1), (1, 2), (0, 2)]).Adj (1 : Fin 3) 2 from
    ⟨by decide, Or.inl (by simp)⟩)
  have h02 := c.valid (show (edgeGraph 3 [(0, 1), (1, 2), (0, 2)]).Adj (0 : Fin 3) 2 from
    ⟨by decide, Or.inl (by simp)⟩)
  have key : ∀ a b d : Fin 2, a ≠ b → b ≠ d → a ≠ d → False := by decide
  exact key _ _ _ h01 h12 h02

-- With at least two vertices, a vertex that no edge touches makes every spanning subgraph
-- disconnected.
example : connectedBipartiteSubgraphDec (bitEncode isolated) = false := by
  classical
  simp only [connectedBipartiteSubgraphDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, es, hsub, -, hc, -⟩
  have hs := SimpleGraph.mem_support_of_reachable (by decide : (2 : Fin 3) ≠ 0) (hc 2 0)
  obtain ⟨u, hu⟩ := (SimpleGraph.mem_support _).mp hs
  change (2 : Fin 3) ≠ u ∧ (((2 : Fin 3).val, u.val) ∈ es ∨ (u.val, (2 : Fin 3).val) ∈ es)
    at hu
  rcases hu.2 with h | h
  · simpa using hsub.subset h
  · simpa using hsub.subset h

-- The bound must be positive.
example : connectedBipartiteSubgraphDec
    (bitEncode ((3, [(0, 1), (1, 2)], 0) : ConnectedBipartiteSubgraphInstance)) = false := by
  classical
  simp [connectedBipartiteSubgraphDec, WellFormed]

-- A bit string that is not an encoding of an instance is rejected.
example : connectedBipartiteSubgraphDec [true] = false := by
  have hd : bitDecode (α := ConnectedBipartiteSubgraphInstance) [true] = none := rfl
  simp [connectedBipartiteSubgraphDec, hd]

-- NP membership gives a polynomial-time verifier with a short certificate for the path and no
-- short certificate for the triangle.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode path).length ∧ R (bitEncode path, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length →
      R (bitEncode triangle, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := connectedBipartiteSubgraph_mem_NP
  refine ⟨p, R, hR, (h _).mp path_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode triangle, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [triangle_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.ConnectedBipartiteSubgraphConnectedBipartiteSubgraphMemNP
