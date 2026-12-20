/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraph

open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DegreeBoundedConnectedSubgraphInstance) :
    degreeBoundedConnectedSubgraphDec (bitEncode i) = true ↔
      WellFormed i ∧ DegreeBoundedConnectedSubgraphFeasible i := by
  simp [degreeBoundedConnectedSubgraphDec, bitDecode_bitEncode]

/-- The path `0 — 1 — 2`, degree bound `d`, edge bound `2`. -/
private abbrev path (d : ℕ) : DegreeBoundedConnectedSubgraphInstance :=
  (3, [(0, 1), (1, 2)], d, 2)

/-- The path is connected. -/
private theorem path_connected : (edgeGraph 3 [(0, 1), (1, 2)]).Connected := by
  have h01 : (edgeGraph 3 [(0, 1), (1, 2)]).Adj 0 1 := by simp [edgeGraph]
  have h12 : (edgeGraph 3 [(0, 1), (1, 2)]).Adj 1 2 := by simp [edgeGraph]
  have r : ∀ v, (edgeGraph 3 [(0, 1), (1, 2)]).Reachable 0 v := by
    intro v
    fin_cases v
    · exact .refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  exact ⟨fun u v => (r u).symm.trans (r v)⟩

/-- On three vertices every degree is below `3`. -/
private theorem path_degree_le (v : Fin 3)
    (inst : Fintype ((edgeGraph 3 [(0, 1), (1, 2)]).neighborSet v)) :
    (edgeGraph 3 [(0, 1), (1, 2)]).degree v ≤ 2 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  have := Fintype.card_subtype_lt (p := fun x => x ∈ (edgeGraph 3 [(0, 1), (1, 2)]).neighborSet v)
    (x := v) (by simp)
  simp only [Fintype.card_fin] at this
  have e : Fintype.card ((edgeGraph 3 [(0, 1), (1, 2)]).neighborSet v) =
      Fintype.card {x // x ∈ (edgeGraph 3 [(0, 1), (1, 2)]).neighborSet v} :=
    Fintype.card_congr (Equiv.refl _)
  omega

/-- With degree bound `2` both path edges form a connected subgraph. -/
private theorem path_feasible : DegreeBoundedConnectedSubgraphFeasible (path 2) :=
  ⟨[(0, 1), (1, 2)], List.Sublist.refl _, le_rfl, path_connected, fun v => path_degree_le v _⟩

/-- The path is well formed for degree bounds up to `3`. -/
private theorem path_wellFormed (d : ℕ) (hd : d ≤ 3) : WellFormed (path d) :=
  ⟨by dsimp only; decide, hd, by dsimp only; decide, by dsimp only; decide⟩

/-- The decision problem accepts the path with degree bound `2`. -/
example : degreeBoundedConnectedSubgraphDec (bitEncode (path 2)) = true := by
  simp [degreeBoundedConnectedSubgraphDec, bitDecode_bitEncode, path_wellFormed 2 (by decide),
    path_feasible]

/-- With degree bound `1` it is rejected: the edge bound forces both edges, and the middle
vertex then has two neighbors. -/
example : WellFormed (path 1) ∧
    degreeBoundedConnectedSubgraphDec (bitEncode (path 1)) = false := by
  classical
  have hf : ¬ DegreeBoundedConnectedSubgraphFeasible (path 1) := by
    rintro ⟨es, hsub, hlen, -, hdeg⟩
    have : es = [(0, 1), (1, 2)] := hsub.eq_of_length (le_antisymm hsub.length_le hlen)
    subst this
    have hinj : Function.Injective fun j : Fin 2 =>
        (⟨if j = 0 then 0 else 2, by fin_cases j <;> simp [edgeGraph]⟩ :
          (edgeGraph 3 [(0, 1), (1, 2)]).neighborSet 1) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    have h2 := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree] at h2
    have h1 : (edgeGraph 3 [(0, 1), (1, 2)]).degree 1 ≤ 1 := by convert hdeg 1
    omega
  exact ⟨path_wellFormed 1 (by decide),
    by simp [degreeBoundedConnectedSubgraphDec, bitDecode_bitEncode, hf]⟩

/-- Malformed but feasible: the degree bound `4` exceeds the three vertices; the path meets it,
and the decision problem rejects the instance only through `WellFormed`. -/
example : DegreeBoundedConnectedSubgraphFeasible (path 4) ∧ ¬ WellFormed (path 4) ∧
    degreeBoundedConnectedSubgraphDec (bitEncode (path 4)) = false := by
  have hw : ¬ WellFormed (path 4) := fun h => absurd h.2.1 (by decide)
  exact ⟨⟨[(0, 1), (1, 2)], List.Sublist.refl _, le_rfl, path_connected,
    fun v => (path_degree_le v _).trans (by decide)⟩, hw,
    by simp [degreeBoundedConnectedSubgraphDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the edge bound `3` exceeds the two edges, or the edge bound `0`. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 2)], 2, 3) : DegreeBoundedConnectedSubgraphInstance) ∧
    ¬ WellFormed ((3, [(0, 1), (1, 2)], 2, 0) : DegreeBoundedConnectedSubgraphInstance) :=
  ⟨fun h => absurd h.2.2.2 (by decide), fun h => absurd h.2.2.1 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : degreeBoundedConnectedSubgraphDec [true] = false := by
  have h : bitDecode (α := DegreeBoundedConnectedSubgraphInstance) [true] = none := rfl
  simp [degreeBoundedConnectedSubgraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraph
