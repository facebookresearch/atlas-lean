/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GeodeticSetDefs

namespace MetaMathlibExt.Complexity.NPComplete.GeodeticSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : GeodeticSetInstance) :
    geodeticSetDec (bitEncode i) = true ↔ WellFormed i ∧ GeodeticSetFeasible i := by
  simp [geodeticSetDec, bitDecode_bitEncode]

/-- The single edge on two vertices is connected. -/
private theorem edge_connected (K : ℕ) :
    SimpleGraph.Connected <| Graph ((2, [(0, 1)], K) : GeodeticSetInstance) := by
  have h : (Graph ((2, [(0, 1)], K) : GeodeticSetInstance)).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine SimpleGraph.Connected.mk fun u v => ?_
  fin_cases u <;> fin_cases v
  · rfl
  · exact h.reachable
  · exact h.symm.reachable
  · rfl

/-- A walk of length `0` stays at its start. -/
private theorem mem_support_of_length_zero {V : Type*} {G : SimpleGraph V} {u v x : V}
    (p : G.Walk u v) (hp : p.length = 0) (hx : x ∈ p.support) : x = u := by
  cases p with
  | nil => simpa using hx
  | cons _ _ => simp at hp

/-- On the single edge both vertices lie on the shortest walk between `0` and `1`. -/
private theorem edge_feasible : GeodeticSetFeasible ((2, [(0, 1)], 2) : GeodeticSetInstance) := by
  have h : (Graph ((2, [(0, 1)], 2) : GeodeticSetInstance)).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨Finset.univ, by simp, fun x => ⟨0, by simp, 1, by simp, h.toWalk, ?_, ?_⟩⟩
  · rw [SimpleGraph.dist_eq_one_iff_adj.2 h]
    rfl
  · fin_cases x <;> simp

/-- One vertex is not geodetic on the single edge: a shortest walk from a vertex to itself has
length `0`, so it misses the other vertex. -/
private theorem edge_one_not_feasible :
    ¬ GeodeticSetFeasible ((2, [(0, 1)], 1) : GeodeticSetInstance) := by
  rintro ⟨S, hS, h⟩
  obtain ⟨u, hu, v, hv, p, hp, hx⟩ := h 0
  obtain ⟨u', hu', v', hv', p', hp', hx'⟩ := h 1
  obtain rfl : u = v := Finset.card_le_one.1 hS u hu v hv
  obtain rfl : u' = v' := Finset.card_le_one.1 hS u' hu' v' hv'
  rw [SimpleGraph.dist_self] at hp hp'
  have e1 := mem_support_of_length_zero p hp hx
  have e2 := mem_support_of_length_zero p' hp' hx'
  have := Finset.card_le_one.1 hS u hu u' hu'
  subst this
  exact absurd (e1.trans e2.symm) (by decide)

/-- The decision problem accepts the encoding of the single edge with bound `2`. -/
example : geodeticSetDec (bitEncode ((2, [(0, 1)], 2) : GeodeticSetInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by decide, edge_connected 2, by decide⟩, edge_feasible⟩

/-- It rejects the single edge with bound `1`, a well-formed instance of geodetic number two. -/
example : WellFormed ((2, [(0, 1)], 1) : GeodeticSetInstance) ∧
    geodeticSetDec (bitEncode ((2, [(0, 1)], 1) : GeodeticSetInstance)) = false :=
  ⟨⟨by decide, edge_connected 1, by decide⟩, by
    simp [geodeticSetDec, bitDecode_bitEncode, edge_one_not_feasible]⟩

/-- It rejects two isolated vertices: each lies on the trivial walk from itself to itself, so the
instance is feasible, and only the connectivity requirement rejects it. -/
example : GeodeticSetFeasible ((2, [], 2) : GeodeticSetInstance) ∧
    geodeticSetDec (bitEncode ((2, [], 2) : GeodeticSetInstance)) = false := by
  have hw : ¬ WellFormed ((2, [], 2) : GeodeticSetInstance) := by
    rintro ⟨-, hc, -⟩
    obtain ⟨p⟩ := hc.preconnected 0 1
    cases p with
    | cons h _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h
  refine ⟨⟨Finset.univ, by simp, fun x => ⟨x, by simp, x, by simp, .nil, by simp, by simp⟩⟩, ?_⟩
  simp [geodeticSetDec, bitDecode_bitEncode, hw]

/-- Malformed: the bound `0`. -/
example : ¬ WellFormed ((2, [(0, 1)], 0) : GeodeticSetInstance) := fun h =>
  absurd h.2.2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : geodeticSetDec [true] = false := by
  have h : bitDecode (α := GeodeticSetInstance) [true] = none := rfl
  simp [geodeticSetDec, h]

end MetaMathlibExt.Complexity.NPComplete.GeodeticSet
