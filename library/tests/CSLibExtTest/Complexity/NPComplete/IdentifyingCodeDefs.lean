/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IdentifyingCodeDefs

namespace MetaMathlibExt.Complexity.NPComplete.IdentifyingCode

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : IdentifyingCodeInstance) :
    identifyingCodeDec (bitEncode i) = true ↔ WellFormed i ∧ IdentifyingCodeFeasible i := by
  simp [identifyingCodeDec, bitDecode_bitEncode]

/-- The single edge on two vertices is connected. -/
private theorem edge_connected (K : ℕ) :
    SimpleGraph.Connected <| Graph ((2, [(0, 1)], K) : IdentifyingCodeInstance) := by
  have h : (Graph ((2, [(0, 1)], K) : IdentifyingCodeInstance)).Adj 0 1 := by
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

/-- One vertex is identified by itself. -/
private theorem one_feasible : IdentifyingCodeFeasible ((1, [], 1) : IdentifyingCodeInstance) :=
  ⟨Finset.univ, by simp, fun v => ⟨v, Finset.mem_univ v, by simp⟩,
    fun u v h => absurd (Subsingleton.elim u v) h⟩

/-- One vertex with no edge is connected. -/
private theorem one_connected : (Graph ((1, [], 1) : IdentifyingCodeInstance)).Connected :=
  SimpleGraph.Connected.mk fun u v => by rw [Subsingleton.elim u v]

/-- The two ends of a single edge have the same closed neighbourhood, so no code separates
them. -/
private theorem edge_not_feasible :
    ¬ IdentifyingCodeFeasible ((2, [(0, 1)], 2) : IdentifyingCodeInstance) := by
  rintro ⟨C, -, -, hsep⟩
  obtain ⟨c, -, hc⟩ := hsep 0 1 (by decide)
  have h : (Graph ((2, [(0, 1)], 2) : IdentifyingCodeInstance)).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  apply hc
  fin_cases c
  · simp [SimpleGraph.dist_eq_one_iff_adj.2 h]
  · simp [SimpleGraph.dist_eq_one_iff_adj.2 h.symm]

/-- The decision problem accepts the encoding of one vertex with bound `1`. -/
example : identifyingCodeDec (bitEncode ((1, [], 1) : IdentifyingCodeInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by decide, one_connected, by decide⟩, one_feasible⟩

/-- It rejects the single edge, a well-formed connected graph with no identifying code. -/
example : WellFormed ((2, [(0, 1)], 2) : IdentifyingCodeInstance) ∧
    identifyingCodeDec (bitEncode ((2, [(0, 1)], 2) : IdentifyingCodeInstance)) = false :=
  ⟨⟨by decide, edge_connected 2, by decide⟩, by
    simp [identifyingCodeDec, bitDecode_bitEncode, edge_not_feasible]⟩

/-- It rejects a malformed feasible instance: the bound `2` exceeds the one vertex, and only the
requirement `K ≤ |V|` rejects it. -/
example : IdentifyingCodeFeasible ((1, [], 2) : IdentifyingCodeInstance) ∧
    identifyingCodeDec (bitEncode ((1, [], 2) : IdentifyingCodeInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 2) : IdentifyingCodeInstance) := fun h =>
    absurd h.2.2 (by decide)
  refine ⟨⟨Finset.univ, by simp, fun v => ⟨v, Finset.mem_univ v, by simp⟩,
    fun u v h => absurd (Subsingleton.elim u v) h⟩, ?_⟩
  simp [identifyingCodeDec, bitDecode_bitEncode, hw]

/-- The graph with no vertex is malformed: Mathlib's `Connected` asks for a vertex. -/
example : identifyingCodeDec (bitEncode ((0, [], 0) : IdentifyingCodeInstance)) = false := by
  have hw : ¬ WellFormed ((0, [], 0) : IdentifyingCodeInstance) := fun h =>
    h.2.1.nonempty.elim fun v => v.elim0
  simp [identifyingCodeDec, bitDecode_bitEncode, hw]

/-- Malformed: a loop. -/
example : ¬ WellFormed ((1, [(0, 0)], 1) : IdentifyingCodeInstance) := fun h =>
  absurd h.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : identifyingCodeDec [true] = false := by
  have h : bitDecode (α := IdentifyingCodeInstance) [true] = none := rfl
  simp [identifyingCodeDec, h]

end MetaMathlibExt.Complexity.NPComplete.IdentifyingCode
