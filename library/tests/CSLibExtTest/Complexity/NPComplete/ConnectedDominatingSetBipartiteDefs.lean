/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetBipartiteDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSet
  (ConnectedDominatingSetInstance Graph ConnectedDominatingSetFeasible)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ConnectedDominatingSetInstance) :
    connectedDominatingSetBipartiteDec (bitEncode i) = true ↔ WellFormed i ∧ ConnectedDominatingSetFeasible i := by
  simp [connectedDominatingSetBipartiteDec, bitDecode_bitEncode]

/-- A single vertex dominates itself, and the subgraph it induces is connected. -/
private theorem feasible_one (es : List (ℕ × ℕ)) (K : ℕ) (hK : 1 ≤ K) :
    ConnectedDominatingSetFeasible ((1, es, K) : ConnectedDominatingSetInstance) := by
  have : Nonempty (↑(Finset.univ : Finset (Fin 1)) : Set (Fin 1)) := ⟨⟨0, by simp⟩⟩
  exact ⟨Finset.univ, by simpa using hK, fun v => Or.inl (Finset.mem_univ v),
    ⟨fun u v => by rw [Subsingleton.elim u v]⟩⟩

/-- A graph without edges is bipartite. -/
private theorem isBipartite_nil (n K : ℕ) :
    (Graph ((n, [], K) : ConnectedDominatingSetInstance)).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun h => by simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩

/-- A single vertex is a connected dominating set of size `1`. -/
example :
    connectedDominatingSetBipartiteDec
        (bitEncode ((1, [], 1) : ConnectedDominatingSetInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold ConnectedDominatingSet.WellFormed; decide, isBipartite_nil _ _,
    by decide, by decide⟩, feasible_one _ _ le_rfl⟩

/-- Two vertices without an edge each need to be in the dominating set, so `K = 1` fails. -/
private theorem infeasible_two : ¬ ConnectedDominatingSetFeasible
    ((2, [], 1) : ConnectedDominatingSetInstance) := by
  rintro ⟨S, hS, hdom, -⟩
  have hS' : S.card ≤ 1 := hS
  have hmem : ∀ v, v ∈ S := fun v => (hdom v).resolve_right fun ⟨u, _, h⟩ => by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h
  have := Finset.card_le_card (fun v (_ : v ∈ (Finset.univ : Finset (Fin 2))) => hmem v)
  simp at this
  omega

/-- Two isolated vertices are rejected with the bound `1`. -/
example :
    WellFormed ((2, [], 1) : ConnectedDominatingSetInstance) ∧
      connectedDominatingSetBipartiteDec
        (bitEncode ((2, [], 1) : ConnectedDominatingSetInstance)) = false :=
  ⟨⟨by unfold ConnectedDominatingSet.WellFormed; decide, isBipartite_nil _ _, by decide,
    by decide⟩, by simp [connectedDominatingSetBipartiteDec, bitDecode_bitEncode, infeasible_two]⟩

/-- A bound above the number of vertices is malformed. -/
example :
    connectedDominatingSetBipartiteDec
        (bitEncode ((1, [], 2) : ConnectedDominatingSetInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 2) : ConnectedDominatingSetInstance) :=
    fun h => absurd h.2.2.2 (by decide)
  simp [connectedDominatingSetBipartiteDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : connectedDominatingSetBipartiteDec [true] = false := by
  have h : bitDecode (α := ConnectedDominatingSetInstance) [true] = none := rfl
  simp [connectedDominatingSetBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetBipartite
