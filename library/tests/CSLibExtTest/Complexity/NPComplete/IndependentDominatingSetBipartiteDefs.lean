/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentDominatingSetBipartiteDefs

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : IndependentDominatingSetInstance) :
    independentDominatingSetBipartiteDec (bitEncode i) = true ↔ DominatingSetBipartite.WellFormed i ∧ IndependentDominatingSetFeasible i := by
  simp [independentDominatingSetBipartiteDec, bitDecode_bitEncode]

/-- A single vertex is an independent set that dominates itself. -/
private theorem feasible_one (es : List (ℕ × ℕ)) : IndependentDominatingSet.IndependentDominatingSetFeasible ((1, es, 1) : IndependentDominatingSet.IndependentDominatingSetInstance) :=
  ⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v),
    fun u _ v _ h => absurd (Subsingleton.elim u v) h⟩

/-- Two vertices without an edge each need to be in the dominating set, so `K = 1` fails. -/
private theorem infeasible_two : ¬ IndependentDominatingSet.IndependentDominatingSetFeasible ((2, [], 1) : IndependentDominatingSet.IndependentDominatingSetInstance) := by
  rintro ⟨S, hS, hdom, -⟩
  have hS' : S.card ≤ 1 := hS
  have hmem : ∀ v, v ∈ S := fun v => (hdom v).resolve_right fun ⟨u, _, h⟩ => by
    simp [IndependentDominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h
  have := Finset.card_le_card (fun v (_ : v ∈ (Finset.univ : Finset (Fin 2))) => hmem v)
  simp at this
  omega

/-- A graph without edges is bipartite. -/
private theorem isBipartite_nil (n K : ℕ) : (IndependentDominatingSet.Graph ((n, [], K) : IndependentDominatingSet.IndependentDominatingSetInstance)).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun h => by simp [IndependentDominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩

/-- A single vertex is an independent set that dominates itself. -/
example : independentDominatingSetBipartiteDec (bitEncode ((1, [], 1) : IndependentDominatingSet.IndependentDominatingSetInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold DominatingSet.WellFormed; decide, isBipartite_nil _ _, by decide⟩, feasible_one _⟩

/-- Two isolated vertices are rejected with the bound `1`. -/
example :
    DominatingSetBipartite.WellFormed ((2, [], 1) : IndependentDominatingSet.IndependentDominatingSetInstance) ∧
      independentDominatingSetBipartiteDec (bitEncode ((2, [], 1) : IndependentDominatingSet.IndependentDominatingSetInstance)) = false :=
  ⟨⟨by unfold DominatingSet.WellFormed; decide, isBipartite_nil _ _, by decide⟩, by simp [independentDominatingSetBipartiteDec, bitDecode_bitEncode, infeasible_two]⟩

/-- The bound `0` is malformed. -/
example : independentDominatingSetBipartiteDec (bitEncode ((1, [], 0) : IndependentDominatingSet.IndependentDominatingSetInstance)) = false := by
  have hw : ¬ DominatingSetBipartite.WellFormed ((1, [], 0) : IndependentDominatingSet.IndependentDominatingSetInstance) := fun h => absurd h.2.2 (by decide)
  simp [independentDominatingSetBipartiteDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : independentDominatingSetBipartiteDec [true] = false := by
  have h : bitDecode (α := IndependentDominatingSetInstance) [true] = none := rfl
  simp [independentDominatingSetBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetBipartite
