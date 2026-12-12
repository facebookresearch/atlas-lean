/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetDominationPerfectTriangleFreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetDominationPerfectTriangleFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSet

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : DominatingSetInstance) :
    dominatingSetDominationPerfectTriangleFreeDec (bitEncode i) = true ↔ WellFormed i ∧ DominatingSetFeasible i := by
  simp [dominatingSetDominationPerfectTriangleFreeDec, bitDecode_bitEncode]

/-- A single vertex dominates itself. -/
example : DominatingSet.DominatingSetFeasible ((1, [], 1) : DominatingSet.DominatingSetInstance) :=
  ⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v)⟩

/-- Two vertices without an edge each need to be in the dominating set, so `K = 1` fails. -/
example : ¬ DominatingSet.DominatingSetFeasible ((2, [], 1) : DominatingSet.DominatingSetInstance) := by
  rintro ⟨S, hS, hdom⟩
  have hS' : S.card ≤ 1 := hS
  have hmem : ∀ v, v ∈ S := fun v => (hdom v).resolve_right fun ⟨u, _, h⟩ => by
    simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h
  have := Finset.card_le_card (fun v (_ : v ∈ (Finset.univ : Finset (Fin 2))) => hmem v)
  simp at this
  omega

/-- A bound above the number of vertices is malformed. -/
example : dominatingSetDominationPerfectTriangleFreeDec (bitEncode ((1, [], 2) : DominatingSet.DominatingSetInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 2) : DominatingSet.DominatingSetInstance) := fun h => absurd h.2.2.1 (by decide)
  simp [dominatingSetDominationPerfectTriangleFreeDec, bitDecode_bitEncode, hw]

/-- The triangle is not triangle-free, so it is malformed. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 2), (2, 0)], 1) : DominatingSet.DominatingSetInstance) := by
  rintro ⟨-, -, -, h, -⟩
  apply h {0, 1, 2}
  rw [SimpleGraph.is3Clique_triple_iff]
  simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph]

/-- In a graph on at most one vertex every set is independent, so the smallest dominating sets
and the smallest independent dominating sets have the same size. -/
private theorem isDominationPerfect_one :
    IsDominationPerfect (Graph ((1, [], 1) : DominatingSetInstance)) := by
  intro U
  unfold SimpleGraph.dominationNumber SimpleGraph.indepDominationNumber
  congr 1
  ext k
  refine exists_congr fun S => and_congr_right fun _ => ?_
  exact ⟨fun h => ⟨fun a _ b _ hab => absurd (Subsingleton.elim a b) hab, h⟩, fun h => h.2⟩

/-- A single vertex is triangle-free and domination perfect, and it dominates itself. -/
example :
    dominatingSetDominationPerfectTriangleFreeDec
      (bitEncode ((1, [], 1) : DominatingSetInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold DominatingSet.WellFormed; decide, by decide, by decide,
    SimpleGraph.cliqueFree_of_card_lt (by simp), isDominationPerfect_one⟩,
    ⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v)⟩⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : dominatingSetDominationPerfectTriangleFreeDec [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [dominatingSetDominationPerfectTriangleFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetDominationPerfectTriangleFree
