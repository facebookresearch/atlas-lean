/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SubgraphIsomorphismOuterplanarDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SubgraphIsomorphismOuterplanar

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.SubgraphIsomorphism
  (SubgraphIsomorphismInstance GraphHost)
open MathlibExt.GraphTheory.BookThicknessOfSubdivisionsWanted (HasBookEmbedding)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : SubgraphIsomorphismInstance) :
    subgraphIsomorphismOuterplanarDec (bitEncode i) = true ↔ WellFormed i ∧ SubgraphIsomorphism.SubgraphIsomorphismFeasible i := by
  simp [subgraphIsomorphismOuterplanarDec, bitDecode_bitEncode]

/-- The single edge `0 - 1` is connected. -/
private theorem connected_edge : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).Connected := by
  refine ⟨fun u v => ?_⟩
  fin_cases u <;> fin_cases v
  · rfl
  · exact SimpleGraph.Adj.reachable (by simp [Cslib.Complexity.Karp.edgeGraph])
  · exact SimpleGraph.Adj.reachable (by simp [Cslib.Complexity.Karp.edgeGraph])
  · rfl

/-- Every graph on two vertices has a one-page book embedding. -/
private theorem hasBookEmbedding_two (G : SimpleGraph (Fin 2)) : HasBookEmbedding G 1 := by
  refine ⟨Fin.val, Fin.val_injective, fun _ => 0, fun _ _ h => ?_⟩
  obtain ⟨v, w, x, y, -, -, -, -, -, -, h⟩ := h
  have := v.isLt
  have := y.isLt
  simp only at h
  omega

/-- A single edge embeds in a single edge, both connected and outerplanar. -/
example :
    subgraphIsomorphismOuterplanarDec
        (bitEncode ((2, [(0, 1)], 2, [(0, 1)]) : SubgraphIsomorphismInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold SubgraphIsomorphism.WellFormed; decide, connected_edge,
    hasBookEmbedding_two _, connected_edge, hasBookEmbedding_two _⟩, id, Function.injective_id,
    fun e he h1 h2 => by
      simp at he
      subst he
      simp [GraphHost, Cslib.Complexity.Karp.edgeGraph]⟩

/-- A pattern without vertices is malformed: a connected graph has a vertex. -/
example :
    subgraphIsomorphismOuterplanarDec
        (bitEncode ((2, [(0, 1)], 0, []) : SubgraphIsomorphismInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 0, []) : SubgraphIsomorphismInstance) :=
    fun h => h.2.2.2.1.nonempty.elim fun v => v.elim0
  simp [subgraphIsomorphismOuterplanarDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : subgraphIsomorphismOuterplanarDec [true] = false := by
  have h : bitDecode (α := SubgraphIsomorphismInstance) [true] = none := rfl
  simp [subgraphIsomorphismOuterplanarDec, h]

end MetaMathlibExt.Complexity.NPComplete.SubgraphIsomorphismOuterplanar
