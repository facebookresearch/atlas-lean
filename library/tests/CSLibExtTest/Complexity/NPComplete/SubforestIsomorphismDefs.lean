/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SubforestIsomorphismDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SubforestIsomorphism

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.SubgraphIsomorphism
  (SubgraphIsomorphismInstance GraphHost)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : SubgraphIsomorphismInstance) :
    subforestIsomorphismDec (bitEncode i) = true ↔ WellFormed i ∧ SubgraphIsomorphism.SubgraphIsomorphismFeasible i := by
  simp [subforestIsomorphismDec, bitDecode_bitEncode]

/-- The single edge `0 - 1` is a tree. -/
private theorem isTree_edge : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).IsTree := by
  refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨⟨fun u v => ?_⟩, ?_⟩
  · fin_cases u <;> fin_cases v
    · rfl
    · exact SimpleGraph.Adj.reachable (by simp [Cslib.Complexity.Karp.edgeGraph])
    · exact SimpleGraph.Adj.reachable (by simp [Cslib.Complexity.Karp.edgeGraph])
    · rfl
  · have : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).edgeSet = {s(0, 1)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v => fin_cases u <;> fin_cases v <;> simp [Cslib.Complexity.Karp.edgeGraph]
    rw [Nat.card_coe_set_eq, this, Set.ncard_singleton, Nat.card_eq_fintype_card,
      Fintype.card_fin]

/-- A single edge embeds in the tree that is a single edge. -/
example :
    subforestIsomorphismDec
        (bitEncode ((2, [(0, 1)], 2, [(0, 1)]) : SubgraphIsomorphismInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold SubgraphIsomorphism.WellFormed; decide, isTree_edge,
    isTree_edge.isAcyclic⟩, id, Function.injective_id, fun e he h1 h2 => by
      simp at he
      subst he
      simp [GraphHost, Cslib.Complexity.Karp.edgeGraph]⟩

/-- A host that is not a tree is malformed, although the empty pattern embeds in it. -/
example :
    SubgraphIsomorphism.SubgraphIsomorphismFeasible
        ((2, [], 0, []) : SubgraphIsomorphismInstance) ∧
      subforestIsomorphismDec (bitEncode ((2, [], 0, []) : SubgraphIsomorphismInstance)) =
        false := by
  have hw : ¬ WellFormed ((2, [], 0, []) : SubgraphIsomorphismInstance) := by
    rintro ⟨-, h, -⟩
    have := h.connected.preconnected 0 1
    have hbot : GraphHost ((2, [], 0, []) : SubgraphIsomorphismInstance) = ⊥ := by
      ext u v
      simp [GraphHost, Cslib.Complexity.Karp.edgeGraph]
    rw [hbot, SimpleGraph.reachable_bot] at this
    exact absurd this (by decide)
  exact ⟨⟨Fin.elim0, fun a => a.elim0, by simp⟩,
    by simp [subforestIsomorphismDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : subforestIsomorphismDec [true] = false := by
  have h : bitDecode (α := SubgraphIsomorphismInstance) [true] = none := rfl
  simp [subforestIsomorphismDec, h]

end MetaMathlibExt.Complexity.NPComplete.SubforestIsomorphism
