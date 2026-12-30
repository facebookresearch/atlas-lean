/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PolarityTwoKTwoCFiveFreeInstance) :
    polarityTwoKTwoCFiveFreeDec (bitEncode i) = true ↔ WellFormed i ∧
        PolarityTwoKTwoCFiveFreeFeasible i := by
  simp [polarityTwoKTwoCFiveFreeDec, bitDecode_bitEncode]

/-- The graph of an empty edge list has no edges. -/
private theorem graph_nil_adj (n : ℕ) (u v : Fin n) : ¬ (Graph (n, [])).Adj u v := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- A pattern with an edge is not an induced subgraph of an edgeless graph. -/
private theorem not_indContained_nil {α : Type} (H : SimpleGraph α) {a b : α} (hab : H.Adj a b)
    (n : ℕ) : ¬ H.IsIndContained (Graph (n, [])) := by
  rintro ⟨f⟩
  exact graph_nil_adj n _ _ (f.map_rel_iff.mpr hab)

/-- An edgeless graph is a yes-instance for every vertex count, however large: all vertices go to
the cluster part. -/
example (n : ℕ) : polarityTwoKTwoCFiveFreeDec
    (bitEncode ((n, []) : PolarityTwoKTwoCFiveFreeInstance)) = true := by
  have hw : WellFormed (n, []) :=
    ⟨⟨List.nodup_nil, by simp⟩,
      not_indContained_nil _ (a := Sum.inl 0) (b := Sum.inl 1)
        (SimpleGraph.sum_adj_inl.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))) n,
      not_indContained_nil _ (a := 0) (b := 1)
        (SimpleGraph.cycleGraph_adj.mpr (Or.inr (by decide))) n⟩
  have hf : PolarityTwoKTwoCFiveFreeFeasible (n, []) := by
    refine ⟨∅, ⟨fun a => a.2.elim⟩, fun u v hne hr => ?_⟩
    obtain ⟨p⟩ := hr
    cases p with
    | nil => exact (hne rfl).elim
    | cons h _ => exact (graph_nil_adj n _ _ h).elim
  simp [polarityTwoKTwoCFiveFreeDec, bitDecode_bitEncode, hw, hf]

/-- A self-loop makes the instance malformed. -/
example : ¬ WellFormed ((1, [(0, 0)]) : PolarityTwoKTwoCFiveFreeInstance) :=
  fun h => (h.1.2 (0, 0) (by simp)).2.2.1 rfl

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : polarityTwoKTwoCFiveFreeDec [true] = false := by
  have h : bitDecode (α := PolarityTwoKTwoCFiveFreeInstance) [true] = none := rfl
  simp [polarityTwoKTwoCFiveFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree
