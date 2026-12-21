/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetPerfectDefs
import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphs
import MathlibExt.Combinatorics.SimpleGraph.Splittance

/-!
# SAT reduces to DOMINATING SET on perfect graphs

The reduction to DOMINATING SET on split graphs in
`CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphs` is also a reduction to DOMINATING SET on
perfect graphs. Its converter outputs the empty string, a one-vertex graph, or the graph it
builds from a vertex cover instance, in which the original vertices form a clique and the added
vertices an independent set. A split graph is perfect
(`SimpleGraph.isPerfect_of_splittance_eq_zero`), so the two restrictions of DOMINATING SET agree
on every output.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPerfect

open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal
open MetaMathlibExt.BitstringEncoding
open DominatingSet (DominatingSetInstance Graph)
open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted (IsPerfect)
open DominatingSetSplitGraphs (IsSplitGraph dominatingSetSplitGraphsDec)
open DominatingSetSplitGraphs.Reduction (build convert)

/-- A split graph is perfect. -/
private theorem isPerfect_of_isSplitGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsSplitGraph G) : IsPerfect G := by
  obtain ⟨C, hc, hi⟩ := h
  exact G.isPerfect_of_splittance_eq_zero
    (G.splittance_eq_zero_iff.mpr ⟨C, hc, by rwa [Finset.coe_compl] at hi⟩)

/-- On an instance with a split graph, the restrictions to split graphs and to perfect graphs
decide alike. -/
private theorem dec_eq {i : DominatingSetInstance} (h : IsSplitGraph (Graph i)) :
    dominatingSetSplitGraphsDec (bitEncode i) = dominatingSetPerfectDec (bitEncode i) := by
  simp only [dominatingSetSplitGraphsDec, dominatingSetPerfectDec, bitDecode_bitEncode]
  rw [decide_eq_decide]
  exact and_congr_left fun _ => ⟨fun ⟨w, _, b⟩ => ⟨w, isPerfect_of_isSplitGraph h, b⟩,
    fun ⟨w, _, b⟩ => ⟨w, h, b⟩⟩

/-- The graph that the converter builds from a complete adjacency matrix is a split graph: the
original vertices `0, …, n - 1` form a clique and the added vertices an independent set. -/
private theorem isSplitGraph_build {n : ℕ} {bs : List Bool} (h : bs.length = (pairs n).length)
    (k : ℕ) : IsSplitGraph (Graph ((build n bs).1, (build n bs).2, k)) := by
  have g := DominatingSetSplitGraphs.Reduction.good_build h
  have adj (x y : Fin (build n bs).1) : (Graph ((build n bs).1, (build n bs).2, k)).Adj x y ↔
      x ≠ y ∧ ((x.val, y.val) ∈ (build n bs).2 ∨ (y.val, x.val) ∈ (build n bs).2) :=
    SimpleGraph.fromRel_adj _ _ _
  refine ⟨Finset.univ.filter fun v => v.val < n, fun x hx y hy hne => ?_,
    fun x hx y hy _ ha => ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rw [adj, g.low _ _ hy, g.low _ _ hx, List.map_fst_zip h.ge, mem_pairs, mem_pairs]
    exact ⟨hne, (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).imp (And.intro · hy) (And.intro · hx)⟩
  · simp only [Finset.mem_coe, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx hy
    exact ((adj x y).mp ha).2.elim (fun hm => hx (g.ends _ hm).1) (fun hm => hy (g.ends _ hm).1)

/-- Every output of the split graph converter is decided alike by the two restrictions. -/
private theorem dec_convert (y : List Bool) :
    dominatingSetSplitGraphsDec (convert y) = dominatingSetPerfectDec (convert y) := by
  unfold convert
  split
  · rename_i k n bs hp
    unfold DominatingSetSplitGraphs.Reduction.output DominatingSetSplitGraphs.Reduction.yes
    split_ifs
    · rfl
    · exact dec_eq ⟨Finset.univ, fun x _ y _ hne => (hne (Subsingleton.elim x y)).elim,
        fun x hx => (Finset.mem_compl.mp hx (Finset.mem_univ x)).elim⟩
    · exact dec_eq (isSplitGraph_build (CliqueReduction.mem_parse hp).2 k)
  · rfl

/-- **SAT reduces to DOMINATING SET for perfect graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT2]; Bertossi (1984); de
Figueiredo, de Melo, Sasaki and Silva (2022), Table 1. -/
public theorem satDec_polyManyOneRed_dominatingSetPerfect :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetPerfectDec :=
  (satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    ⟨convert ∘ isToVc, isPolyTime_isToVc.comp DominatingSetSplitGraphs.Reduction.poly_convert,
      fun x => (DominatingSetSplitGraphs.Reduction.correct x).trans (dec_convert (isToVc x))⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPerfect
