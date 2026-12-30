/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeColorabilityLinearDominoMaxDegreeFourDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ChromaticNumberLineGraphsHardness
import CSLibExt.Complexity.NPComplete.ColoringK4ClawDiamondFreeHardness
import MathlibExt.Combinatorics.SimpleGraph.ClawFreeDomination
import MathlibExt.Computability.TuringMachine.Composition

/-!
# 3-COLORABILITY OF LINEAR DOMINO GRAPHS OF MAXIMUM DEGREE 4 is NP-hard

SAT has a polynomial-time many-one reduction to 3-colorability of graphs with no induced claw, no
induced diamond and no vertex with more than 4 neighbors. It preserves the answer on every bit
string, including those that encode no formula.

For the underlying hardness result: Yu. Metelsky and R. Tyshkevich, *Line graphs of Helly
hypergraphs*, SIAM Journal on Discrete Mathematics 16 (2003), 438-448,
doi:10.1137/S089548019936521X; D. Král', J. Kratochvíl, Zs. Tuza and G. J. Woeginger, *Complexity
of coloring graphs without forbidden induced subgraphs*, WG 2001, Lecture Notes in Computer
Science 2204 (2001), 254-262, doi:10.1007/3-540-45477-2_23. The problem without restrictions on
the graph is [GT4] in M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979). This formalisation makes no claim of
independence or priority.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLinearDominoMaxDegreeFour

open Cslib.Complexity.PolynomialEncoding (PolyRaw)
open ChromaticNumberLineGraphs (linePairs linePairs_wellFormed exists_linePairs_iso
  linePairs_feasible_iff polyRaw_linePairs)
open GraphColoring (GraphColoringInstance)

-- An edge of a cubic graph meets at most two other edges at each end.
private theorem ncard_neighborSet_lineGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : ∀ v, (G.incidenceSet v).ncard = 3) (e : G.edgeSet) :
    (G.lineGraph.neighborSet e).ncard ≤ 4 := by
  obtain ⟨⟨a, b⟩, he⟩ := e
  have hN (v : V) (hv : v ∈ s(a, b)) : (G.incidenceSet v \ {s(a, b)}).ncard = 2 := by
    rw [Set.ncard_sdiff_singleton_of_mem (show s(a, b) ∈ G.incidenceSet v from ⟨he, hv⟩), hG]
  have hsub : Subtype.val '' G.lineGraph.neighborSet ⟨s(a, b), he⟩ ⊆
      (G.incidenceSet a \ {s(a, b)}) ∪ (G.incidenceSet b \ {s(a, b)}) := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨hne, v, hv, hvf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hf
    have hne' : f.val ≠ s(a, b) := fun h => hne (Subtype.ext h.symm)
    obtain rfl | rfl := Sym2.mem_iff.mp hv
    · exact .inl ⟨⟨f.property, hvf⟩, hne'⟩
    · exact .inr ⟨⟨f.property, hvf⟩, hne'⟩
  have h := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
  rwa [Set.ncard_image_of_injective _ Subtype.val_injective, hN a (Sym2.mem_mk_left a b),
    hN b (Sym2.mem_mk_right a b)] at h

private theorem wellFormed_linePairs {i : CubicChromaticIndex.CubicChromaticIndexInstance}
    (hi : CubicChromaticIndex.WellFormed i) (hG : (CubicChromaticIndex.Graph i).CliqueFree 3) :
    WellFormed (i.2.length, linePairs i.2, 3) := by
  classical
  obtain ⟨φ, -⟩ := exists_linePairs_iso (K := 3) hi.1
  refine ⟨linePairs_wellFormed _ _, rfl, fun h => ?_, fun h => ?_, fun v => ?_⟩
  · exact (SimpleGraph.isClawFree_iff_not_isIndContained _).mp
      (SimpleGraph.isClawFree_lineGraph _) (h.trans φ.isIndContained)
  · exact ColoringK4ClawDiamondFree.lineGraph_diamondFree hG (h.trans φ.isIndContained)
  · refine (Set.ncard_congr' (φ.mapNeighborSet v)).trans_le (ncard_neighborSet_lineGraph ?_ _)
    exact fun w => (SimpleGraph.ncard_incidenceSet _ w).trans (hi.2 w)

/-- **SAT reduces to 3-COLORABILITY OF LINEAR DOMINO GRAPHS OF MAXIMUM DEGREE 4.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Metelsky and Tyshkevich
(2003); Král', Kratochvíl, Tuza and Woeginger (2001). -/
public theorem satDec_polyManyOneRed_threeColorabilityLinearDominoMaxDegreeFour :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeColorabilityLinearDominoMaxDegreeFourDec := by
  obtain ⟨F, hF, h⟩ := ColoringK4ClawDiamondFree.exists_triangleFree_cubic
  have hE : PolyRaw fun x => (F x).2 := hF.comp .snd
  have hL : PolyRaw fun x => (((F x).2.length, linePairs (F x).2, 3) : GraphColoringInstance) :=
    (hE.comp .length).pair ((hE.comp polyRaw_linePairs).pair (.const 3))
  refine ⟨_, hL.isPolyTime.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
    fun x => ?_⟩
  obtain ⟨hw, hG, hs⟩ := h x
  rw [Bool.eq_iff_iff, hs, Function.comp_apply]
  simp only [threeColorabilityLinearDominoMaxDegreeFourDec, BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq, and_iff_right (wellFormed_linePairs hw hG)]
  exact (linePairs_feasible_iff (K := 3) hw.1 3).symm

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLinearDominoMaxDegreeFour
