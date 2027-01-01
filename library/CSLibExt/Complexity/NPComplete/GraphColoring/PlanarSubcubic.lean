/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFourMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.EdgeListCheck
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegreeMemNP
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.Preimage

/-!
# Recognizing planar subcubic graphs

With one color and one clique per vertex, the only restrictions left in the two decision
problems are well-formedness, planarity and the degree bounds. Neither problem permits a
zero bound, so the test replaces the empty graph by an isolated vertex.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoring

open BitstringEncoding Computability ComplexityTheory EdgeListCheck
open ChromaticNumberPlanarMaxDegreeFour PartitionIntoCliquesMaxDegree
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

open Classical in
private theorem checks_iff {x : List Bool} {n : ℕ} {E : List (ℕ × ℕ)} (hn : 0 < n)
    (hx : bitDecode x = some (n, E, n)) (hw : WellFormed (n, E, n)) :
    (chromaticNumberPlanarMaxDegreeFourDec x && partitionIntoCliquesMaxDegreeDec 3 x) = true ↔
      (Graph (n, E, n)).IsPlanar ∧ ∀ v, (Graph (n, E, n)).degree v ≤ 3 := by
  simp only [chromaticNumberPlanarMaxDegreeFourDec, partitionIntoCliquesMaxDegreeDec, hx,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp, -⟩, h, -⟩
    exact ⟨hp.2.2.2.1, h.2⟩
  rintro ⟨hp, hd⟩
  refine ⟨⟨⟨hw, hn, le_rfl, hp, fun v => (hd v).trans (by decide)⟩, ?_⟩,
    ⟨⟨hw, hn, le_rfl⟩, hd⟩, n, le_rfl, id, ?_⟩
  · simpa only [GraphColoringFeasible, Fintype.card_fin] using
      (Graph (n, E, n)).colorable_of_fintype
  · exact fun j _ ha _ hb hne => (hne (ha.trans hb.symm)).elim

open Classical in
/-- There is a language in NP which, on every bitstring decoding to a well-formed GRAPH
COLORING instance, accepts exactly when the graph is planar and all degrees are at most three.
The number of colors is irrelevant. -/
public theorem exists_mem_NP_planar_subcubic :
    ∃ L : DecisionProblem, L ∈ Cslib.Complexity.NP ∧ ∀ x (i : GraphColoringInstance),
      bitDecode x = some i → WellFormed i →
        (L x = true ↔ (Graph i).IsPlanar ∧ ∀ v, (Graph i).degree v ≤ 3) := by
  let one : GraphColoringInstance := (1, [], 1)
  have hn := polyNatEq polyFirstFrame (polyConst [])
  have hmap := polyIte hn (polyConst (bitEncode one)) isPolyTime_oneColorPerVertex
  have h := Cslib.Complexity.and_mem_NP chromaticNumberPlanarMaxDegreeFour_mem_NP
    (partitionIntoCliquesMaxDegree_mem_NP 3)
  refine ⟨_, comp_mem_NP h hmap, ?_⟩
  rintro x ⟨n, E, k⟩ hx hw
  have he : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
  simp only [Function.comp_apply, he, show decodeNat [] = 0 from rfl, decide_eq_true_eq]
  by_cases hz : n = 0
  · subst hz
    rw [ite_eq_left rfl, checks_iff (n := 1) (E := []) (by decide) (bitDecode_bitEncode one)
      (by simp [WellFormed])]
    refine iff_of_true ⟨?_, ?_⟩ ⟨.inl (by simp), fun v => Fin.elim0 v⟩
    · exact .inr ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _,
        fun _ _ e => (e.ne (Subsingleton.elim _ _)).elim,
        fun _ _ _ _ e => (e.ne (Subsingleton.elim _ _)).elim⟩
    · intro v
      have hv := (Graph one).degree_lt_card_verts v
      rw [Fintype.card_fin] at hv
      exact hv.le.trans (by decide)
  rw [ite_eq_right hz]
  exact checks_iff (Nat.pos_of_ne_zero hz) (bitDecode_oneColorPerVertex hx) hw

end MetaMathlibExt.Complexity.NPComplete.GraphColoring
