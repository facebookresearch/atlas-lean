/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# GRAPH K-COLORABILITY on graphs with no triangle or induced five-leaf star

Use the certificate for unrestricted GRAPH COLORING. In addition to checking that certificate,
test positivity of the color bound and exclude the two fixed induced subgraphs. Neither pattern
has isolated vertices, so the induced-subgraph tests need only search among edge endpoints.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ColoringK15TriangleFree

@[expose] public section

/-- Well-formedness of an instance: a well-formed GRAPH K-COLORABILITY instance (a simple graph
given by an edge list), `K` is positive, the graph has no triangle, and `K_{1,5}` is not an
induced subgraph of it. -/
def WellFormed (i : GraphColoring.GraphColoringInstance) : Prop :=
  GraphColoring.WellFormed i ∧ 0 < i.2.2 ∧ (GraphColoring.Graph i).CliqueFree 3 ∧
    ¬ (completeBipartiteGraph (Fin 1) (Fin 5)).IsIndContained (GraphColoring.Graph i)

open Classical in
/-- GRAPH K-COLORABILITY on `(K_{1,5}, triangle)`-free graphs as a decision problem over
bitstrings. -/
noncomputable def coloringK15TriangleFreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GraphColoring.GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ GraphColoring.GraphColoringFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity (isPolyTime_fst)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyCombinePair)

private theorem restriction :
    ∃ t : List Bool → Bool, IsPolyTime t ∧ ∀ x, coloringK15TriangleFreeDec x = true ↔
      GraphColoring.graphColoringDec x = true ∧ t x = true := by
  classical
  obtain ⟨triangle, ht, htri⟩ := GraphColoring.exists_isPolyTime_isIndContained
    (⊤ : SimpleGraph (Fin 3)) (fun a => by simpa using exists_ne a |>.imp fun _ h => h.symm)
  obtain ⟨star, hs, hstar⟩ := GraphColoring.exists_isPolyTime_isIndContained
    (completeBipartiteGraph (Fin 1) (Fin 5)) (fun a => by
      cases a with
      | inl u => exact ⟨.inr 0, by simp [completeBipartiteGraph_adj]⟩
      | inr v => exact ⟨.inl 0, by simp [completeBipartiteGraph_adj]⟩)
  have hpos := polyNotB ((polyAfterFrame.comp polyAfterFrame).comp polyIsEmpty)
  refine ⟨_, IsPolyTime.combine Bool.and hpos (IsPolyTime.combine Bool.and (polyNotB ht)
    (polyNotB hs)), ?_⟩
  intro x
  delta coloringK15TriangleFreeDec GraphColoring.graphColoringDec
  cases hd : bitDecode (α := GraphColoring.GraphColoringInstance) x with
  | none => simp
  | some i =>
    by_cases hw : GraphColoring.WellFormed i
    · have hk : decodeNat (afterFrame (afterFrame x)) = i.2.2 :=
        Option.some.inj (decode_pair_fields (decode_pair_fields hd).2).2
      have hc : triangle x = true ↔ ¬ (GraphColoring.Graph i).CliqueFree 3 :=
        (htri x i hd hw).trans (SimpleGraph.top_isIndContained_iff_top_isContained.trans
          (SimpleGraph.not_cliqueFree_iff_top_isContained 3).symm)
      simp only [decide_eq_true_eq, WellFormed, hw, true_and, Bool.and_eq_true,
        Bool.not_eq_true', ← Bool.not_eq_true, hc, hstar x i hd hw, Function.comp_apply,
        List.isEmpty_iff, ← decodeNat_eq_zero_iff, hk, Nat.pos_iff_ne_zero, ne_eq, not_not]
      tauto
    · simp [WellFormed, hw]

/-- **GRAPH K-COLORABILITY on `(K_{1,5}, triangle)`-free graphs belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem coloringK15TriangleFree_mem_NP :
    coloringK15TriangleFreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨t, ht, h⟩ := restriction
  obtain ⟨p, R, hR, hiff⟩ := GraphColoring.Verification.graphColoringDec_mem_NP
  refine ⟨p, fun q => R q && t q.1, polyCombinePair hR (isPolyTime_fst.comp ht), fun x => ?_⟩
  rw [h x, hiff x]
  simp only [Bool.and_eq_true, ← and_assoc, exists_and_right]

end MetaMathlibExt.Complexity.NPComplete.ColoringK15TriangleFree
