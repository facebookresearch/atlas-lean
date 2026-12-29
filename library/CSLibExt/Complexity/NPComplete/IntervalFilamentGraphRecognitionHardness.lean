/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.IntervalFilamentGraphRecognitionDefs
import CSLibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition.Coding
import CSLibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition.Drawing
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Hardness of interval filament graph recognition

We give a polynomial-time many-one reduction from SAT. For every input bit string,
the SAT-to-coloring transducer produces an instance with color bound three. Its edge
list gives a well-formed graph instance that admits an interval filament representation
exactly when the input belongs to SAT.

The original problem statement credits Pergel (2007) (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition

open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open GraphColoring.Hardness GraphColoring.Transducer

private def convert (g : GraphColoring.GraphColoringInstance) := encodeGraph g.2.1

private noncomputable def reduce (x : List Bool) :=
  bitEncode ((bitDecode (α := GraphColoring.GraphColoringInstance)
    (convF (reduceCol x))).elim (0, []) convert)

private theorem poly_reduce : IsPolyTime reduce := by
  have h : PolyRaw convert := (PolyRaw.snd.comp PolyRaw.fst).comp raw_encodeGraph
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat
  have hdec := PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list hc) polyCanonical_nat))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_list hd) FrameLoop.polyDecodable_nat)) h (0, [])
  exact ((isPolyTime_reduceCol.comp isPolyTime_convF).comp hdec).comp polyEncode

private theorem convert_iff (g : GraphColoring.GraphColoringInstance)
    (hw : GraphColoring.WellFormed g) (hk : g.2.2 = 3) :
    GraphColoring.GraphColoringFeasible g ↔
      IntervalFilamentGraphRecognitionFeasible (convert g) := by
  have hb : ∀ e ∈ g.2.1, e.1 < g.1 ∧ e.2 < g.1 ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  unfold GraphColoring.GraphColoringFeasible GraphColoring.Graph convert
  rw [hk, colorable_iff_exists_colProper hb, ← split_clauses_iff, (encodeGraph_spec _).2]
  exact ⟨net_of_split, fun ⟨_, _, _, h⟩ => split_of_net (arc_irrefl _) h⟩

/-- **SAT reduces to RECOGNITION OF INTERVAL FILAMENT GRAPHS.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Pergel (2007). -/
public theorem satDec_polyManyOneRed_intervalFilamentGraphRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec intervalFilamentGraphRecognitionDec := by
  refine ⟨reduce, poly_reduce, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  have hw := wellFormed_target (n := n) (es := es)
    (fun e h => ⟨(hb e h).1, (hb e h).2.1⟩)
  rw [satDec_eq_col3Dec_reduceCol, reduce, he, convF_encodeE, bitDecode_bitEncode,
    ← graphColoringDec_target hb]
  apply Bool.eq_iff_iff.mpr
  simp only [GraphColoring.graphColoringDec, intervalFilamentGraphRecognitionDec,
    Option.elim_some, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun h => ⟨(encodeGraph_spec _).1, (convert_iff _ hw rfl).mp h.2⟩,
    fun h => ⟨hw, (convert_iff _ hw rfl).mpr h.2⟩⟩

end MetaMathlibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition
