/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import CSLibExt.Complexity.NPComplete.MaxKCutDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SAT reduces to MAXIMUM k-CUT

Use the graph produced by the SAT to GRAPH COLORING reduction, including its edge gadgets
that remove repeated edges. Keep the number of colors as the number of parts and set the
threshold to the number of edges. A cut meeting this threshold must cross every edge.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxKCut

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan
open GraphColoring (GraphColoringInstance graphColoringDec)

/-- **Coloring as a cut crossing every edge.** On the canonical encoding of a graph with `n`
vertices, edge list `es` and color bound `k`, GRAPH COLORING gives the same answer as MAXIMUM
k-CUT with `k` parts and threshold `es.length`. Both reject malformed edge lists. -/
public theorem graphColoringDec_eq_maxKCutDec (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) :
    graphColoringDec (bitEncode ((n, es, k) : GraphColoringInstance)) =
      maxKCutDec (bitEncode ((n, es, k, es.length) : MaxKCutInstance)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [graphColoringDec, maxKCutDec, bitDecode_bitEncode, decide_eq_true_eq]
  change GraphColoring.WellFormed (n, es, k) ∧ (edgeGraph n es).Colorable k ↔
    GraphColoring.WellFormed (n, es, k) ∧ MaxKCutFeasible (n, es, k, es.length)
  apply and_congr_right
  intro hw
  constructor
  · rintro ⟨c⟩
    let a := List.ofFn fun i : Fin n => (c i).val
    have ha (v : ℕ) (hv : v < n) : a.getD v 0 = (c ⟨v, hv⟩).val := by
      simp [a, List.getD_eq_getElem?_getD, hv]
    refine ⟨a, List.length_ofFn, fun v hv => ?_, es, .refl _, le_rfl, fun e he => ?_⟩
    · rw [ha v hv]
      exact (c _).isLt
    · obtain ⟨hu, hv, hne, -⟩ := hw.2 e he
      rw [ha _ hu, ha _ hv]
      apply Fin.val_ne_of_ne
      exact c.valid ((SimpleGraph.fromRel_adj _ _ _).2
        ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩)
  · rintro ⟨a, -, ha, cut, hsub, hlen, hcross⟩
    have hcut : cut = es := hsub.eq_of_length_le hlen
    subst cut
    let c : Fin n → Fin k := fun i => ⟨a.getD i.val 0, ha i.val i.isLt⟩
    refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv => Fin.ne_of_val_ne ?_⟩
    obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 huv
    · exact hcross _ h
    · exact (hcross _ h).symm

-- Emit one bit per edge frame, then write the length of this string in binary.
private def addThreshold (x : List Bool) : List Bool :=
  let rest := field false true x
  let edges := field true false rest
  delimit (field true false x) ++ (delimit edges ++
    (delimit (field false true rest) ++ encodeNat (marks [true] edges).length))

private theorem polyAddThreshold : IsPolyTime addThreshold := by
  have hlen : IsPolyTime (fun x : List Bool => encodeNat x.length) := by
    have h := CardinalitySubsetSum.polyFramedLength.comp (polyField true false)
    have he (p : List Bool) : field true false (delimit p) = p := by
      simpa using field_delimit true false p []
    simpa only [Function.comp_def, he] using h
  have hm : IsPolyTime (marks [true]) := polyBlocks _ _ _
  have hr := polyField false true
  have he := hr.comp (polyField true false)
  exact polyAppend ((polyField true false).comp polyDelimit) (polyAppend (he.comp polyDelimit)
    (polyAppend ((hr.comp hr).comp polyDelimit) ((he.comp hm).comp hlen)))

private theorem addThreshold_encode (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) :
    addThreshold (bitEncode ((n, es, k) : GraphColoringInstance)) =
      bitEncode ((n, es, k, es.length) : MaxKCutInstance) := by
  have hm : (marks [true] (bitEncode es)).length = es.length := by
    change (marks [true] ((es.map bitEncode).map delimit).flatten).length = _
    rw [marks_frames, List.flatten_replicate_singleton, List.length_replicate, List.length_map]
  change addThreshold (delimit (bitEncode n) ++ (delimit (bitEncode es) ++ bitEncode k)) =
    delimit (bitEncode n) ++ (delimit (bitEncode es) ++
      (delimit (bitEncode k) ++ encodeNat es.length))
  simp [addThreshold, field_delimit, hm]

open GraphColoring.Hardness GraphColoring.Transducer

/-- **SAT reduces to MAXIMUM k-CUT.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MAXIMUM k-CUT (the `k = 2` slice is MAX CUT). -/
public theorem satDec_polyManyOneRed_maxKCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maxKCutDec := by
  refine ⟨addThreshold ∘ convF ∘ reduceCol,
    (isPolyTime_reduceCol.comp isPolyTime_convF).comp polyAddThreshold, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx,
    convF_encodeE, ← graphColoringDec_target hb, target, addThreshold_encode,
    graphColoringDec_eq_maxKCutDec]

end MetaMathlibExt.Complexity.NPComplete.MaxKCut
