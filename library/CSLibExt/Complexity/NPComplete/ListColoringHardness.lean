/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ListColoringDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.GetD

/-!
# From 3-COLOR to LIST COLORING

The source accepts some encodings with loops or repeated edges, whereas the target forbids
both. We first reduce 3-COLOR to SAT using membership in NP. The SAT reduction `reduceCol`
then supplies a loop-free graph with endpoints in range, even on malformed SAT inputs.
The GRAPH COLORING edge gadgets remove repetitions and reversed pairs. We keep the two
framed graph fields and replace the color bound by one list `[0, 1, 2]` per vertex.
A scan of the unary graph emits these lists without expanding a binary vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ListColoring

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan
open GraphColoring.Hardness GraphColoring.Transducer

private def uniformLists (n : ℕ) (es : List (ℕ × ℕ)) : ListColoringInstance :=
  (n, es, List.replicate n (List.range 3))

private theorem uniformLists_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, es, 3)) :
    listColoringDec (bitEncode (uniformLists n es)) = true ↔ (edgeGraph n es).Colorable 3 := by
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  have wf : WellFormed (uniformLists n es) := ⟨hw.1, hw.2, List.length_replicate⟩
  simp only [listColoringDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right wf, colorable_iff_exists_colProper hb]
  simp only [ListColoringFeasible, uniformLists]
  constructor
  · rintro ⟨a, ha, hmem, hne⟩
    have bound (v : ℕ) : a.getD v 0 < 3 := by
      by_cases hv : v < n
      · simpa only [List.getD_replicate _ hv, List.mem_range] using hmem v hv
      · rw [List.getD_eq_default _ _ (by omega)]
        decide
    exact ⟨fun v => ⟨a.getD v 0, bound v⟩, fun e he h => hne e he (congrArg Fin.val h)⟩
  · rintro ⟨c, hc⟩
    let a := List.ofFn (fun i : Fin n => (c i).val)
    have get (v : ℕ) (hv : v < n) : a.getD v 0 = (c v).val := by
      rw [List.getD_eq_getElem _ _ (by simpa [a] using hv)]
      exact List.getElem_ofFn _
    refine ⟨a, List.length_ofFn, fun v hv => ?_, fun e he => ?_⟩
    · rw [get v hv, List.getD_replicate _ hv, List.mem_range]
      exact (c v).isLt
    · rw [get _ (hb e he).1, get _ (hb e he).2.1]
      exact fun h => hc e he (Fin.ext h)

-- `none` reads the vertex count. The two other states read the first and second endpoint.
-- Each original vertex needs one frame; each edge creates three more vertices.
private def paletteStep : Option Bool → Bool → Option Bool × List Bool
  | none, true => (none, delimit (bitEncode (List.range 3)))
  | none, false => (some false, [])
  | some b, true => (some b, [])
  | some false, false => (some true, [])
  | some true, false => (some false, bitEncode (List.replicate 3 (List.range 3)))

private def paletteScan := scan paletteStep (fun _ => [])

private theorem paletteScan_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    paletteScan none (encodeE n es) = bitEncode (List.replicate (n + 3 * es.length)
      (List.range 3)) := by
  have skip (b : Bool) (u : ℕ) (r : List Bool) :
      paletteScan (some b) (List.replicate u true ++ r) = paletteScan (some b) r := by
    induction u with
    | zero => rfl
    | succ u ih => simpa [List.replicate_succ, paletteScan, scan, paletteStep] using ih
  have edges : paletteScan (some false) (edgeBits es) =
      bitEncode (List.replicate (3 * es.length) (List.range 3)) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [show edgeBits (e :: es) = List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ false :: edgeBits es) by simp [edgeBits], skip]
      change paletteScan (some true) (List.replicate e.2 true ++ false :: edgeBits es) = _
      rw [skip]
      change bitEncode (List.replicate 3 (List.range 3)) ++
        paletteScan (some false) (edgeBits es) = _
      rw [ih, List.length_cons, Nat.mul_succ]
      rfl
  rw [encodeE_eq]
  induction n with
  | zero => rw [Nat.zero_add]; exact edges
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, Nat.succ_add, List.replicate_succ,
      Cslib.Complexity.DenseSAT.Converter.bitEncode_cons]
    exact congrArg (delimit (bitEncode (List.range 3)) ++ ·) ih

private def toLists (x : List Bool) : List Bool :=
  delimit (field true false (convF x)) ++
    (delimit (field true false (field false true (convF x))) ++ paletteScan none x)

private theorem polyToLists : IsPolyTime toLists := by
  have first := (polyField true false).comp polyDelimit
  exact polyAppend (isPolyTime_convF.comp first)
    (polyAppend ((isPolyTime_convF.comp (polyField false true)).comp first)
      (polyScan paletteStep (fun _ => []) none))

private theorem toLists_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    toLists (encodeE n es) = bitEncode (uniformLists (n + 3 * es.length) (gad n es)) := by
  rw [toLists, convF_encodeE, paletteScan_encodeE]
  rw [show bitEncode (target n es) = delimit (bitEncode (n + 3 * es.length)) ++
    (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)) from rfl]
  simp only [field_delimit, Bool.false_eq_true, ite_false, ite_true, List.append_nil,
    List.nil_append]
  rfl

private theorem sat_toLists (x : List Bool) :
    Cslib.CookLevin.satDec x = listColoringDec (toLists (reduceCol x)) := by
  rw [satDec_eq_col3Dec_reduceCol]
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [hx, toLists_encodeE, Bool.eq_iff_iff, col3Dec_encodeE_eq_true,
    uniformLists_iff (wellFormed_target hr), and_iff_right hr]
  exact (colorable_target_iff hb).symm

/-- **3-COLOR reduces to LIST COLORING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: J. Kratochvíl and Z. Tuza, "Algorithmic complexity of list
colorings", Discrete Applied Mathematics, 1994. -/
public theorem col3Dec_polyManyOneRed_listColoring :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.col3Dec listColoringDec := by
  apply Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.CookLevin.Hardness.satDec_npHard col3Dec col3Dec_mem_NP)
  exact ⟨toLists ∘ reduceCol, isPolyTime_reduceCol.comp polyToLists, sat_toLists⟩

end MetaMathlibExt.Complexity.NPComplete.ListColoring
