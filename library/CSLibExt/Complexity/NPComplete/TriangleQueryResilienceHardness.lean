/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TriangleQueryResilienceCover
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Correct
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# From 3SAT via VERTEX COVER to resilience of the triangle query

The pair-bit graph parser for CLIQUE already writes the edge list in the required format.
We keep that list in `R`, adding one diagonal for every input bit: there are enough even
for isolated vertices since the vertex count is unary. Extra diagonals do not participate
in triangles. Two passes over the edge indices write `S`, and two more write `T`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TriangleQueryResilience

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames marksStep)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-- Convert a Karp VERTEX COVER input to a triangle instance. Return the empty string on
malformed input or when `k > n`. Otherwise encode `coverInstance` with vertex bound the input
length, using a fixed one-edge yes-instance instead when the graph has no edges. -/
@[expose] public def vertexCoverToTriangle (x : List Bool) : List Bool :=
  match decodeKG x with
  | none => []
  | some (k, n, bits) =>
    if bits.length = (pairs n).length ∧ k ≤ n then
      let es := edgesOfBits n bits
      if es.isEmpty then bitEncode (coverInstance 2 1 [(0, 1)])
      else bitEncode (coverInstance x.length k es)
    else []

/-! ### Correctness on all inputs -/

private theorem vertexCover_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n))) ↔
      ∃ s : Finset ℕ, s.card ≤ k ∧ ∀ e ∈ edgesOfBits n bits, e.1 ∈ s ∨ e.2 ∈ s := by
  constructor
  · rintro ⟨s, hs, hc⟩
    refine ⟨s.image Fin.val, Finset.card_image_le.trans hs.le, ?_⟩
    rintro ⟨u, v⟩ h
    obtain ⟨huv, hv⟩ : u < v ∧ v < n := edge_increasing h
    let a : Fin n := ⟨u, huv.trans hv⟩
    let b : Fin n := ⟨v, hv⟩
    have hadj : (toGraph n bits).Adj a b :=
      ⟨fun he => huv.ne (congrArg Fin.val he), (mem_edges hb huv hv).mp h⟩
    exact (hc hadj).imp (fun ha => Finset.mem_image_of_mem Fin.val (show a ∈ s from ha))
      (fun hb' => Finset.mem_image_of_mem Fin.val (show b ∈ s from hb'))
  · rintro ⟨s, hs, hc⟩
    let t := Finset.univ.filter fun v : Fin n => v.val ∈ s
    have small : t.card ≤ k := (Finset.card_le_card_of_injOn Fin.val
      (fun _ h => (Finset.mem_filter.mp h).2) Fin.val_injective.injOn).trans hs
    obtain ⟨c, ht, -, hsize⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ t) small
      (by simpa using hk)
    have take (v : Fin n) (h : v.val ∈ s) : v ∈ c := ht (Finset.mem_filter.mpr ⟨by simp, h⟩)
    have hit (a b : Fin n) (h : (toGraph n bits).Adj a b) (hl : a.val < b.val) :
        a ∈ c ∨ b ∈ c :=
      (hc (a.val, b.val) ((mem_edges hb hl b.isLt).mpr h.2)).imp (take a) (take b)
    refine ⟨c, hsize, ?_⟩
    intro a b hab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab.ne) with h | h
    · exact hit a b hab h
    · exact (hit b a hab.symm h).symm

/-- On every bit string the triangle instance has the same decision as exact-size VERTEX
COVER, including when the input is malformed. -/
public theorem vertexCoverToTriangle_correct (x : List Bool) :
    vertexCoverDec x = triangleQueryResilienceDec (vertexCoverToTriangle x) := by
  have reject : triangleQueryResilienceDec [] = false := rfl
  rw [vertexCoverToTriangle]
  cases hx : decodeKG x with
  | none => exact kgDec_of_decodeKG_eq_none hx
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    obtain rfl := decodeKG_eq_some_iff.mp hx
    apply Bool.eq_iff_iff.mpr
    rw [vertexCoverDec, kgDec_encodeKG_eq_true]
    dsimp only
    by_cases h : bits.length = (pairs n).length ∧ k ≤ n
    · rw [ite_eq_left h, and_iff_right h.1, vertexCover_iff h.1 h.2]
      by_cases he : edgesOfBits n bits = []
      · simp only [he, List.isEmpty_nil, ↓reduceIte, triangleQueryResilienceDec,
          bitDecode_bitEncode, decide_eq_true_eq]
        rw [coverInstance_iff (by decide) (by decide) (by simp)]
        exact iff_of_true ⟨∅, by simp⟩ ⟨{0}, by simp⟩
      · have hN : n ≤ (encodeKG k n bits).length := by simp [encodeKG]; omega
        have hne : ¬ (edgesOfBits n bits).isEmpty := by simpa using he
        simp only [ite_eq_right hne, triangleQueryResilienceDec, bitDecode_bitEncode,
          decide_eq_true_eq]
        refine (coverInstance_iff he ((pairs_nodup n).sublist (edges_sublist n bits)) ?_).symm
        intro e hm
        exact ⟨(edge_increasing hm).1, (edge_increasing hm).2.trans_le hN⟩
    · rw [ite_eq_right h, reject]
      refine iff_of_false ?_ Bool.false_ne_true
      rintro ⟨hb, s, hs, -⟩
      exact h ⟨hb, by simpa [hs] using Finset.card_le_univ s⟩

/-! ### Emitting the relations on the canonical bit strings -/

private abbrev Bits := List Bool

-- A row writer takes the binary index and the corresponding edge frame. The diagonal
-- writer ignores the frame, so it also works at indices beyond the end of the edge list.
private def writeRows (n : ℕ) (es : Bits) (f : Bits → Bits → Bits) : Bits :=
  (List.range n).flatMap fun i => delimit (f (encodeNat i) (frameAt (encodeNat i) es))

private def writeInstance (N : ℕ) (ks es : Bits) : Bits :=
  let m := (frameMarks es).length
  let r := writeRows N es (fun i _ => delimit i ++ i) ++ es
  let s := writeRows m es (fun i e => delimit (firstFrame e) ++ i) ++
    writeRows m es (fun i e => delimit (afterFrame e) ++ i)
  let t := writeRows m es (fun i e => delimit i ++ firstFrame e) ++
    writeRows m es (fun i e => delimit i ++ afterFrame e)
  delimit r ++ (delimit s ++ (delimit t ++ encodeNat (decodeNat ks + m)))

private theorem incidence_rows (es : List (ℕ × ℕ)) (f : Bits → Bits → Bits)
    (g : ℕ → ℕ × ℕ → ℕ × ℕ)
    (h : ∀ i e, f (encodeNat i) (bitEncode e) = bitEncode (g i e)) :
    writeRows es.length (bitEncode es) f =
      bitEncode ((List.range es.length).map fun i => g i (es.getD i (0, 0))) := by
  rw [writeRows, bitEncode_eq_flatMap (List.map _ _), List.flatMap_map]
  apply List.flatMap_congr
  intro i hi
  have hi' := List.mem_range.mp hi
  have ha : frameAt (encodeNat i) (bitEncode es) = bitEncode es[i] := by
    change frameAt _ ((es.map bitEncode).map delimit).flatten = _
    simp only [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
    rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map]
  rw [ha, h, List.getD_eq_getElem _ _ hi']

private theorem writeInstance_eq (N k : ℕ) (es : List (ℕ × ℕ)) :
    writeInstance N (encodeNat k) (bitEncode es) = bitEncode (coverInstance N k es) := by
  have hm : (frameMarks (bitEncode es)).length = es.length := by
    change (frameMarks ((es.map bitEncode).map delimit).flatten).length = _
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  have h₁ (e : ℕ × ℕ) : firstFrame (bitEncode e) = encodeNat e.1 := firstFrame_delimit _ _
  have h₂ (e : ℕ × ℕ) : afterFrame (bitEncode e) = encodeNat e.2 := afterFrame_delimit _ _
  have happ (a b : List (ℕ × ℕ)) : bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
    simp only [bitEncode_eq_flatMap, List.flatMap_append]
  have hd : writeRows N (bitEncode es) (fun i _ => delimit i ++ i) =
      bitEncode ((List.range N).map fun u => (u, u)) := by
    rw [writeRows, bitEncode_eq_flatMap (List.map _ _), List.flatMap_map]
    rfl
  simp only [writeInstance, hm, decode_encodeNat, hd]
  rw [incidence_rows es _ (fun i e => (e.1, i)) (by intro i e; rw [h₁]; rfl),
    incidence_rows es _ (fun i e => (e.2, i)) (by intro i e; rw [h₂]; rfl),
    incidence_rows es _ (fun i e => (i, e.1)) (by intro i e; rw [h₁]; rfl),
    incidence_rows es _ (fun i e => (i, e.2)) (by intro i e; rw [h₂]; rfl),
    ← happ, ← happ, ← happ]
  unfold coverInstance
  simp only [List.map_append, List.map_map]
  rfl

private theorem polyWriteInstance {ks es : Bits → Bits} (hk : IsPolyTime ks) (he : IsPolyTime es) :
    IsPolyTime fun x => writeInstance x.length (ks x) (es x) := by
  have count : IsPolyTime (fun x : Bits => encodeNat x.length) := by
    convert CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame using 2 with x
    simpa only [Function.comp_apply, List.append_nil] using (firstFrame_delimit (encodeNat x.length)
      []).symm
  have hm : IsPolyTime fun x => frameMarks (es x) := he.comp (polyScan marksStep _ false)
  have rows {b : Bits → Bits} (hb : IsPolyTime b) {f : Bits → Bits → Bits}
      (hf : IsPolyTime fun x => f (encodeNat (firstFrame x).length)
        (frameAt (encodeNat (firstFrame x).length) (afterFrame x))) :
      IsPolyTime fun x => writeRows (b x).length (es x) f := by
    simpa only [writeRows, List.length_replicate] using polyTabulate hb he
      (f := fun i e => delimit (f (encodeNat i.length) (frameAt (encodeNat i.length) e)))
      (hf.comp polyDelimit)
  have hi := polyFirstFrame.comp count
  have ha := polyFrameAt hi polyAfterFrame
  have hu := ha.comp polyFirstFrame
  have hv := ha.comp polyAfterFrame
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  have hk' := polyEncodeAdd hk (hm.comp count)
  simp only [Function.comp_def, decode_encodeNat] at hk'
  exact polyPack (polyAppend (rows hid (polyPack hi hi)) he)
    (polyPack (polyAppend (rows hm (polyPack hu hi)) (rows hm (polyPack hv hi)))
      (polyPack (polyAppend (rows hm (polyPack hi hu)) (rows hm (polyPack hi hv))) hk'))

private def convertGraph (x : Bits) : Bits :=
  let y := cliqueToDensest x
  let es := firstFrame (afterFrame y)
  let ks := firstFrame (afterFrame (afterFrame y))
  if y.isEmpty then [] else if decide (decodeNat (firstFrame y) < decodeNat ks) then []
  else if es.isEmpty then bitEncode (coverInstance 2 1 [(0, 1)])
  else writeInstance x.length ks es

private theorem convertGraph_eq (x : Bits) : convertGraph x = vertexCoverToTriangle x := by
  unfold convertGraph vertexCoverToTriangle cliqueToDensest
  cases decodeKG x with
  | none => rfl
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    by_cases hb : bits.length = (pairs n).length
    · have fields : bitEncode (n, edgesOfBits n bits, k, k.choose 2) =
          delimit (encodeNat n) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
            (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := rfl
      have nonempty (u v : Bits) : (delimit u ++ v).isEmpty = false := by cases u <;> rfl
      have empty (es : List (ℕ × ℕ)) : (bitEncode es).isEmpty = es.isEmpty := by
        cases es with
        | nil => rfl
        | cons e es => exact nonempty (bitEncode e) (bitEncode es)
      simp only [hb, ↓reduceIte, fields, nonempty, Bool.false_eq_true, firstFrame_delimit,
        afterFrame_delimit, decode_encodeNat, decide_eq_true_eq, empty, writeInstance_eq, true_and]
      by_cases hk : k ≤ n
      · simp [hk, Nat.not_lt.mpr hk]
      · simp [hk, Nat.lt_of_not_ge hk]
    · simp [hb]

/-- The map from Karp VERTEX COVER bit strings to triangle resilience bit strings runs in
polynomial time. -/
public theorem isPolyTime_vertexCoverToTriangle : IsPolyTime vertexCoverToTriangle := by
  rw [← funext convertGraph_eq]
  have hy := isPolyTime_cliqueToDensest
  have hrest := hy.comp polyAfterFrame
  have he := hrest.comp polyFirstFrame
  have hk := (hrest.comp polyAfterFrame).comp polyFirstFrame
  exact polyIte (hy.comp polyIsEmpty) (polyConst [])
    (polyIte (polyNatLt (hy.comp polyFirstFrame) hk) (polyConst [])
      (polyIte (he.comp polyIsEmpty) (polyConst _) (polyWriteInstance hk he)))

/-- **3SAT reduces to RESILIENCE OF THE TRIANGLE QUERY.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Freire, Gatterbauer, Immerman and Meliou (2015),
Proposition 10 (not read; unverified). -/
public theorem sat3Dec_polyManyOneRed_triangleQueryResilience :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec triangleQueryResilienceDec :=
  (vertexCoverDec_npHard sat3Dec Cslib.Complexity.SatVerifier.Machine.sat3Dec_mem_NP).trans
    ⟨vertexCoverToTriangle, isPolyTime_vertexCoverToTriangle, vertexCoverToTriangle_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TriangleQueryResilience
