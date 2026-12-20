/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SymmetricLatinSquareCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Data.List.Perm.Subperm
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Symmetric Latin square completion belongs to NP

The certificate is just the completed grid. The verifier tabulates indices from the number
of row frames in the input, never from the value of the binary order field. At each pair
of indices it checks symmetry of both grids, agreement at clues and occurrence of the
corresponding symbol in the completed row. Symmetry transfers row permutations to columns;
agreement transfers the bounds and uniqueness of nonblank entries to the partial square.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SymmetricLatinSquareCompletion

open LatinSquareCompletion (LatinSquareCompletionInstance)
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumWeightConnectedSubgraph (frames_of_decode length_encode_list_le polyNatAdd)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Grid := List (List ℕ)
private abbrev Bits := List Bool

/-! ### A local criterion for a completion -/

private def Square (n : ℕ) (G : Grid) : Prop :=
  G.length = n ∧ ∀ row ∈ G, row.length = n

private theorem Square.row {n : ℕ} {G : Grid} (h : Square n G) {r : ℕ} (hr : r < n) :
    (G.getD r []).length = n := by
  rw [List.getD_eq_getElem _ _ (hr.trans_eq h.1.symm)]
  exact h.2 _ (List.getElem_mem _)

private def Fits (i : LatinSquareCompletionInstance) (C : Grid) : Prop :=
  0 < i.1 ∧ Square i.1 i.2 ∧ Square i.1 C ∧
    ∀ r < i.1, ∀ c < i.1, entry i.2 r c = entry i.2 c r ∧ entry C r c = entry C c r ∧
      (entry i.2 r c = 0 ∨ entry i.2 r c = entry C r c) ∧ c + 1 ∈ C.getD r []

private theorem Fits.perm {i : LatinSquareCompletionInstance} {C : Grid} (h : Fits i C)
    {r : ℕ} (hr : r < i.1) : (C.getD r []).Perm ((List.range i.1).map (· + 1)) := by
  apply List.Perm.symm
  apply List.Subperm.perm_of_length_le _ (by
    rw [List.length_map, List.length_range, h.2.2.1.row hr])
  apply (List.nodup_range.map Nat.succ_injective).subperm
  intro a ha
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
  exact (h.2.2.2 r hr c (List.mem_range.mp hc)).2.2.2

private theorem Fits.bound {i : LatinSquareCompletionInstance} {C : Grid} (h : Fits i C)
    {r a : ℕ} (hr : r < i.1) (ha : a ∈ C.getD r []) : a ≤ i.1 := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ((h.perm hr).mem_iff.mp ha)
  exact List.mem_range.mp hc

private theorem Fits.sound {i : LatinSquareCompletionInstance} {C : Grid} (h : Fits i C) :
    WellFormed i ∧ SymmetricLatinSquareCompletionFeasible i := by
  have ⟨hn, hg, hc, cells⟩ := h
  have symmC := fun r hr c hc' => (cells r hr c hc').2.1
  have agree := fun r hr c hc' => (cells r hr c hc').2.2.1
  refine ⟨⟨⟨hn, hg.1, hg.2, ?_⟩, fun r hr c hc' => (cells r hr c hc').1, ?_⟩,
    C, hc.1, hc.2, agree, fun _ hr => h.perm hr, ?_, symmC⟩
  · intro row hrow a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hrow
    obtain ⟨c, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    have hrn := hr.trans_eq hg.1
    have hjn := hj.trans_eq (hg.2 _ (List.getElem_mem hr))
    have e := agree r hrn c hjn
    unfold entry at e
    rw [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hj] at e
    rcases e with e | e
    · exact e.le.trans (Nat.zero_le _)
    · rw [e, List.getD_eq_getElem _ _ (hjn.trans_eq (hc.row hrn).symm)]
      exact h.bound hrn (List.getElem_mem _)
  · intro r hr c hj d hd hne hzero heq
    have eq := ((agree r hr c hj).resolve_left hzero).symm.trans
      (heq.trans ((agree r hr d hd).resolve_left (heq ▸ hzero)))
    have nd := (h.perm hr).nodup_iff.mpr (List.nodup_range.map Nat.succ_injective)
    unfold entry at eq
    rw [List.getD_eq_getElem _ _ (hj.trans_eq (hc.row hr).symm),
      List.getD_eq_getElem _ _ (hd.trans_eq (hc.row hr).symm)] at eq
    exact hne (nd.getElem_inj_iff.mp eq)
  · intro c hj
    have col : (List.range i.1).map (fun r => entry C r c) = C.getD c [] := by
      calc
        _ = (List.range i.1).map (fun r => entry C c r) :=
          List.map_congr_left fun r hr => symmC r (List.mem_range.mp hr) c hj
        _ = _ := by simpa only [hc.row hj, entry] using
          Cslib.Complexity.Karp.EmitClique.map_getD_range (C.getD c []) 0
    exact col.symm ▸ h.perm hj

private theorem complete {i : LatinSquareCompletionInstance} (hw : WellFormed i)
    (hf : SymmetricLatinSquareCompletionFeasible i) : ∃ C, Fits i C := by
  obtain ⟨C, hl, hr, agree, rows, -, symmC⟩ := hf
  refine ⟨C, hw.1.1, ⟨hw.1.2.1, hw.1.2.2.1⟩, ⟨hl, hr⟩, fun r h c hc =>
    ⟨hw.2.1 r h c hc, symmC r h c hc, agree r h c hc, (rows r h).mem_iff.mpr ?_⟩⟩
  exact List.mem_map_of_mem (List.mem_range.mpr hc)

/-! ### Reading the grid by its row frames -/

private def indices (G : Bits) : Bits :=
  (((List.range (FrameMap.frameMarks G).length).map encodeNat).map delimit).flatten

private theorem indices_spec {G : Bits} {M : Grid} (hg : bitDecode G = some M)
    (P : Bits → Bits → Bool) (u : Bits) :
    allF P u (indices G) = true ↔ ∀ j < M.length, P u (encodeNat j) = true := by
  obtain ⟨bs, rfl, hb⟩ := frames_of_decode hg
  have hm : (FrameMap.frameMarks (bs.map delimit).flatten).length = M.length := by
    simp [FrameMap.frameMarks_frames, hb.length_eq]
  rw [indices, hm, allF, undelimitBlocks_flatten_delimit]
  simp

private def shape (n G : Bits) : Bool := frameCountEq n G && allF frameCountEq n G

private theorem shape_spec {G : Bits} {M : Grid} (hg : bitDecode G = some M) (n : Bits) :
    shape n G = true ↔ Square (decodeNat n) M := by
  unfold shape
  rw [allF_decode (Q := fun row => decide (row.length = decodeNat n)) hg
    (fun _ _ h => frameCountEq_decode h n)]
  simp [Square, frameCountEq_decode hg]

private def value (G r c : Bits) : ℕ := decodeNat (frameAt c (frameAt r G))

private theorem row_decode {G : Bits} {M : Grid} {n r : ℕ} (hg : bitDecode G = some M)
    (hs : Square n M) (hr : r < n) :
    bitDecode (frameAt (encodeNat r) G) = some (M.getD r []) := by
  have h := frameAt_decode (j := encodeNat r) hg (by rw [decode_encodeNat, hs.1]; exact hr)
  simpa only [decode_encodeNat, List.getD_eq_getElem _ _ (hr.trans_eq hs.1.symm)] using h

private theorem value_spec {G : Bits} {M : Grid} {n r c : ℕ} (hg : bitDecode G = some M)
    (hs : Square n M) (hr : r < n) (hc : c < n) :
    value G (encodeNat r) (encodeNat c) = entry M r c := by
  have he := frameAt_decode (j := encodeNat c) (row_decode hg hs hr)
    (by rw [decode_encodeNat, hs.row hr]; exact hc)
  simp only [decode_encodeNat] at he
  rw [entry, List.getD_eq_getElem _ _ (hc.trans_eq (hs.row hr).symm)]
  exact Option.some.inj he

-- The context contains the row index, the partial grid and the completion, in that order.
private def cell (u c : Bits) : Bool :=
  let r := firstFrame u
  let G := firstFrame (afterFrame u)
  let C := afterFrame (afterFrame u)
  decide (value G r c = value G c r) && (decide (value C r c = value C c r) &&
    ((decide (value G r c = 0) || decide (value G r c = value C r c)) &&
      anyF (fun j a => decide (decodeNat j + 1 = decodeNat a)) c (frameAt r C)))

private def line (t r : Bits) : Bool := allF cell (delimit r ++ t) (indices (firstFrame t))

private def check (x w : Bits) : Bool :=
  let n := firstFrame x
  let G := afterFrame x
  decide (0 < decodeNat n) && (shape n G && (shape n w &&
    allF line (delimit G ++ w) (indices G)))

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := LatinSquareCompletionInstance) p.1).isSome &&
    ((bitDecode (α := Grid) p.2).isSome && check p.1 p.2)

private theorem check_spec {x w : Bits} {i : LatinSquareCompletionInstance} {C : Grid}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : check x w = true ↔ Fits i C := by
  obtain ⟨hn, hg⟩ := decode_pair_fields hx
  have en : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  simp only [check, Bool.and_eq_true, shape_spec hg, shape_spec hw, en, decide_eq_true_eq, Fits]
  refine and_congr_right' (and_congr_right fun hG => and_congr_right fun hC => ?_)
  rw [indices_spec hg, hG.1]
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  rw [line, firstFrame_delimit, indices_spec hg, hG.1]
  refine forall_congr' fun c => forall_congr' fun hc => ?_
  simp only [cell, firstFrame_delimit, afterFrame_delimit, value_spec hg hG hr hc,
    value_spec hg hG hc hr, value_spec hw hC hr hc, value_spec hw hC hc hr, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  rw [anyF_decode (Q := fun a => decide (c + 1 = a)) (row_decode hw hC hr)]
  · simp
  · intro b a ha
    rw [decode_encodeNat, show decodeNat b = a from Option.some.inj ha]

/-! ### Polynomial time, including on malformed strings -/

private theorem polyIndices : IsPolyTime indices := by
  have hm : IsPolyTime FrameMap.frameMarks := polyScan _ _ _
  have ht := polyTabulate hm (polyConst []) (f := fun i _ => delimit (encodeNat i.length))
    (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength)
  unfold indices
  simpa only [List.map_map, Function.comp_def, List.flatMap_def, List.length_replicate] using ht

private theorem polyShape {n G : Bits → Bits} (hn : IsPolyTime n) (hg : IsPolyTime G) :
    IsPolyTime fun s => shape (n s) (G s) :=
  combine Bool.and (polyFrameCountEq hn hg)
    (polyAllF (P := frameCountEq) (polyFrameCountEq polyFirstFrame polyAfterFrame) hn hg)

private theorem polyCell : IsPolyTime fun s => cell (firstFrame s) (afterFrame s) := by
  have r := polyFirstFrame.comp polyFirstFrame
  have c := polyAfterFrame
  have g := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have w := (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame
  have clue := polyFrameAt c (polyFrameAt r g)
  have row := polyFrameAt r w
  have filled := polyFrameAt c row
  have occurs := polyAnyF (P := fun j a => decide (decodeNat j + 1 = decodeNat a))
    (polyNatAdd polyFirstFrame (polyConst [true]) polyAfterFrame) c row
  exact combine Bool.and (polyNatEq clue (polyFrameAt r (polyFrameAt c g)))
    (combine Bool.and (polyNatEq filled (polyFrameAt r (polyFrameAt c w)))
      (combine Bool.and (combine Bool.or (polyNatEq clue (polyConst []))
        (polyNatEq clue filled)) occurs))

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have n := x.comp polyFirstFrame
  have g := x.comp polyAfterFrame
  have hline : IsPolyTime fun s => line (firstFrame s) (afterFrame s) :=
    polyAllF polyCell (polyPack polyAfterFrame polyFirstFrame)
      ((polyFirstFrame.comp polyFirstFrame).comp polyIndices)
  have hcheck := combine Bool.and (polyNatLt (polyConst []) n)
    (combine Bool.and (polyShape n g) (combine Bool.and (polyShape n w)
      (polyAllF hline (polyPack g w) (g.comp polyIndices))))
  have grid := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have raw := combine Bool.and (polyDecodable_prod polyDecodable_nat grid _ x)
    (combine Bool.and (grid _ w) hcheck)
  refine polyFromRaw raw fun ⟨a, b⟩ => ?_
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-! ### The completed grid has polynomial size -/

private theorem Fits.size {x : Bits} {i : LatinSquareCompletionInstance} {C : Grid}
    (h : Fits i C) (hx : bitDecode x = some i) :
    (bitEncode C).length ≤ 7 * (x.length + 1) ^ 3 := by
  have hn : i.1 ≤ x.length := h.2.1.1 ▸ decoded_snd_list_length_le hx
  have hc := h.2.2.1
  calc
    _ ≤ C.length * (2 * ((i.1 + 1) * (2 * (i.1 + 1) + 1)) + 1) := by
      apply length_encode_list_le
      intro row hm
      refine bounded_nat_list_encode_length_le _ _ (by rw [hc.2 _ hm]; omega) ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hm
      intro a ha
      exact Nat.lt_succ_of_le (h.bound (hr.trans_eq hc.1) (by
        rw [List.getD_eq_getElem _ _ hr]; exact ha))
    _ ≤ 7 * (i.1 + 1) ^ 3 := by rw [hc.1]; nlinarith [Nat.zero_le (i.1 ^ 3)]
    _ ≤ _ := by gcongr

/-- **SYMMETRIC LATIN SQUARE COMPLETION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem symmetricLatinSquareCompletion_mem_NP :
    symmetricLatinSquareCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 7 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := LatinSquareCompletionInstance) x with
  | none => simp [symmetricLatinSquareCompletionDec, hx, verify]
  | some i =>
    simp only [symmetricLatinSquareCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, fits⟩ := complete hw hf
      refine ⟨bitEncode C, by simpa using fits.size hx, ?_⟩
      simpa only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and] using
        (check_spec hx (bitDecode_bitEncode C)).mpr fits
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Grid) w with
      | none => simp [verify, hw] at hv
      | some C =>
        have hc : check x w = true := by simpa [verify, hx, hw] using hv
        exact ((check_spec hx hw).mp hc).sound

end MetaMathlibExt.Complexity.NPComplete.SymmetricLatinSquareCompletion
