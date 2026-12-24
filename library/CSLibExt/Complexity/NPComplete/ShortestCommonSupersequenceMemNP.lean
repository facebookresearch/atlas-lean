/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SHORTEST COMMON SUPERSEQUENCE is NP-complete

Source:
K.-J. Räihä and E. Ukkonen, "The shortest common supersequence problem over binary alphabet is
NP-complete", Theoretical Computer Science 16 (1981), 187-198. (D. Maier, "The complexity of
some problems on subsequences and supersequences", JACM 25 (1978), 322-336, proves SCS only for
a five-symbol alphabet; the binary case is Räihä-Ukkonen.)
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ShortestCommonSupersequenceDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SHORTEST COMMON SUPERSEQUENCE belongs to NP

The certificate is the proposed binary word. If the length bound allows the concatenation of
all rows, that word suffices; otherwise every feasible word is shorter than the concatenation.
The verifier compares the binary bound with the number of bits in the certificate and greedily
matches each row against it. The reduction from SAT is proved in
`CSLibExt.Complexity.NPComplete.ShortestCommonSupersequenceHardness`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)

-- The state is a frame containing the unread certificate, followed by the unmatched row.
-- Consume one certificate bit, also consuming a row bit if the heads agree. Once the
-- certificate runs out the state stays fixed, so extra iterations are harmless.
private def advance (s : List Bool) : List Bool :=
  let w := firstFrame s
  let row := afterFrame s
  delimit w.tail ++ if !w.isEmpty && (w.headD false == row.headD false) then row.tail else row

private theorem polyAdvance : IsPolyTime advance := by
  have heq := IsPolyTime.combine (· == ·) (polyHead polyFirstFrame) (polyHead polyAfterFrame)
  have hmatch := IsPolyTime.combine Bool.and (polyNotB (polyFirstFrame.comp polyIsEmpty)) heq
  exact polyPack (polyFirstFrame.comp polyTail)
    (polyIte hmatch (polyAfterFrame.comp polyTail) polyAfterFrame)

private theorem advance_bound (s : List Bool) :
    (bitEncode (advance s)).length ≤ (bitEncode s).length + 3 := by
  have := length_frames s
  simp only [length_bitEncode_bits, advance, List.length_append, length_delimit, List.length_tail]
  split
  · rw [List.length_tail]
    omega
  · omega

private theorem advance_spec (w row : List Bool) (n : ℕ) (hn : w.length ≤ n) :
    (afterFrame (advance^[n] (delimit w ++ row))).isEmpty ↔ row.Sublist w := by
  induction w generalizing n row with
  | nil =>
    have h : advance (delimit [] ++ row) = delimit [] ++ row := by simp [advance]
    rw [Function.iterate_fixed h, afterFrame_delimit]
    simp
  | cons b w ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hw : w.length ≤ n := by simpa using hn
      rw [Function.iterate_succ_apply]
      simp only [advance, firstFrame_delimit, afterFrame_delimit, List.tail_cons,
        List.isEmpty_cons, Bool.not_false, Bool.true_and, List.headD_cons, ih _ n hw]
      cases row with
      | nil => simp
      | cons a row =>
        by_cases h : b = a
        · subst b; simp
        · simp [h, Ne.symm h, List.sublist_cons_iff]

-- A decoded row consists of singleton payloads. This uses no canonicality assumption on
-- the natural number in the other field of the instance.
private theorem unframe_row {p row : List Bool} (h : bitDecode p = some row) :
    unframeBits p = row := by
  change (undelimitBlocks p).bind (List.mapM bitDecode) = some row at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb]
  have hr := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hm hb
  unfold unframeBits
  induction hr with
  | nil => simp
  | cons hp _ ih =>
    rw [bool_eq_of_decode hp, List.map_cons, List.flatten_cons, blocks_frame, ih]
    rfl

private def fitsRow (w p : List Bool) : Bool := decide ((unframeBits p).Sublist w)

private theorem polyFitsRow : IsPolyTime fun s => fitsRow (firstFrame s) (afterFrame s) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hinit := polyPack polyFirstFrame (polyAfterFrame.comp hu)
  have hrun := hinit.comp (polyAdvance.iterate 3 advance_bound)
  have h := (hrun.comp polyAfterFrame).comp polyIsEmpty
  convert h using 2 with s
  apply Bool.eq_iff_iff.mpr
  rw [fitsRow, decide_eq_true_eq]
  exact (advance_spec _ _ _ (by simp [length_bitEncode_bits]; omega)).symm

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ShortestCommonSupersequenceInstance) q.1).isSome &&
    (!frameLt (afterFrame q.1) (bitEncode q.2) && allF fitsRow q.2 (firstFrame q.1))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hvalid := polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
    polyDecodable_nat _ hx
  have hlen := polyNotB (polyFrameLt (hx.comp polyAfterFrame) polyAfterFrame)
  have hall := polyAllF (P := fitsRow) polyFitsRow (polyAfterFrame.comp hu) (hx.comp polyFirstFrame)
  apply polyFromRaw (IsPolyTime.combine Bool.and hvalid (IsPolyTime.combine Bool.and hlen hall))
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem verify_spec {x : List Bool} {rows : List (List Bool)} {k : ℕ}
    (hd : bitDecode x = some (rows, k)) (w : List Bool) :
    verify (x, w) ↔ w.length ≤ k ∧ ∀ row ∈ rows, row.Sublist w := by
  obtain ⟨hr, hk⟩ := decode_pair_fields hd
  change some (decodeNat (afterFrame x)) = some k at hk
  have hall := allF_decode (P := fitsRow) (c := w) (Q := fun row => decide (row.Sublist w))
    hr (fun _ _ h => by rw [fitsRow, unframe_row h])
  simp [verify, hd, frameLt_decode (bitDecode_bitEncode w), Option.some.inj hk, hall]

private theorem verifies (x : List Bool) :
    shortestCommonSupersequenceDec x ↔ ∃ w : List Bool, w.length ≤ x.length ∧ verify (x, w) := by
  classical
  cases hd : bitDecode (α := ShortestCommonSupersequenceInstance) x with
  | none => simp [shortestCommonSupersequenceDec, verify, hd]
  | some i =>
    obtain ⟨rows, k⟩ := i
    simp only [shortestCommonSupersequenceDec, hd, decide_eq_true_eq, verify_spec hd]
    constructor
    · rintro ⟨w, hw, hs⟩
      have hbound : rows.flatten.length ≤ x.length := by
        rw [List.length_flatten]
        have h := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h)
          (decode_pair_fields hd).1
        have := length_frames x
        omega
      by_cases hk : rows.flatten.length ≤ k
      · exact ⟨rows.flatten, hbound, hk, fun _ h => List.sublist_flatten_of_mem h⟩
      · exact ⟨w, by omega, hw, hs⟩
    · rintro ⟨w, _, hw, hs⟩
      exact ⟨w, hw, hs⟩

/-- **SHORTEST COMMON SUPERSEQUENCE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem shortestCommonSupersequence_mem_NP :
    shortestCommonSupersequenceDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X, verify, polyVerify, fun x => ?_⟩
  simpa only [Polynomial.eval_X] using verifies x

end MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence
