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
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameChains
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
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
open DecodedInputTests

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

private abbrev Fits (i : ShortestCommonSupersequenceInstance) (w : List Bool) : Prop :=
  w.length ≤ i.2 ∧ ∀ row ∈ i.1, row.Sublist w

-- The examples pass the word itself rather than its list encoding.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ShortestCommonSupersequenceInstance) q.1).any fun i => decide (Fits i q.2)

private theorem verify_spec {x : List Bool} {rows : List (List Bool)} {k : ℕ}
    (hd : bitDecode x = some (rows, k)) (w : List Bool) :
    verify (x, w) ↔ w.length ≤ k ∧ ∀ row ∈ rows, row.Sublist w := by
  simp [verify, hd, Fits]

/-- **SHORTEST COMMON SUPERSEQUENCE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem shortestCommonSupersequence_mem_NP :
    shortestCommonSupersequenceDec ∈ Cslib.Complexity.NP := by
  have canonical {p w : List Bool} (h : bitDecode p = some w) : p = bitEncode w := by
    change p = ((w.map bitEncode).map delimit).flatten
    rw [List.map_map]
    exact FrameChains.eq_flatten_of_bitDecode_bools h
  have hw := polyDecodable_list polyDecodable_bool
  refine mem_NP_of_checks (good := ShortestCommonSupersequenceFeasible) (check := Fits)
    (polyDecodable_prod (polyDecodable_list hw) polyDecodable_nat) hw Polynomial.X
    (fun x => ?_) ?_ (fun _ w h => ⟨w, h⟩) ?_
  · cases hx : bitDecode (α := ShortestCommonSupersequenceInstance) x <;>
      simp [shortestCommonSupersequenceDec, hx]
  · apply Checks.and (Checks.lengthLe Reads.self.snd Reads.self.fst.snd)
    apply Checks.all Reads.self.fst.fst
    have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have init := polyPack ((polyFirstFrame.comp polyAfterFrame).comp hu) (polyAfterFrame.comp hu)
    have run := init.comp (polyAdvance.iterate 3 advance_bound)
    refine ⟨_, (run.comp polyAfterFrame).comp polyIsEmpty, ?_⟩
    intro s z h
    obtain ⟨hi, hr⟩ := decode_pair_fields h
    simp only [Function.comp_apply, canonical hr, canonical (decode_pair_fields hi).2,
      unframeBits_encode]
    exact advance_spec _ _ _ (by simp [length_bitEncode_bits]; omega)
  · rintro x ⟨rows, k⟩ hd ⟨w, hw, hs⟩
    have hbound : 3 * rows.flatten.length ≤ x.length := by
      rw [List.length_flatten, ← List.sum_map_mul_left]
      refine (sum_le_of_decode _ (fun _ _ h => ?_) (decode_pair_fields hd).1).trans ?_
      · rw [canonical h, length_bitEncode_bits]
      · have := length_frames x
        omega
    simp only [length_bitEncode_bits, Polynomial.eval_X]
    by_cases hk : rows.flatten.length ≤ k
    · exact ⟨rows.flatten, ⟨hk, fun _ h => List.sublist_flatten_of_mem h⟩, by omega⟩
    · exact ⟨w, ⟨hw, hs⟩, by omega⟩

end MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence
