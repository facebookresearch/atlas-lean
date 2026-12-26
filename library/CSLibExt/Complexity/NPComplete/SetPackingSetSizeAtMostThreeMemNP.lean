/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Input.ClosestNormalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Flatten

/-!
# SET PACKING with sets of size at most 3 belongs to NP

The problem and its encoding are those of
`CSLibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThreeDefs`. A certificate is a list `S` of
sets, the chosen sets. The verifier accepts an instance `(n, C, K)` and a certificate `S` when

* every set of `C` has at most three elements, all below `n`, and no element twice;
* `0 < K`, and `S` lists exactly `K` sets;
* every set of `S` is a set of `C`;
* the sets of `S` are distinct, and no element occurs twice in the concatenation of the sets
  of `S`.

A certificate passing these checks gives a packing: its sets are distinct sets of `C`, so some
sublist of `C` lists them, possibly in another order, and since no element occurs twice in their
concatenation, two distinct chosen sets share no element. Conversely, on a well-formed instance
the first `K` sets of a packing pass the checks, and their encoding is at most three times as long
as the input (`length_certificate_le`).

* `checkRaw` is the verifier on the raw bit strings, built from the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and the frame-multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`, which finds repeated entries once
  every natural number is written in canonical binary form (`canon1`, `canon2`); `checkRaw_iff`
  reads it on a decoded instance and certificate.
* `setPackingSetSizeAtMostThree_mem_NP`: SET PACKING with sets of size at most 3 belongs to NP.

## Implementation notes

The section "Copied helpers" holds what is taken from the private code of
`CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`: copies of its canonicalizing scan
`natStep`, `natFinish`, `scan_nat_aux` and `scan_nat`; `canon1` and `canon2`, the one-level and
two-level forms of its `canonRows` (`map2 natStep natFinish none`); and `polyCount`, adapted from
its `polyCount`. `polyCheckRaw`, `polyVerify` and the proof of
`setPackingSetSizeAtMostThree_mem_NP` follow `polyCheckRaw`, `polyVerify` and
`conjunctiveBooleanQuery_mem_NP` of
`CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.FramedCNF (normalizeNat)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open SetPacking (SetPackingInstance SetPackingFeasible)

/-! ### Copied helpers -/

-- Copy of the private `natStep` of `KAnonymityMemNP.lean`: the scan copies a payload and
-- remembers its last bit.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

-- Copy of the private `natFinish` of `KAnonymityMemNP.lean`: `true` after a final `false`.
private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

-- Copy of the private `scan_nat_aux` of `KAnonymityMemNP.lean`.
private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

-- Copy of the private `scan_nat` of `KAnonymityMemNP.lean`.
private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

-- The one-level form of the private `canonRows` of `KAnonymityMemNP.lean`: write every natural
-- number of a list in canonical form.
private def canon1 : List Bool → List Bool := frameMap natStep natFinish none

-- The private `canonRows` (`map2 natStep natFinish none`) of `KAnonymityMemNP.lean`, unfolded:
-- write every natural number of a list of lists in canonical form.
private def canon2 : List Bool → List Bool :=
  frameMap (frameStep natStep natFinish none) (fun _ => []) (false, none)

-- Adapted from the private `polyCount` of `KAnonymityMemNP.lean`, with `dir = false` and the
-- counter `[true, true]`.
private theorem polyCount {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun z => FrameCount.countCheck false (f z) [true, true] :=
  (polyPair hf (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)

/-! ### Canonical codes of natural numbers -/

private theorem canon1_eq {x : List Bool} {l : List ℕ} (h : bitDecode x = some l) :
    canon1 x = bitEncode l := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb, canon1, frameMap_frames, encode_decoded_nat_blocks]
  simp [scan_nat]

private theorem canon2_eq {x : List Bool} {S : List (List ℕ)} (h : bitDecode x = some S) :
    canon2 x = bitEncode S := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some S at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb, canon2, frameMap_frames]
  change _ = ((S.map bitEncode).map delimit).flatten
  rw [List.map_map]
  congr 1
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hb hm
  induction hf with
  | nil => rfl
  | cons hc _ ih =>
    rw [List.map_cons, List.map_cons, ih]
    exact congrArg (· :: _) (congrArg delimit (canon1_eq hc))

/-! ### Distinct frames -/

-- With the counter `[true, true]`, the multiplicity check on an encoded list says that the
-- entries of the list are distinct.
private theorem countCheck_encode {α : Type} [BitstringEncoding α] [DecidableEq α] (L : List α) :
    FrameCount.countCheck false (bitEncode L) [true, true] = decide L.Nodup := by
  change FrameCount.countCheck false ((L.map bitEncode).map delimit).flatten [true, true] = _
  have hinj : Function.Injective (bitEncode (α := α)) :=
    Computability.Encoding.encode_injective _
  rw [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  dsimp only
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_eq_one]
  refine forall₂_congr fun s hs => ?_
  have := List.count_pos_iff.mpr hs
  simp only [beq_iff_eq, decide_eq_false_iff_not, List.length_cons, List.length_nil, not_le]
  omega

-- Removing the outer frames of an encoded list of lists encodes the concatenation of the lists.
private theorem unframeBits_bitEncode {α : Type} [BitstringEncoding α] (S : List (List α)) :
    unframeBits (bitEncode S) = bitEncode S.flatten := by
  induction S with
  | nil => exact blocks_nil _ _ _
  | cons s S ih =>
    change blocks [] (fun b => [b]) (fun _ => []) (delimit (bitEncode s) ++ bitEncode S) =
      (((s ++ S.flatten).map bitEncode).map delimit).flatten
    rw [blocks_frame, show blocks [] (fun b => [b]) (fun _ => []) (bitEncode S) =
      bitEncode S.flatten from ih]
    simp only [List.nil_append, List.append_nil, List.flatMap_singleton', List.map_append,
      List.flatten_append]
    rfl

/-! ### The verifier on raw bit strings -/

/-- A set `c` of the instance with at most three elements, each below `N`, and no element twice,
read on `delimit N ++ c`. -/
private def setOkRaw (N c : List Bool) : Bool :=
  !frameLt (encodeNat 3) c && allF (fun N e => decide (decodeNat e < decodeNat N)) N c &&
    FrameCount.countCheck false (canon1 c) [true, true]

/-- Two equal lists of natural numbers `s` and `t`, read on `delimit s ++ t`. -/
private def setEqRaw (s t : List Bool) : Bool :=
  all2 (fun _ a b => decide (decodeNat a = decodeNat b)) [] s t

/-- A set `s` of the certificate that is a set of the list `C`, read on `delimit C ++ s`. -/
private def memRaw (C s : List Bool) : Bool := anyF setEqRaw s C

/-- **The verifier.** A raw instance `x` and a raw certificate `w` decode, and the checks
pass. -/
private def checkRaw (x w : List Bool) : Bool :=
  (bitDecode (α := SetPackingInstance) x).isSome && (bitDecode (α := List (List ℕ)) w).isSome &&
    allF setOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    !(afterFrame (afterFrame x)).isEmpty &&
    frameCountEq (afterFrame (afterFrame x)) w &&
    allF memRaw (firstFrame (afterFrame x)) w &&
    FrameCount.countCheck false (canon2 w) [true, true] &&
    FrameCount.countCheck false (unframeBits (canon2 w)) [true, true]

/-! ### The verifier reads the decoded instance -/

/-- What the verifier says of an instance `(n, C, K)` and a certificate `S`. -/
private def Good (i : SetPackingInstance) (S : List (List ℕ)) : Prop :=
  (∀ c ∈ i.2.1, c.length ≤ 3 ∧ (∀ e ∈ c, e < i.1) ∧ c.Nodup) ∧ 0 < i.2.2 ∧ S.length = i.2.2 ∧
    (∀ s ∈ S, s ∈ i.2.1) ∧ S.Nodup ∧ S.flatten.Nodup

private theorem setEqRaw_eq {s t : List Bool} {a b : List ℕ} (hs : bitDecode s = some a)
    (ht : bitDecode t = some b) : setEqRaw s t = decide (a = b) := by
  rw [setEqRaw, all2_decode hs ht (Q := fun e f => decide (e = f))]
  · rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true,
      decide_eq_true_iff, ← List.forall₂_eq_eq_eq, List.forall₂_iff_zip]
    simp
  · intro e f u v he hf
    rw [← Option.some.inj he, ← Option.some.inj hf]

private theorem checkRaw_iff {x w : List Bool} {i : SetPackingInstance} {S : List (List ℕ)}
    (hx : bitDecode x = some i) (hw : bitDecode w = some S) :
    checkRaw x w = true ↔ Good i S := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hC, hK⟩ := decode_pair_fields hx₁
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have ek : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have hset : allF setOkRaw (firstFrame x) (firstFrame (afterFrame x)) =
      C.all fun c => !decide (3 < c.length) && (c.all fun e => decide (e < n)) &&
        decide c.Nodup := by
    rw [allF_decode hC]
    intro b c hb
    rw [setOkRaw, frameLt_decode hb, decode_encodeNat, canon1_eq hb, countCheck_encode,
      allF_decode hb (Q := fun e => decide (e < n))]
    intro e v he
    rw [← Option.some.inj he, en]
  have hmem : allF memRaw (firstFrame (afterFrame x)) w =
      S.all fun s => C.any fun t => decide (s = t) := by
    rw [allF_decode hw]
    intro b s hb
    rw [memRaw, anyF_decode hC]
    intro t c ht
    exact setEqRaw_eq hb ht
  have hK0 : (afterFrame (afterFrame x)).isEmpty = decide (K = 0) := by
    rw [← ek, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff, decodeNat_eq_zero_iff]
  rw [checkRaw, hx, hw, hset, hK0, frameCountEq_decode hw, ek, hmem, canon2_eq hw,
    countCheck_encode, unframeBits_bitEncode, countCheck_encode]
  simp only [Good, Option.isSome_some, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    Nat.pos_iff_ne_zero, exists_eq_right', and_assoc, ne_eq]

/-! ### Soundness and completeness -/

-- Distinct sets of `C` are listed, in some order, by a sublist of `C`; disjointness of distinct
-- chosen sets comes from the concatenation having no repeated element.
private theorem good_sound {i : SetPackingInstance} {S : List (List ℕ)} (h : Good i S) :
    WellFormed i ∧ SetPackingFeasible i := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨hC, hK, hlen, hmem, hnd, hfl⟩ := h
  obtain ⟨sub, hperm, hsub⟩ := List.subperm_of_subset hnd hmem
  have hdis : S.Pairwise List.Disjoint := (List.nodup_flatten.mp hfl).2
  refine ⟨⟨fun s hs => ⟨(hC s hs).2.2, (hC s hs).2.1⟩, fun c hc => (hC c hc).1, hK, ?_⟩,
    sub, hsub, hperm.nodup_iff.mpr hnd, ?_, ?_⟩
  · calc K = S.length := hlen.symm
      _ = sub.length := hperm.length_eq.symm
      _ ≤ C.length := hsub.length_le
  · rw [hperm.length_eq, hlen]
  · intro s₁ h₁ s₂ h₂ hne e he₁ he₂
    exact hdis.forall (hperm.subset h₁) (hperm.subset h₂) hne he₁ he₂

-- The first `K` sets of a packing.
private theorem good_complete {i : SetPackingInstance} (hw : WellFormed i)
    (hf : SetPackingFeasible i) : ∃ S : List (List ℕ), S.Sublist i.2.1 ∧ Good i S := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨hwf, h3, hK, -⟩ := hw
  obtain ⟨sub, hsub, hnd, hKle, hdis⟩ := hf
  have ht : (sub.take K).Sublist C := (List.take_sublist K sub).trans hsub
  refine ⟨sub.take K, ht, fun c hc => ⟨h3 c hc, (hwf c hc).2, (hwf c hc).1⟩, hK, ?_,
    fun s hs => ht.subset hs, hnd.sublist (List.take_sublist K sub), ?_⟩
  · simp [List.length_take, hKle]
  · rw [List.nodup_flatten]
    refine ⟨fun s hs => (hwf s (ht.subset hs)).1, ?_⟩
    exact (hnd.pairwise_of_forall_ne fun a ha b hb hab e hea heb =>
      hdis a ha b hb hab e hea heb).sublist (List.take_sublist K sub)

/-! ### The certificate is short -/

/-- **The certificate is short.** A sublist of the sets of an instance has an encoding at most
three times as long as an encoding `x` of the instance. -/
private theorem length_certificate_le {x : List Bool} {i : SetPackingInstance}
    (hx : bitDecode x = some i) {S : List (List ℕ)} (hS : S.Sublist i.2.1) :
    (bitEncode S).length ≤ 3 * x.length := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨Np, r, rfl, -, hr⟩ := decoded_pair_parts hx
  obtain ⟨Cs, Kp, rfl, hCs, -⟩ := decoded_pair_parts hr
  have h₁ : (bitEncode S).length ≤ (bitEncode C).length :=
    (((hS.map bitEncode).map delimit).flatten).length_le
  have h₂ := Cslib.Complexity.ClosestNormalize.rows_encode_length_le hCs
  simp only [List.length_append, length_delimit]
  omega

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hc2 : IsPolyTime canon2 := polyFrameMap _ _ _
  have hSet : IsPolyTime fun s => setOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNotB (polyFrameLt (polyConst (encodeNat 3)) hA))
      (polyAllF (P := fun N e => decide (decodeNat e < decodeNat N)) (polyNatLt hA hF) hF hA))
      (polyCount (hA.comp (polyFrameMap natStep natFinish none)))
  have hEq : IsPolyTime fun s => setEqRaw (firstFrame s) (afterFrame s) :=
    polyAll2 (P := fun _ a b => decide (decodeNat a = decodeNat b))
      (polyNatEq (hA.comp hF) (hA.comp hA)) (polyConst []) hF hA
  have hMem : IsPolyTime fun s => memRaw (firstFrame s) (afterFrame s) := polyAnyF hEq hA hF
  have hDec := combine Bool.and
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat) _ hX)
    (polyDecodable_list (polyDecodable_list polyDecodable_nat) _ hW)
  have hC := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hW₂ := hW.comp hc2
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and hDec (polyAllF hSet (hX.comp hF) hC))
    (polyNotB (hK.comp polyIsEmpty))) (polyFrameCountEq hK hW)) (polyAllF hMem hC hW))
    (polyCount hW₂)) (polyCount (hW₂.comp (polyBlocks _ _ _)))

-- The verifier on a pair of bit strings, read on its canonical encoding. Follows the private
-- `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerify : IsPolyTime fun q : List Bool × List Bool => checkRaw q.1 q.2 := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  refine polyFromRaw (polyCheckRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) ?_
  rintro ⟨x, w⟩
  change checkRaw (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
    (unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = checkRaw x w
  rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]

/-- **SET PACKING belongs to NP for sets of size at most 3.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem setPackingSetSizeAtMostThree_mem_NP :
    setPackingSetSizeAtMostThreeDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 3 * Polynomial.X, fun q => checkRaw q.1 q.2, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SetPackingInstance) x with
  | none => simp [setPackingSetSizeAtMostThreeDec, hx, checkRaw]
  | some i =>
    simp only [setPackingSetSizeAtMostThreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, hfe⟩
      obtain ⟨S, hS, hgood⟩ := good_complete hwf hfe
      exact ⟨bitEncode S, by simpa using length_certificate_le hx hS,
        (checkRaw_iff hx (bitDecode_bitEncode S)).mpr hgood⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List (List ℕ)) w with
      | none => simp [checkRaw, hw] at hv
      | some S => exact good_sound ((checkRaw_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThree
