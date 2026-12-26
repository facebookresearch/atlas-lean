/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MINIMUM COVER with sets of size at most 3 belongs to NP

A certificate is a pair `(U, J)`: a list `U` of the elements of the universe `{0, ..., n - 1}` and
a list `J` of indices of chosen sets. The check `check i (U, J)` asks that the instance is well
formed (every set has no repeated element, only elements below `n` and at most three elements,
and `0 < K ≤ |C|`), that `U` has `n` entries and no repeated one, that `J` has at most `K`
entries, and that every entry of `U` belongs to a set whose index is in `J`. A covered entry lies
in a set of the instance, so it is below `n`, and `n` distinct entries below `n` are all the
numbers below `n`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with the
  cover `chosen C J`, the sets whose indices are in `J`, in the order of `C`; a well-formed
  instance with a cover passes the certificate of the elements `0, ..., n - 1` and the indices of
  the cover's sets, which has at most `10 (|x| + 1)²` bits on an encoding `x`
  (`length_certificate_le`), since every element of the universe lies in a set of the instance.
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (the counts with `frameCountEq` and
  `frameLt`, the cover with `anyF` and `frameAt`) and, for the two tests of distinct elements,
  the frame-multiplicity test `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on the
  normalized elements; `checkRaw_eq` relates it to `check`.
* `minimumCoverSetSizeAtMostThree_mem_NP`: MINIMUM COVER with sets of size at most 3 belongs to
  NP.

The normalizing scan (`natStep`, `natFinish`, `scan_nat_aux` and `scan_nat`),
`bitDecode_list_iff` and `countCheck_frames` are copied from the private declarations of the same
names in `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, and `countCheck_natMap` is adapted
from its `canon_iff`. The decoding and polynomial-time frame of the verifier (`verify` and its
three decoding lemmas, `polyVerify`, `decodeNat_eq_of_decode`, `size_decodeNat_le` and the proof
of `minimumCoverSetSizeAtMostThree_mem_NP`) is adapted from the private declarations of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyPair)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open SetCover (SetCoverInstance SetCoverFeasible)

/-! ### The check on decoded instances -/

/-- The certificate: a list of the elements of the universe and a list of indices of chosen sets.
-/
private abbrev Certificate := List ℕ × List ℕ

/-- A set of an instance with universe size `n`: no repeated element, only elements below `n`,
and at most three elements. -/
private def setOk (n : ℕ) (s : List ℕ) : Bool :=
  decide s.Nodup && s.all (fun x => decide (x < n)) && decide (s.length ≤ 3)

/-- The element `u` belongs to a set of `C` whose index is in `J`. -/
private def covered (C : List (List ℕ)) (J : List ℕ) (u : ℕ) : Bool :=
  J.any fun j => (C.getD j []).any fun e => decide (e = u)

/-- The check of a certificate `(U, J)` against a decoded instance `(n, C, K)`. -/
private def check (i : SetCoverInstance) (c : Certificate) : Bool :=
  i.2.1.all (setOk i.1) && decide (0 < i.2.2) && decide (i.2.2 ≤ i.2.1.length) &&
    decide (c.1.length = i.1) && decide c.1.Nodup && decide (c.2.length ≤ i.2.2) &&
    c.1.all (covered i.2.1 c.2)

private theorem covered_iff {C : List (List ℕ)} {J : List ℕ} {u : ℕ} :
    covered C J u = true ↔ ∃ j ∈ J, u ∈ C.getD j [] := by
  simp [covered]

/-! #### Soundness -/

/-- A list of `n` distinct entries below `n` contains every number below `n`. -/
private theorem mem_of_nodup {t : List ℕ} {n : ℕ} (hnd : t.Nodup) (hlen : t.length = n)
    (hlt : ∀ x ∈ t, x < n) : ∀ v < n, v ∈ t := by
  have hsub : t.toFinset ⊆ Finset.range n := fun x hx =>
    Finset.mem_range.2 (hlt x (List.mem_toFinset.1 hx))
  have hcard : (Finset.range n).card ≤ t.toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hlen]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro v hv
  rw [← List.mem_toFinset, heq]
  exact Finset.mem_range.2 hv

/-- The sets of `C` whose indices are in `J`, in the order of `C`. -/
private def chosen (C : List (List ℕ)) (J : List ℕ) : List (List ℕ) :=
  ((List.finRange C.length).filter fun k => decide (k.val ∈ J)).map (C[·])

private theorem chosen_sublist (C : List (List ℕ)) (J : List ℕ) : (chosen C J).Sublist C :=
  List.map_getElem_sublist ((List.pairwise_lt_finRange _).filter _)

private theorem length_chosen_le (C : List (List ℕ)) (J : List ℕ) :
    (chosen C J).length ≤ J.length := by
  have hnd : (((List.finRange C.length).filter fun k => decide (k.val ∈ J)).map Fin.val).Nodup :=
    ((List.nodup_finRange _).filter _).map Fin.val_injective
  have hsub : ((List.finRange C.length).filter fun k => decide (k.val ∈ J)).map Fin.val ⊆ J := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    simpa using (List.mem_filter.1 hk).2
  have := (hnd.subperm hsub).length_le
  simpa [chosen] using this

/-- An index whose set contains an element is the index of a set of `C`. -/
private theorem lt_length_of_mem {C : List (List ℕ)} {j u : ℕ} (h : u ∈ C.getD j []) :
    j < C.length := by
  by_contra hj
  rw [List.getD_eq_default _ _ (by omega)] at h
  simp at h

/-- **Soundness.** A passing certificate gives a well-formed instance with a cover. -/
private theorem check_sound {i : SetCoverInstance} {c : Certificate} (h : check i c = true) :
    WellFormed i ∧ SetCoverFeasible i := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨U, J⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hsets, hK⟩, hKC⟩, hUlen⟩, hUnd⟩, hJ⟩, hcov⟩ := h
  have hset : ∀ s ∈ C, s.Nodup ∧ (∀ x ∈ s, x < n) ∧ s.length ≤ 3 := fun s hs => by
    have := hsets s hs
    simp only [setOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hcov' : ∀ u ∈ U, ∃ j ∈ J, u ∈ C.getD j [] := fun u hu => covered_iff.1 (hcov u hu)
  have hlt : ∀ u ∈ U, u < n := fun u hu => by
    obtain ⟨j, -, hj⟩ := hcov' u hu
    have hjC := lt_length_of_mem hj
    rw [List.getD_eq_getElem _ _ hjC] at hj
    exact (hset _ (List.getElem_mem hjC)).2.1 u hj
  have hall := mem_of_nodup hUnd hUlen hlt
  refine ⟨⟨fun s hs => ⟨(hset s hs).1, (hset s hs).2.1⟩, fun s hs => (hset s hs).2.2, hK, hKC⟩,
    chosen C J, chosen_sublist C J, (length_chosen_le C J).trans hJ, fun x hx => ?_⟩
  obtain ⟨j, hjJ, hxj⟩ := hcov' x (hall x hx)
  have hjC := lt_length_of_mem hxj
  refine ⟨C[j], List.mem_map.2 ⟨⟨j, hjC⟩, List.mem_filter.2 ⟨List.mem_finRange _, by
    simpa using hjJ⟩, rfl⟩, ?_⟩
  rwa [List.getD_eq_getElem _ _ hjC] at hxj

/-! #### Completeness -/

/-- **Completeness.** A well-formed instance with a cover, the sets of `C` at the indices `is`,
passes the certificate of the elements `0, ..., n - 1` and the indices `is`. -/
private theorem check_complete {i : SetCoverInstance} (hw : WellFormed i)
    {is : List (Fin i.2.1.length)} (hK : (is.map (i.2.1[·])).length ≤ i.2.2)
    (hcov : ∀ x < i.1, ∃ s ∈ is.map (i.2.1[·]), x ∈ s) :
    check i (List.range i.1, is.map Fin.val) = true := by
  obtain ⟨hsc, h3, hK0, hKC⟩ := hw
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨fun s hs => ?_, hK0⟩, hKC⟩, List.length_range⟩, List.nodup_range⟩, ?_⟩,
    fun u hu => ?_⟩
  · simp only [setOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨(hsc s hs).1, (hsc s hs).2⟩, h3 s hs⟩
  · rw [List.length_map] at hK ⊢
    exact hK
  · rw [covered_iff]
    obtain ⟨s, hs, hus⟩ := hcov u (List.mem_range.1 hu)
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs
    exact ⟨k.val, List.mem_map_of_mem hk, by rw [List.getD_eq_getElem _ _ k.isLt]; exact hus⟩

/-! ### Scans that normalize numbers -/

/-- Copies the bits of a payload, remembering the last one. -/
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

/-- Appends `true` after a final `false`, which normalizes a binary payload. -/
private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

/-- The numbers of a raw list of numbers, normalized. -/
private def natMap : List Bool → List Bool := frameMap natStep natFinish none

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem bitDecode_list_iff {α : Type} [BitstringEncoding α] (x : List Bool)
    (l : List α) : bitDecode x = some l ↔ ∃ bs : List (List Bool),
      x = (bs.map delimit).flatten ∧ List.Forall₂ (fun b a => bitDecode b = some a) bs l := by
  constructor
  · intro h
    change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
      List.mapM_eq_some_iff_forall₂.mp hm⟩
  · rintro ⟨bs, rfl, hf⟩
    change (undelimitBlocks _).bind (List.mapM bitDecode) = some l
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr hf

private theorem natMap_eq {R : List Bool} {as : List ℕ} (h : bitDecode R = some as) :
    natMap R = bitEncode as := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs, natMap, frameMap_frames,
    Cslib.Complexity.PolynomialEncoding.encode_decoded_nat_blocks]
  simp only [scan_nat]

private theorem countCheck_frames (dir : Bool) (L : List (List Bool)) (u : List Bool) :
    countCheck dir (L.map delimit).flatten u =
      L.all fun s => decide (u.length ≤ L.count s) == dir := by
  simp [countCheck, undelimitBlocks_flatten_delimit]

/-- On a decoded list of numbers, the frame-multiplicity test on the normalized numbers says that
the numbers are pairwise distinct. -/
private theorem countCheck_natMap {R : List Bool} {as : List ℕ} (h : bitDecode R = some as) :
    countCheck false (natMap R) [true, true] = decide as.Nodup := by
  rw [natMap_eq h]
  change countCheck false (((as.map bitEncode).map delimit).flatten) [true, true] = _
  rw [countCheck_frames]
  have hinj : Function.Injective (bitEncode : ℕ → List Bool) :=
    (BitstringEncoding.toEncoding (α := ℕ)).encode_injective
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ as.map bitEncode
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega

/-! ### The check on raw bit strings -/

/-- The element `a` is below the number `c`. -/
private def idxRaw (c a : List Bool) : Bool := decide (decodeNat a < decodeNat c)

/-- A raw set `s` of an instance whose raw universe size is `c`: no repeated element, only
elements below `c`, and at most three elements (`[true, true]` is the binary form of `3`). -/
private def setRaw (c s : List Bool) : Bool :=
  countCheck false (natMap s) [true, true] && allF idxRaw c s && !frameLt [true, true] s

/-- The raw element `e` is the raw element `u`. -/
private def eqRaw (u e : List Bool) : Bool := decide (decodeNat e = decodeNat u)

/-- The raw set with the raw index `j`, read with `c = delimit u ++ C` for a raw element `u` and
the raw sets `C`, contains `u`. -/
private def hitRaw (c j : List Bool) : Bool :=
  anyF eqRaw (firstFrame c) (frameAt j (afterFrame c))

/-- The raw element `u` belongs to a set whose index is listed, read with `c = delimit C ++ J`
for the raw sets `C` and the raw indices `J`. -/
private def coverRaw (c u : List Bool) : Bool :=
  anyF hitRaw (delimit u ++ firstFrame c) (afterFrame c)

/-- The check on a raw instance `x` and a raw certificate `c`. -/
private def checkRaw (x c : List Bool) : Bool :=
  allF setRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    !(afterFrame (afterFrame x)).isEmpty &&
    frameLt (afterFrame (afterFrame x)) (delimit [] ++ firstFrame (afterFrame x)) &&
    frameCountEq (firstFrame x) (firstFrame c) &&
    countCheck false (natMap (firstFrame c)) [true, true] &&
    !frameLt (afterFrame (afterFrame x)) (afterFrame c) &&
    allF coverRaw (delimit (firstFrame (afterFrame x)) ++ afterFrame c) (firstFrame c)

/-- The verifier: both components decode and pass the raw check. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := SetCoverInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem notEmpty_eq (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
  have h := decodeNat_eq_zero_iff p
  cases p with
  | nil => simp [h.2 rfl]
  | cons b p =>
    have : decodeNat (b :: p) ≠ 0 := fun h0 => by simpa using h.1 h0
    simp only [List.isEmpty_cons, Bool.not_false]
    exact (decide_eq_true (Nat.pos_of_ne_zero this)).symm

private theorem not_decide_lt (a b : ℕ) : (!decide (b < a)) = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · simp [h, Nat.not_lt.2 h]
  · simp [h, Nat.lt_of_not_le h]

private theorem setRaw_eq {cw sw : List Bool} {n : ℕ} {s : List ℕ}
    (hn : bitDecode (α := ℕ) cw = some n) (hs : bitDecode sw = some s) :
    setRaw cw sw = setOk n s := by
  have h3 : decodeNat [true, true] = 3 := rfl
  rw [setRaw, countCheck_natMap hs, allF_decode hs (fun b a hb => by
    rw [idxRaw, decodeNat_eq_of_decode hb, decodeNat_eq_of_decode hn]), frameLt_decode hs, h3,
    not_decide_lt]
  rfl

/-- A raw set read at a raw index decodes to the set at the index (none out of range). -/
private theorem decode_frameAt {Cw : List Bool} {C : List (List ℕ)} (hC : bitDecode Cw = some C)
    (j : List Bool) : bitDecode (α := List ℕ) (frameAt j Cw) = some (C.getD (decodeNat j) []) := by
  by_cases hj : decodeNat j < C.length
  · rw [frameAt_decode hC hj, List.getD_eq_getElem _ _ hj]
  · rw [List.getD_eq_default _ _ (by omega)]
    obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff Cw C).1 hC
    have hfa : frameAt j (bs.map delimit).flatten = [] := by
      simp only [frameAt, undelimitBlocks_flatten_delimit]
      exact List.getD_eq_default _ _ (by rw [hf.length_eq]; omega)
    rw [hfa]
    exact (bitDecode_list_iff [] []).2 ⟨[], rfl, List.Forall₂.nil⟩

private theorem coverRaw_eq {Cw Jw uw : List Bool} {C : List (List ℕ)} {J : List ℕ}
    (hC : bitDecode Cw = some C) (hJ : bitDecode Jw = some J) :
    coverRaw (delimit Cw ++ Jw) uw = covered C J (decodeNat uw) := by
  simp only [coverRaw, firstFrame_delimit, afterFrame_delimit]
  rw [anyF_decode hJ (fun b j hb => by
    simp only [hitRaw, firstFrame_delimit, afterFrame_delimit]
    rw [anyF_decode (decode_frameAt hC b) (fun e a he => by
      rw [eqRaw, decodeNat_eq_of_decode he]), decodeNat_eq_of_decode hb])]
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x c : List Bool} {i : SetCoverInstance} {w : Certificate}
    (hx : bitDecode x = some i) (hc : bitDecode c = some w) : checkRaw x c = check i w := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨U, J⟩ := w
  obtain ⟨hn, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hC, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hU, hJ⟩ := decode_pair_fields hc
  have hC' : bitDecode (α := List (List ℕ)) (delimit [] ++ firstFrame (afterFrame x)) =
      some ([] :: C) := by
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_delimit, hC,
      (bitDecode_list_iff [] []).2 ⟨[], rfl, List.Forall₂.nil⟩]
    rfl
  have hKC : frameLt (afterFrame (afterFrame x)) (delimit [] ++ firstFrame (afterFrame x)) =
      decide (K ≤ C.length) := by
    rw [frameLt_decode hC', decodeNat_eq_of_decode hK, List.length_cons]
    exact decide_eq_decide.2 Nat.lt_succ_iff
  simp only [checkRaw, check, hKC, notEmpty_eq, decodeNat_eq_of_decode hK,
    frameCountEq_decode hU, decodeNat_eq_of_decode hn, countCheck_natMap hU, frameLt_decode hJ,
    not_decide_lt]
  rw [allF_decode hC (fun b s hb => setRaw_eq hn hb),
    allF_decode hU (fun b u hb => by rw [coverRaw_eq hC hJ, decodeNat_eq_of_decode hb])]

private theorem verify_of_decode {x c : List Bool} {i : SetCoverInstance} {w : Certificate}
    (hx : bitDecode x = some i) (hc : bitDecode c = some w) : verify (x, c) = check i w := by
  simp [verify, hx, hc, checkRaw_eq hx hc]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := SetCoverInstance) x = none) (c : List Bool) :
    verify (x, c) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {c : List Bool}
    (hc : bitDecode (α := Certificate) c = none) (x : List Bool) : verify (x, c) = false := by
  simp [verify, hc]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X C : List Bool → List Bool} (hX : IsPolyTime X)
    (hC : IsPolyTime C) : IsPolyTime fun s => checkRaw (X s) (C s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hE := polyIsEmpty
  have hnil := polyConst []
  have hNat : IsPolyTime natMap := polyFrameMap _ _ _
  have hcount : ∀ {f : List Bool → List Bool}, IsPolyTime f →
      IsPolyTime fun s => countCheck false (natMap (f s)) [true, true] := fun hf =>
    (polyPair (hf.comp hNat) (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have hIdx : IsPolyTime fun s => idxRaw (firstFrame s) (afterFrame s) := polyNatLt hA hF
  have hSet : IsPolyTime fun s => setRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (hcount hA) (polyAllF hIdx hF hA))
      (polyNotB (polyFrameLt (polyConst [true, true]) hA))
  have hEq : IsPolyTime fun s => eqRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  have hHit : IsPolyTime fun s => hitRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hEq (hF.comp hF) (polyFrameAt hA (hF.comp hA))
  have hCover : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hHit (polyPack hA (hF.comp hF)) (hF.comp hA)
  have hn := hX.comp hF
  have hCs := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hU := hC.comp hF
  have hJ := hC.comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyAllF hSet hn hCs) (polyNotB (hK.comp hE)))
      (polyFrameLt hK (polyPack hnil hCs))) (polyFrameCountEq hn hU)) (hcount hU))
      (polyNotB (polyFrameLt hK hJ))) (polyAllF hCover (polyPack hCs hJ) hU)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hC := polyAfterFrame.comp hu
  have hinst : PolyDecodable SetCoverInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hC)) (polyCheckRaw hX hC)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, c⟩ := q
  have he : bitEncode (x, c) = delimit (bitEncode x) ++ bitEncode c := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate of a cover is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- **The certificate of a cover is short.** On an encoding `x` of a well-formed instance, the
certificate of a cover has at most `10 (|x| + 1)²` bits. -/
private theorem length_certificate_le {x : List Bool} {i : SetCoverInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {is : List (Fin i.2.1.length)}
    (hK : (is.map (i.2.1[·])).length ≤ i.2.2)
    (hcov : ∀ x < i.1, ∃ s ∈ is.map (i.2.1[·]), x ∈ s) :
    (bitEncode ((List.range i.1, is.map Fin.val) : Certificate)).length ≤
      10 * (x.length + 1) ^ 2 := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨nw, x₁, rfl, hn, hx₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Cw, Kw, rfl, hC, hK'⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx₁
  set y := (delimit nw ++ (delimit Cw ++ Kw)).length + 1 with hy_def
  have hy : y = 2 * nw.length + 2 * Cw.length + Kw.length + 3 := by
    simp only [hy_def, List.length_append, length_delimit]
    omega
  obtain ⟨-, -, -, hKC⟩ := hw
  dsimp only at hK hcov hKC
  have hClen : C.length ≤ Cw.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hC
  -- Every element of the universe lies in a set of the instance.
  have hnC : n ≤ Cw.length := by
    have hsub : Finset.range n ⊆ C.flatten.toFinset := by
      intro v hv
      obtain ⟨s, hs, hvs⟩ := hcov v (Finset.mem_range.1 hv)
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hs
      exact List.mem_toFinset.2 (List.mem_flatten.2 ⟨_, List.getElem_mem k.isLt, hvs⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := List.toFinset_card_le C.flatten
    have h3 := sum_le_of_decode (List.length (α := ℕ))
      (fun b s hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hC
    rw [Finset.card_range] at h1
    rw [List.length_flatten] at h2
    omega
  have hU := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le (List.range n) y
    (fun u hu => by
      have h1 : u.size ≤ u := Nat.size_le.2 Nat.lt_two_pow_self
      have h2 := List.mem_range.1 hu
      omega)
  have hJ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le (is.map Fin.val) y
    (fun j hj => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hj
      have h1 : k.val.size ≤ k.val := Nat.size_le.2 Nat.lt_two_pow_self
      have h2 := k.isLt
      dsimp only at h2
      omega)
  rw [List.length_range] at hU
  rw [List.length_map] at hJ hK
  change (delimit (bitEncode (List.range n)) ++ bitEncode (is.map Fin.val)).length ≤ _
  simp only [List.length_append, length_delimit]
  have hy1 : 1 ≤ y := by omega
  have e1 : n * (2 * y + 1) ≤ y * (2 * y + 1) := Nat.mul_le_mul_right _ (by omega)
  have e2 : is.length * (2 * y + 1) ≤ y * (2 * y + 1) := Nat.mul_le_mul_right _ (by omega)
  have e3 : y ≤ y * y := Nat.le_mul_of_pos_right _ hy1
  nlinarith

/-- **MINIMUM COVER belongs to NP for sets of size at most 3.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem minimumCoverSetSizeAtMostThree_mem_NP :
    minimumCoverSetSizeAtMostThreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SetCoverInstance) x with
  | none =>
    simp [minimumCoverSetSizeAtMostThreeDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [minimumCoverSetSizeAtMostThreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, sub, hsub, hK, hcov⟩
      obtain ⟨is, rfl, -⟩ := List.sublist_eq_map_getElem hsub
      refine ⟨bitEncode ((List.range i.1, is.map Fin.val) : Certificate), ?_, ?_⟩
      · simpa using length_certificate_le hx hw hK hcov
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hK hcov
    · rintro ⟨c, -, hv⟩
      cases hc : bitDecode (α := Certificate) c with
      | none => simp [verify_of_decode_none_right hc] at hv
      | some w =>
        rw [verify_of_decode hx hc] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThree
