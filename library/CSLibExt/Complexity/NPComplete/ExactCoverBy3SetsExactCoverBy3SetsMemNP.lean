/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsDefs

import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Flatten

/-!
# EXACT COVER BY 3-SETS belongs to NP

This module proves `exactCoverBy3Sets_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

section Helpers

open Computability BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

private abbrev frames (ps : List Bits) : Bits := (ps.map delimit).flatten

-- Appending a one makes any raw string a canonical natural-number payload.
private def rawEq (a b : Bits) : Bool :=
  decide (decodeNat (a ++ [true]) = decodeNat (b ++ [true]))

private theorem rawEq_spec (a b : Bits) : rawEq a b = true ↔ a = b := by
  have canon (s : Bits) : encodeNat (decodeNat (s ++ [true])) = s ++ [true] := by
    rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    simp [Cslib.Complexity.FramedCNF.normalizeNat]
  simp only [rawEq, decide_eq_true_eq]
  constructor
  · intro h
    exact List.append_cancel_right (by simpa only [canon] using congrArg encodeNat h)
  · rintro rfl
    rfl

private theorem polyRawEq : IsPolyTime fun z => rawEq (firstFrame z) (afterFrame z) :=
  polyNatEq (polyAppend polyFirstFrame (polyConst [true]))
    (polyAppend polyAfterFrame (polyConst [true]))

private def tripleOK (n s : Bits) : Bool :=
  let a := frameAt [] s
  let b := frameAt [true] s
  let c := frameAt [false, true] s
  frameCountEq [true, true] s &&
    (!decide (decodeNat a = decodeNat b) && !decide (decodeNat a = decodeNat c) &&
      !decide (decodeNat b = decodeNat c)) &&
    allF (fun bound v => decide (decodeNat v < decodeNat bound)) n s

private theorem polyTripleOK : IsPolyTime fun z => tripleOK (firstFrame z) (afterFrame z) := by
  have ha := polyFrameAt (polyConst []) polyAfterFrame
  have hb := polyFrameAt (polyConst [true]) polyAfterFrame
  have hc := polyFrameAt (polyConst [false, true]) polyAfterFrame
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (polyFrameCountEq (polyConst [true, true]) polyAfterFrame)
      (IsPolyTime.combine Bool.and
        (IsPolyTime.combine Bool.and (polyNotB (polyNatEq ha hb)) (polyNotB (polyNatEq ha hc)))
        (polyNotB (polyNatEq hb hc))))
    (polyAllF (polyNatLt polyAfterFrame polyFirstFrame) polyFirstFrame polyAfterFrame)

private def compatible (s t : Bits) : Bool :=
  rawEq s t || !anyF (fun t a =>
    anyF (fun a b => decide (decodeNat a = decodeNat b)) a t) t s

private theorem polyCompatible : IsPolyTime fun z => compatible (firstFrame z) (afterFrame z) :=
  IsPolyTime.combine Bool.or polyRawEq
    (polyNotB (polyAnyF
      (P := fun t a => anyF (fun a b => decide (decodeNat a = decodeNat b)) a t)
      (polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
        (polyNatEq polyFirstFrame polyAfterFrame) polyAfterFrame polyFirstFrame)
      polyAfterFrame polyFirstFrame))

-- The certificate contains a binary bound and a list of raw candidate payloads. Counting the
-- selected frames three times checks the bound using lists of length linear in the certificate.
private def verify (z : Bits × Bits) : Bool :=
  let q := firstFrame z.1
  let candidates := afterFrame z.1
  let n := firstFrame z.2
  let selected := afterFrame z.2
  (bitDecode (α := ExactCoverBy3SetsInstance) z.1).isSome &&
    (undelimit z.2).isSome &&
    frameCountEq q selected &&
    frameCountEq n (selected ++ selected ++ selected) &&
    allF tripleOK n candidates &&
    allF (fun c s => anyF rawEq s c) candidates selected &&
    FrameCount.countCheck false selected [false, false] &&
    allF (fun ss s => allF compatible s ss) selected selected

private theorem polyVerify : IsPolyTime verify := by
  let x := unframeBits ∘ firstFrame
  let w := unframeBits ∘ afterFrame
  have hUnframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx : IsPolyTime x := polyFirstFrame.comp hUnframe
  have hw : IsPolyTime w := polyAfterFrame.comp hUnframe
  have hq := hx.comp polyFirstFrame
  have hcs := hx.comp polyAfterFrame
  have hn := hw.comp polyFirstFrame
  have hss := hw.comp polyAfterFrame
  have h₁ := (polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))) x hx
  have h₂ := hw.comp polyUndelimitIsSome
  have h₃ := polyFrameCountEq hq hss
  have h₄ := polyFrameCountEq hn (polyAppend hss (polyAppend hss hss))
  have h₅ := polyAllF polyTripleOK hn hcs
  have h₆ := polyAllF (P := fun c s => anyF rawEq s c)
    (polyAnyF (P := rawEq) polyRawEq polyAfterFrame polyFirstFrame) hcs hss
  have h₇ := (polyPair hss (polyConst [false, false])).comp
    (FrameCount.isPolyTime_countCheck false)
  have h₈ := polyAllF (P := fun ss s => allF compatible s ss)
    (polyAllF (P := compatible) polyCompatible polyAfterFrame polyFirstFrame) hss hss
  have h := IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and
        (IsPolyTime.combine Bool.and
          (IsPolyTime.combine Bool.and
            (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and h₁ h₂) h₃) h₄) h₅)
        h₆) h₇) h₈
  apply polyEncoded (h.comp isPolyTime_singleton)
  rintro ⟨a, b⟩
  change [_] = [verify (a, b)]
  have he : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp [he, verify, x, w, Function.comp_def, unframeBits_encode]

private def elements (s : Bits) : List ℕ :=
  (bitDecode (α := List ℕ) s).getD []

private theorem decodeCandidates {r : Bits} {C : List (List ℕ)}
    (h : bitDecode r = some C) :
    ∃ cs : List Bits, r = frames cs ∧ cs.map elements = C ∧
      ∀ s ∈ cs, bitDecode s = some (elements s) := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some C at h
  obtain ⟨cs, hp, hm⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨cs, blocks_decode_sound hp, ?_⟩
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hp hm
  induction hf with
  | nil => simp
  | @cons s t ss ts hst _ ih =>
    have he : elements s = t := by simp [elements, hst]
    simpa [he, hst, List.mem_cons, forall_eq_or_imp] using ih

private theorem tripleOK_spec {n s : Bits} {t : List ℕ}
    (h : bitDecode s = some t) :
    tripleOK n s = true ↔ t.length = 3 ∧ t.Nodup ∧ ∀ v ∈ t, v < decodeNat n := by
  have hcount := frameCountEq_decode h [true, true]
  have hrange := allF_decode h (P := fun bound v => decide (decodeNat v < decodeNat bound))
    (Q := fun v => decide (v < decodeNat n)) (c := n) (fun b a hb => by
      change some (decodeNat b) = some a at hb
      rw [Option.some.inj hb])
  have hthree : decodeNat [true, true] = 3 := by decide
  rw [hthree] at hcount
  by_cases hl : t.length = 3
  · have ha := frameAt_decode h (j := []) (by rw [hl]; decide)
    have hb := frameAt_decode h (j := [true]) (by rw [hl]; decide)
    have hc := frameAt_decode h (j := [false, true]) (by rw [hl]; decide)
    change some (decodeNat (frameAt [] s)) = some _ at ha
    change some (decodeNat (frameAt [true] s)) = some _ at hb
    change some (decodeNat (frameAt [false, true] s)) = some _ at hc
    rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp at hl
    have ha' : decodeNat (frameAt [] s) = a := Option.some.inj ha
    have hb' : decodeNat (frameAt [true] s) = b := Option.some.inj hb
    have hc' : decodeNat (frameAt [false, true] s) = c := Option.some.inj hc
    simp [tripleOK, hcount, hrange, ha', hb', hc', List.nodup_cons, and_assoc]
  · simp [tripleOK, hcount, hl]

private theorem overlap_spec {t : Bits}
    (ht : bitDecode t = some (elements t)) (a : Bits) :
    anyF (fun a b => decide (decodeNat a = decodeNat b)) a t =
      (elements t).any (fun b => decide (decodeNat a = b)) := by
  apply anyF_decode ht
  intro p b hb
  change some (decodeNat p) = some b at hb
  rw [Option.some.inj hb]

private theorem compatible_spec {s t : Bits} (hs : bitDecode s = some (elements s))
    (ht : bitDecode t = some (elements t)) :
    compatible s t = true ↔ s = t ∨ (elements s).Disjoint (elements t) := by
  have h := anyF_decode hs (c := t)
    (P := fun t a => anyF (fun a b => decide (decodeNat a = decodeNat b)) a t)
    (Q := fun a => (elements t).any (fun b => decide (a = b))) (fun p a hp => by
      change some (decodeNat p) = some a at hp
      rw [overlap_spec ht, Option.some.inj hp])
  simp only [compatible, Bool.or_eq_true, rawEq_spec, Bool.not_eq_true', h]
  apply or_congr Iff.rfl
  rw [Bool.eq_false_iff]
  constructor
  · intro hd
    apply List.disjoint_left.mpr
    intro a ha hb
    exact hd (List.any_eq_true.mpr ⟨a, ha, List.any_eq_true.mpr ⟨a, hb, by simp⟩⟩)
  · intro hd hh
    obtain ⟨a, ha, hh⟩ := List.any_eq_true.mp hh
    obtain ⟨b, hb, he⟩ := List.any_eq_true.mp hh
    rw [decide_eq_true_eq] at he
    subst b
    exact List.disjoint_left.mp hd ha hb

private theorem frames_append (ss ts : List Bits) :
    frames (ss ++ ts) = frames ss ++ frames ts := by
  simp [frames]

private theorem verify_frames (q n : Bits) (cs ss : List Bits) (i : ExactCoverBy3SetsInstance)
    (hi : bitDecode (delimit q ++ frames cs) = some i)
    (hcs : ∀ s ∈ cs, bitDecode s = some (elements s)) :
    verify (delimit q ++ frames cs, delimit n ++ frames ss) = true ↔
      ss.length = decodeNat q ∧ 3 * ss.length = decodeNat n ∧
      (∀ s ∈ cs, (elements s).length = 3 ∧ (elements s).Nodup ∧
        ∀ v ∈ elements s, v < decodeNat n) ∧
      ss ⊆ cs ∧ ss.Nodup ∧
      ∀ s ∈ ss, ∀ t ∈ ss, s = t ∨ (elements s).Disjoint (elements t) := by
  have hcount : FrameCount.countCheck false (frames ss) [false, false] = true ↔ ss.Nodup := by
    simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true,
      List.length_cons, List.length_nil, beq_false, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [List.nodup_iff_count_le_one]
    constructor
    · intro h s
      by_cases hs : s ∈ ss
      · specialize h s hs
        omega
      · simp [List.count_eq_zero_of_not_mem hs]
    · intro h s _
      have := h s
      omega
  simp only [verify, hi, Option.isSome_some, undelimit_delimit, firstFrame_delimit,
    afterFrame_delimit, Bool.true_and, ← frames_append, frameCountEq,
    undelimitBlocks_flatten_delimit, List.length_append, allF, anyF, hcount,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, rawEq_spec]
  constructor
  · rintro ⟨⟨⟨⟨⟨hq, hn⟩, hc⟩, hsub⟩, hd⟩, hp⟩
    have hm : ss ⊆ cs := fun s hs => by
      obtain ⟨t, ht, rfl⟩ := hsub s hs
      exact ht
    exact ⟨hq, by omega, fun s hs => (tripleOK_spec (hcs s hs)).mp (hc s hs),
      hm, hd, fun s hs t ht => (compatible_spec (hcs s (hm hs)) (hcs t (hm ht))).mp (hp s hs t ht)⟩
  · rintro ⟨hq, hn, hc, hm, hd, hp⟩
    exact ⟨⟨⟨⟨⟨hq, by omega⟩, fun s hs => (tripleOK_spec (hcs s hs)).mpr (hc s hs)⟩,
      fun s hs => ⟨s, hm hs, rfl⟩⟩, hd⟩,
      fun s hs t ht => (compatible_spec (hcs s (hm hs)) (hcs t (hm ht))).mpr (hp s hs t ht)⟩

/-- If each list in `ts` has length three, flattening `ts` gives a list of length
`3 * ts.length`. -/
theorem length_flatten_triples {ts : List (List ℕ)} (h : ∀ s ∈ ts, s.length = 3) :
    ts.flatten.length = 3 * ts.length := by
  induction ts with
  | nil => rfl
  | cons s ts ih =>
    rw [List.flatten_cons, List.length_append, h s (by simp),
      ih (fun t ht => h t (by simp [ht])), List.length_cons]
    omega

private theorem completeSelection {q : ℕ} {C : List (List ℕ)}
    (hw : WellFormed (q, C)) (hf : ExactCoverBy3SetsFeasible (q, C)) :
    ∃ ts : List (List ℕ), ts.Sublist C ∧ ts.Nodup ∧ ts.length = q ∧
      ∀ s ∈ ts, ∀ t ∈ ts, s = t ∨ s.Disjoint t := by
  obtain ⟨sub, hsub, hcover⟩ := hf
  let ts := sub.dedup
  have ht : ts.Sublist C := (List.dedup_sublist sub).trans hsub
  have hd : ts.Nodup := List.nodup_dedup sub
  have hpair : ∀ s ∈ ts, ∀ t ∈ ts, s = t ∨ s.Disjoint t := by
    intro s hs t ht'
    by_cases he : s = t
    · exact Or.inl he
    · refine Or.inr (List.disjoint_left.mpr ?_)
      intro v hv hv'
      obtain ⟨_, _, hu⟩ := hcover v ((hw s (ht.subset hs)).2.2 v hv)
      exact he ((hu s ⟨List.mem_dedup.mp hs, hv⟩).trans (hu t ⟨List.mem_dedup.mp ht', hv'⟩).symm)
  have hnd : ts.flatten.Nodup := by
    refine List.nodup_flatten.mpr ⟨fun s hs => (hw s (ht.subset hs)).2.1, ?_⟩
    exact hd.imp_of_mem fun hs ht' hne => (hpair _ hs _ ht').resolve_left hne
  have hset : ts.flatten.toFinset = Finset.range (3 * q) := by
    ext v
    simp only [List.mem_toFinset, List.mem_flatten, Finset.mem_range]
    constructor
    · rintro ⟨s, hs, hv⟩
      exact (hw s (ht.subset hs)).2.2 v hv
    · intro hv
      obtain ⟨s, hs, _⟩ := hcover v hv
      exact ⟨s, List.mem_dedup.mpr hs.1, hs.2⟩
  have hl := length_flatten_triples (fun s hs => (hw s (ht.subset hs)).1)
  rw [← List.toFinset_card_of_nodup hnd, hset, Finset.card_range] at hl
  exact ⟨ts, ht, hd, by omega, hpair⟩

private theorem soundSelection {q : ℕ} {C ts : List (List ℕ)}
    (hw : WellFormed (q, C)) (hsub : ts ⊆ C) (hlen : ts.length = q)
    (hnd : ts.flatten.Nodup) :
    ExactCoverBy3SetsFeasible (q, C) := by
  have hr : ts.flatten.toFinset ⊆ Finset.range (3 * q) := by
    intro v hv
    obtain ⟨s, hs, hvs⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hv)
    exact Finset.mem_range.mpr ((hw s (hsub hs)).2.2 v hvs)
  have he : ts.flatten.toFinset = Finset.range (3 * q) := by
    apply Finset.eq_of_subset_of_card_le hr
    rw [List.toFinset_card_of_nodup hnd, Finset.card_range,
      length_flatten_triples (fun s hs => (hw s (hsub hs)).1), hlen]
  let sub := C.filter fun s => decide (s ∈ ts)
  have hmem (s : List ℕ) : s ∈ sub ↔ s ∈ ts := by
    simp only [sub, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hs => ⟨hsub hs, hs⟩⟩
  refine ⟨sub, List.filter_sublist, fun v hv => ?_⟩
  have hv' : v ∈ ts.flatten.toFinset := he ▸ Finset.mem_range.mpr hv
  obtain ⟨s, hs, hvs⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hv')
  refine ⟨s, ⟨(hmem s).mpr hs, hvs⟩, fun t ht => ?_⟩
  have hp := (List.nodup_flatten.mp hnd).2
  have aux {ls : List (List ℕ)} (hd : ls.Pairwise List.Disjoint) {a b : List ℕ}
      (ha : a ∈ ls) (hb : b ∈ ls) (hva : v ∈ a) (hvb : v ∈ b) : a = b := by
    induction ls with
    | nil => simp at ha
    | cons c ls ih =>
      obtain ⟨hc, hd⟩ := List.pairwise_cons.mp hd
      rcases List.mem_cons.mp ha with ha | ha
      · subst a
        rcases List.mem_cons.mp hb with hb | hb
        · exact hb.symm
        · exact False.elim (List.disjoint_left.mp (hc _ hb) hva hvb)
      · rcases List.mem_cons.mp hb with hb | hb
        · subst b
          exact False.elim (List.disjoint_left.mp (hc _ ha) hvb hva)
        · exact ih hd ha hb
  exact aux hp ((hmem t).mp ht.1) hs ht.2 hvs

private theorem verifies (x : Bits) :
    exactCoverBy3SetsDec x ↔ ∃ w : Bits, w.length ≤ 7 * x.length + 1 ∧ verify (x, w) := by
  classical
  cases hi : bitDecode (α := ExactCoverBy3SetsInstance) x with
  | none => simp [exactCoverBy3SetsDec, verify, hi]
  | some i =>
    obtain ⟨q, C⟩ := i
    obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hi
    change some (decodeNat p) = some q at hp
    have hq := Option.some.inj hp
    obtain ⟨cs, rfl, hc, hcs⟩ := decodeCandidates hr
    subst C
    simp only [exactCoverBy3SetsDec, hi, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨ts, hsub, hnd, hlen, hpair⟩ := completeSelection hw hf
      obtain ⟨ss, hss, rfl⟩ := List.sublist_map_iff.mp hsub
      have hlen' : ss.length = q := by simpa using hlen
      have hraw : (frames ss).length ≤ (frames cs).length :=
        (hss.map delimit).flatten.length_le
      have hframes : ss.length ≤ (frames ss).length := length_le_length_flatten_delimit ss
      have hbits : (encodeNat (3 * q)).length ≤ 3 * q := by
        rw [BinaryNatEncoding.length_encodeNat]
        exact Nat.size_le.mpr Nat.lt_two_pow_self
      refine ⟨delimit (encodeNat (3 * q)) ++ frames ss, ?_, ?_⟩
      · simp only [List.length_append, length_delimit]
        omega
      · apply (verify_frames p (encodeNat (3 * q)) cs ss _ hi hcs).mpr
        rw [decode_encodeNat, hq]
        refine ⟨hlen', by rw [hlen'], ?_, hss.subset, hnd.of_map, ?_⟩
        · intro s hs
          exact hw (elements s) (List.mem_map_of_mem hs)
        · intro s hs t ht
          rcases hpair _ (List.mem_map_of_mem hs) _ (List.mem_map_of_mem ht) with he | hd
          · exact Or.inl (List.inj_on_of_nodup_map hnd hs ht he)
          · exact Or.inr hd
    · rintro ⟨w, _, hv⟩
      cases hu : undelimit w with
      | none => simp [verify, hu] at hv
      | some pr =>
        obtain ⟨n, s⟩ := pr
        have he := (Cslib.CookLevin.undelimit_eq_some_iff w n s).mp hu
        subst w
        cases hs : undelimitBlocks s with
        | none => simp [verify, firstFrame_delimit, afterFrame_delimit, frameCountEq, hs] at hv
        | some ss =>
          rw [blocks_decode_sound hs] at hv
          obtain ⟨hlen, hn, hvalid, hsub, hnd, hp⟩ :=
            (verify_frames p n cs ss _ hi hcs).mp hv
          rw [hq] at hlen
          have hbound : decodeNat n = 3 * q := by rw [← hn, hlen]
          have hw : WellFormed (q, cs.map elements) := by
            intro s hs'
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs'
            simpa only [hbound] using hvalid a ha
          refine ⟨hw, soundSelection (ts := ss.map elements) hw ?_ (by simpa using hlen) ?_⟩
          · intro t ht
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
            exact List.mem_map_of_mem (hsub ha)
          · apply List.nodup_flatten.mpr
            refine ⟨?_, List.pairwise_map.mpr ?_⟩
            · intro t ht
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
              exact (hvalid a (hsub ha)).2.1
            · exact hnd.imp_of_mem fun ha hb hne => (hp _ ha _ hb).resolve_left hne

end Helpers

/-- **EXACT COVER BY 3-SETS belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem exactCoverBy3Sets_mem_NP :
    exactCoverBy3SetsDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 7 * Polynomial.X + 1, verify, polyVerify, fun x => ?_⟩
  simpa using verifies x

end MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets
