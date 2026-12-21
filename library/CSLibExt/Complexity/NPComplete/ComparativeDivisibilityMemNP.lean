/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ComparativeDivisibilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# COMPARATIVE DIVISIBILITY belongs to NP

A certificate gives a divisor `c`, a number `n`, and for every entry `a` of each sequence its
quotient `q` and remainder `r` by `c` together with a flag: `a = c q + r`, `r < c`, and the flag
is set exactly when `r = 0`, that is, when `c` divides `a`. The verifier checks that every entry
is positive and checks its certificate with one multiplication and one addition
(`Cslib.Complexity.PolynomialEncoding.FrameLoop.polyEncodeMul`,
`Cslib.Complexity.PolynomialEncoding.FrameLoop.polyEncodeAdd`). It then emits one empty frame
for every flagged entry and compares the numbers of frames with `n`: the second sequence has
exactly `n` flagged entries and the first more than `n`. A positive divisor that divides more
entries of the first sequence than of the second divides some entry of the first sequence, so it
is at most that entry, and the certificate has polynomial length.

The verifier's layout and the final proof follow
`MetaMathlibExt.Complexity.NPComplete.CoveringPointsByLines.coveringPointsByLines_mem_NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ComparativeDivisibility

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

-- The certificate of one entry: its quotient and remainder by the divisor, and a flag.
private abbrev Entry := (ℕ × ℕ) × Bool

-- The certificate: the divisor `c` and the number `n` of divisible entries of the second
-- sequence, then the entry certificates of the two sequences.
private abbrev Cert := (ℕ × ℕ) × (List Entry × List Entry)

/-! ### The check on decoded certificates -/

-- The entry `a` is positive and the entry certificate `e` is right for it and the divisor `c`.
private abbrev EntryOk (c a : ℕ) (e : Entry) : Prop :=
  0 < a ∧ a = c * e.1.1 + e.1.2 ∧ e.1.2 < c ∧ (e.2 = true ↔ e.1.2 = 0)

-- The entry certificates `es` are right for the entries `as`, one by one.
private abbrev ListOk (c : ℕ) (as : List ℕ) (es : List Entry) : Prop :=
  as.length = es.length ∧ ∀ p ∈ as.zip es, EntryOk c p.1 p.2

private theorem listOk_mem {c : ℕ} {as : List ℕ} {es : List Entry} (h : ListOk c as es) {a : ℕ}
    (ha : a ∈ as) : ∃ e, EntryOk c a e := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  have hk' : k < es.length := h.1 ▸ hk
  exact ⟨es[k], h.2 (as[k], es[k]) (List.mem_iff_getElem.mpr ⟨k, by simp [hk, hk'], by simp⟩)⟩

private theorem entryOk_flag {c a : ℕ} {e : Entry} (h : EntryOk c a e) :
    e.2 = true ↔ c ∣ a := by
  obtain ⟨-, ha, hr, hf⟩ := h
  rw [hf, ha, Nat.dvd_add_right (Dvd.intro _ rfl)]
  exact ⟨fun h0 => h0 ▸ dvd_zero c, fun hd => Nat.eq_zero_of_dvd_of_lt hd hr⟩

private theorem listOk_countP {c : ℕ} :
    ∀ {as : List ℕ} {es : List Entry}, ListOk c as es →
      es.countP (fun e => e.2) = as.countP (fun a => c ∣ a)
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h.1 (by simp)
  | _ :: _, [], h => absurd h.1 (by simp)
  | a :: as, e :: es, h => by
    have hae : e.2 = true ↔ c ∣ a := entryOk_flag (h.2 (a, e) (by simp))
    have ih := listOk_countP (as := as) (es := es)
      ⟨by simpa using h.1, fun p hp => h.2 p (by simp [hp])⟩
    by_cases hd : c ∣ a
    · have hpos : e.2 = true := hae.mpr hd
      simp [hpos, hd, ih]
    · have hne : e.2 = false := by simpa [hd] using hae
      simp [hne, hd, ih]

-- The check: both lists of entry certificates are right, the second sequence has `n` flagged
-- entries, and the first more than `n`.
private abbrev Check (i : ComparativeDivisibilityInstance) (w : Cert) : Prop :=
  ListOk w.1.1 i.1 w.2.1 ∧ ListOk w.1.1 i.2 w.2.2 ∧
    w.2.2.countP (fun e => e.2) = w.1.2 ∧ w.1.2 < w.2.1.countP (fun e => e.2)

private theorem check_sound {i : ComparativeDivisibilityInstance} {w : Cert} (h : Check i w) :
    WellFormed i ∧ ComparativeDivisibilityFeasible i := by
  obtain ⟨hA, hB, hn, hlt⟩ := h
  refine ⟨⟨fun a ha => (listOk_mem hA ha).choose_spec.1,
    fun b hb => (listOk_mem hB hb).choose_spec.1⟩, w.1.1, ?_, ?_⟩
  · rw [listOk_countP hA] at hlt
    obtain ⟨a, ha, -⟩ := List.countP_pos_iff.mp (Nat.zero_lt_of_lt hlt)
    exact Nat.zero_lt_of_lt (listOk_mem hA ha).choose_spec.2.2.1
  · rw [← listOk_countP hA, ← listOk_countP hB, hn]
    exact hlt

-- The certificate of an entry for a positive divisor.
private def entryOf (c a : ℕ) : Entry := ((a / c, a % c), decide (a % c = 0))

private theorem listOk_map {c : ℕ} (hc : 0 < c) :
    ∀ as : List ℕ, (∀ a ∈ as, 0 < a) → ListOk c as (as.map (entryOf c))
  | [], _ => ⟨rfl, by simp⟩
  | a :: as, hpos => by
    obtain ⟨hl, hz⟩ := listOk_map hc as fun b hb => hpos b (List.mem_cons_of_mem a hb)
    refine ⟨by simp, fun p hp => ?_⟩
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hpos _ List.mem_cons_self, (Nat.div_add_mod _ c).symm, Nat.mod_lt _ hc,
        by simp [entryOf]⟩
    · exact hz p hp

-- A feasible instance passes the certificate of a divisor `c`, which is at most an entry of
-- the first sequence.
private theorem check_of_feasible {i : ComparativeDivisibilityInstance} (hw : WellFormed i)
    (hf : ComparativeDivisibilityFeasible i) :
    ∃ c, 0 < c ∧ (∃ a ∈ i.1, c ≤ a) ∧
      Check i ((c, i.2.countP (fun b => c ∣ b)), (i.1.map (entryOf c), i.2.map (entryOf c))) := by
  obtain ⟨c, hc, hlt⟩ := hf
  refine ⟨c, hc, ?_, listOk_map hc _ hw.1, listOk_map hc _ hw.2,
    listOk_countP (listOk_map hc _ hw.2), ?_⟩
  · obtain ⟨a, ha, hd⟩ := List.countP_pos_iff.mp (Nat.zero_lt_of_lt hlt)
    exact ⟨a, ha, Nat.le_of_dvd (hw.1 a ha) (by simpa using hd)⟩
  · rw [listOk_countP (listOk_map hc _ hw.1)]
    exact hlt

/-! ### The check on raw bit strings -/

-- The entry certificate `e` for the entry `a` and the divisor `c`, read on raw bit strings.
private def entryOk (c a e : List Bool) : Bool :=
  !a.isEmpty && decide (decodeNat a = decodeNat c * decodeNat (firstFrame (firstFrame e)) +
      decodeNat (afterFrame (firstFrame e))) &&
    decide (decodeNat (afterFrame (firstFrame e)) < decodeNat c) &&
    ((afterFrame e).headD false == (afterFrame (firstFrame e)).isEmpty)

-- One empty frame for every entry certificate whose flag, the last bit of its frame, is set.
-- Adapted from the private `trueMarks` of `MaxTwoSatMemNP.lean`.
private def flagFrames : List Bool → List Bool :=
  blocks [] (fun _ => []) (fun o => if o = some true then delimit [] else [])

-- The check on a raw instance `x` and a raw certificate `w`: the divisor `c` and the number `n`
-- form the first frame of `w`, and the entry certificates of the two sequences follow it.
private def verify (q : List Bool × List Bool) : Bool :=
  let c := firstFrame (firstFrame q.2)
  let n := afterFrame (firstFrame q.2)
  let ra := firstFrame (afterFrame q.2)
  let rb := afterFrame (afterFrame q.2)
  (bitDecode (α := ComparativeDivisibilityInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && all2 entryOk c (firstFrame q.1) ra &&
    all2 entryOk c (afterFrame q.1) rb && frameCountEq n (flagFrames rb) &&
    frameLt n (flagFrames ra)

private theorem entryOk_decode {c a e : List Bool} {cv av : ℕ} {ev : Entry}
    (hc : bitDecode (α := ℕ) c = some cv) (ha : bitDecode (α := ℕ) a = some av)
    (he : bitDecode e = some ev) : entryOk c a e = decide (EntryOk cv av ev) := by
  obtain ⟨hqr, hf⟩ := decode_pair_fields he
  obtain ⟨hq, hr⟩ := decode_pair_fields hqr
  change some (decodeNat _) = some ev.1.1 at hq
  change some (decodeNat _) = some ev.1.2 at hr
  change some (decodeNat c) = some cv at hc
  change some (decodeNat a) = some av at ha
  have hz : (afterFrame (firstFrame e)).isEmpty = decide (ev.1.2 = 0) := by
    rw [← Option.some.inj hr]
    cases h : afterFrame (firstFrame e) <;> simp [decodeNat_eq_zero_iff]
  have hy : a.isEmpty = decide (av = 0) := by
    rw [← Option.some.inj ha]
    cases h : a <;> simp [decodeNat_eq_zero_iff]
  rw [entryOk, hy, Option.some.inj hq, Option.some.inj hr, Option.some.inj hc, Option.some.inj ha,
    bool_eq_of_decode hf, hz]
  obtain ⟨⟨q, r⟩, f⟩ := ev
  cases f <;> by_cases h0 : r = 0 <;> by_cases h1 : av = 0 <;> simp [h0, h1, Nat.pos_iff_ne_zero]

private theorem flagFrames_decode {r : List Bool} {es : List Entry} (h : bitDecode r = some es) :
    flagFrames r = bitEncode (List.replicate (es.countP fun e => e.2) (0 : ℕ)) := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some es at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hb hm
  induction hf with
  | nil => simp [flagFrames]; rfl
  | @cons b e bs es hbe _ ih =>
    obtain ⟨p, f, rfl, -, hf⟩ := decoded_pair_parts (a := e.1) (b := e.2) hbe
    rw [bool_eq_of_decode hf]
    simp only [List.map_cons, List.flatten_cons]
    rw [flagFrames, blocks_frame, ← flagFrames, ih]
    have h0 : (delimit p).flatMap (fun _ => ([] : List Bool)) = [] :=
      List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
    obtain ⟨u, _ | _⟩ := e
    · simp
    · simp only [List.getLast?_append, List.getLast?_singleton, List.flatMap_append, h0]
      simp [List.replicate_succ]
      rfl

private theorem verify_decode {x w : List Bool} {i : ComparativeDivisibilityInstance} {v : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some v) :
    verify (x, w) = true ↔ Check i v := by
  obtain ⟨hA, hB⟩ := decode_pair_fields hx
  obtain ⟨hcn, hR⟩ := decode_pair_fields hw
  obtain ⟨hc, hn⟩ := decode_pair_fields hcn
  obtain ⟨hRA, hRB⟩ := decode_pair_fields hR
  have hall {xs ys : List Bool} {as : List ℕ} {es : List Entry} (ha : bitDecode xs = some as)
      (he : bitDecode ys = some es) :
      all2 entryOk (firstFrame (firstFrame w)) xs ys = true ↔ ListOk v.1.1 as es := by
    rw [all2_decode ha he fun _ _ _ _ hav hev => entryOk_decode hc hav hev]
    simp [List.all_eq_true, EntryOk]
  have hcount {ys : List Bool} {es : List Entry} (he : bitDecode ys = some es) :
      bitDecode (α := List ℕ) (flagFrames ys) =
        some (List.replicate (es.countP fun e => e.2) 0) := by
    rw [flagFrames_decode he, bitDecode_bitEncode]
  change some (decodeNat _) = some v.1.2 at hn
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true, hall hA hRA,
    hall hB hRB, frameCountEq_decode (hcount hRB), frameLt_decode (hcount hRA),
    Option.some.inj hn, List.length_replicate, decide_eq_true_eq, Check, and_assoc]

/-! ### The verifier is polynomial-time -/

private theorem polyEntryOk : IsPolyTime fun s =>
    entryOk (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hc := polyFirstFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have he := polyAfterFrame.comp polyAfterFrame
  have hq := (he.comp polyFirstFrame).comp polyFirstFrame
  have hr := (he.comp polyFirstFrame).comp polyAfterFrame
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (ha.comp polyIsEmpty)) (polyNatEq ha (polyEncodeAdd (polyEncodeMul hc hq) hr)))
    (polyNatLt hr hc)) (combine (fun x y => x == y) (polyHead (he.comp polyAfterFrame))
      (hr.comp polyIsEmpty))
  simpa [entryOk, Function.comp_def, decode_encodeNat] using h

private theorem polyVerify : IsPolyTime verify := by
  have pairs := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have entries := polyDecodable_list (polyDecodable_prod pairs polyDecodable_bool)
  have numbers := polyDecodable_list polyDecodable_nat
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  -- The instance and the certificate, read back from the encoded pair.
  have inst := polyFirstFrame.comp hu
  have cert := polyAfterFrame.comp hu
  have head := cert.comp polyFirstFrame
  have tail := cert.comp polyAfterFrame
  have divisor := head.comp polyFirstFrame
  have count := head.comp polyAfterFrame
  have ra := tail.comp polyFirstFrame
  have rb := tail.comp polyAfterFrame
  have flags : IsPolyTime flagFrames := polyBlocks _ _ _
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyDecodable_prod numbers numbers _ inst)
      (polyDecodable_prod pairs (polyDecodable_prod entries entries) _ cert))
      (polyAll2 polyEntryOk divisor (inst.comp polyFirstFrame) ra))
      (polyAll2 polyEntryOk divisor (inst.comp polyAfterFrame) rb))
    (polyFrameCountEq count (rb.comp flags))) (polyFrameLt count (ra.comp flags))
  refine polyFromRaw h fun p => ?_
  rw [show bitEncode p = delimit (bitEncode p.1) ++ bitEncode p.2 from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-! ### Bounding the certificate -/

private theorem sum_size_le {s : List Bool} {as : List ℕ} (h : bitDecode s = some as) :
    (as.map fun a => 12 * a.size + 9).sum ≤ 33 * s.length := by
  -- Normalizing a decoded number adds at most one bit.
  have hsize (b : List Bool) (a : ℕ) (hb : bitDecode b = some a) : a.size - 1 ≤ b.length := by
    obtain rfl : decodeNat b = a := Option.some.inj hb
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le b
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat] at this
    omega
  have h₁ := sum_le_of_decode (fun a => a.size - 1) hsize h
  have h₂ := decoded_list_length_le h
  have key (l : List ℕ) : (l.map fun a => 12 * a.size + 9).sum ≤
      12 * (l.map fun a => a.size - 1).sum + 21 * l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have := key as
  omega

private theorem length_entries_le (c : ℕ) (as : List ℕ) :
    (bitEncode (as.map (entryOf c))).length ≤ (as.map fun a => 12 * a.size + 9).sum := by
  induction as with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have hq : (a / c).size ≤ a.size := Nat.size_le_size (Nat.div_le_self a c)
    have hr : (a % c).size ≤ a.size := Nat.size_le_size (Nat.mod_le a c)
    change (delimit (delimit (delimit (bitEncode (a / c)) ++ bitEncode (a % c)) ++
      [decide (a % c = 0)]) ++ bitEncode (as.map (entryOf c))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_singleton, List.map_cons, List.sum_cons]
    omega

private theorem certificate_length {x : List Bool} {i : ComparativeDivisibilityInstance} {c : ℕ}
    (hx : bitDecode x = some i) (hc : ∃ a ∈ i.1, c ≤ a) :
    (bitEncode (((c, i.2.countP (fun b => c ∣ b)), (i.1.map (entryOf c), i.2.map (entryOf c))) :
      Cert)).length ≤ 100 * x.length + 4 := by
  obtain ⟨hA, hB⟩ := decode_pair_fields hx
  obtain ⟨a, ha, hca⟩ := hc
  have sA := sum_size_le hA
  have sB := sum_size_le hB
  have eA := length_entries_le c i.1
  have eB := length_entries_le c i.2
  have hsa : 12 * a.size + 9 ≤ (i.1.map fun a => 12 * a.size + 9).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem ha)
  have hcs : c.size ≤ a.size := Nat.size_le_size hca
  have hn : (i.2.countP fun b => c ∣ b).size ≤ i.2.length :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans List.countP_le_length
  have hl := decoded_list_length_le hB
  have hf := length_frames x
  change (delimit (bitEncode (c, i.2.countP (fun b => c ∣ b))) ++
    (delimit (bitEncode (i.1.map (entryOf c))) ++ bitEncode (i.2.map (entryOf c)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
  omega

/-- **COMPARATIVE DIVISIBILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem comparativeDivisibility_mem_NP :
    comparativeDivisibilityDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * Polynomial.X + Polynomial.C 4, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ComparativeDivisibilityInstance) x with
  | none => simp [comparativeDivisibilityDec, hx, verify]
  | some i =>
    simp only [comparativeDivisibilityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, -, ha, hch⟩ := check_of_feasible hw hf
      exact ⟨bitEncode _, by simpa using certificate_length hx ha,
        (verify_decode hx (bitDecode_bitEncode _)).mpr hch⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some v => exact check_sound ((verify_decode hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.ComparativeDivisibility
