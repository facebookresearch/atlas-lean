/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceWeightedCompletionDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Ring

/-!
# SINGLE-MACHINE WEIGHTED COMPLETION WITH PRECEDENCE belongs to NP

`precedenceWeightedCompletion_mem_NP` uses a schedule with binary arithmetic traces as its
certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion

section Helpers

open BitstringEncoding ComplexityTheory Computability Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding (decoded_list_length_le)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

private abbrev pack (a b : Bits) : Bits := delimit a ++ b

private abbrev frames (xs : List Bits) : Bits := (xs.map delimit).flatten

private theorem frames_append (xs ys : List Bits) : frames (xs ++ ys) = frames xs ++ frames ys := by
  simp only [frames, List.map_append, List.flatten_append]

private theorem sumCheck (a b c d : Bits) :
    Karp.SSVerify.ssCheck
      (pack (Cslib.Complexity.FramedCNF.normalizeNat d)
        (pack (Cslib.Complexity.FramedCNF.normalizeNat a)
          (pack (Cslib.Complexity.FramedCNF.normalizeNat b)
            (pack (Cslib.Complexity.FramedCNF.normalizeNat c) [])))) [true, true, true] =
      decide (decodeNat a + decodeNat b + decodeNat c = decodeNat d) := by
  apply Bool.eq_iff_iff.mpr
  simpa [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, Karp.encodeSS,
    Karp.SSVerify.pick, Nat.add_assoc] using
    (Karp.SSVerify.ssCheck_encode [decodeNat a, decodeNat b, decodeNat c] (decodeNat d)
      [true, true, true])

private theorem polyAdd3 {a b c d : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime fun x => decide (decodeNat (a x) + decodeNat (b x) + decodeNat (c x) =
      decodeNat (d x)) := by
  have norm := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have h := (polyPair (polyPack (hd.comp norm) (polyPack (ha.comp norm)
    (polyPack (hb.comp norm) (polyPack (hc.comp norm) (polyConst [])))))
    (polyConst [true, true, true])).comp Karp.isPolyTime_ssCheck
  simpa only [Function.comp_def, sumCheck] using h

private def checkChain (P : Bits → Bits → Bits → Bool) (c a rows b : Bits) : Bool :=
  all2 P c (pack a rows) (rows ++ delimit b)

private theorem polyChain {P : Bits → Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)))
    {c a rows b : Bits → Bits} (hc : IsPolyTime c) (ha : IsPolyTime a)
    (hr : IsPolyTime rows) (hb : IsPolyTime b) :
    IsPolyTime fun s => checkChain P (c s) (a s) (rows s) (b s) :=
  polyAll2 hP hc (polyPack ha hr) (polyAppend hr (hb.comp polyDelimit))

private def Chain (P : Bits → Bits → Prop) : Bits → List Bits → Bits → Prop
  | a, [], b => P a b
  | a, r :: rs, b => P a r ∧ Chain P r rs b

private theorem checkChain_frames {P : Bits → Bits → Bits → Bool} (c a b : Bits)
    (rs : List Bits) :
    checkChain P c a (frames rs) b = true ↔ Chain (fun p q => P c p q = true) a rs b := by
  have aux (p : Bits) (qs : List Bits) :
      ((p :: qs).zip (qs ++ [b])).all (fun z => P c z.1 z.2) = true ↔
        Chain (fun r s => P c r s = true) p qs b := by
    induction qs generalizing p with
    | nil => simp [Chain]
    | cons q qs ih => simp [Chain, ih]
  unfold checkChain
  have hcons : pack a (frames rs) = frames (a :: rs) := by
    simp only [frames, List.map_cons, List.flatten_cons]
  have hsingle : delimit b = frames [b] := by
    simp only [frames, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil]
  rw [hcons, hsingle, ← frames_append, all2_frames]
  simpa using aux a rs

private theorem checkChain_parse {P : Bits → Bits → Bits → Bool} {c a rows b : Bits}
    (h : checkChain P c a rows b = true) : ∃ rs, rows = frames rs := by
  unfold checkChain all2 at h
  cases he : undelimitBlocks (pack a rows) with
  | none => simp [he] at h
  | some xs =>
    cases xs with
    | nil =>
      have hz := PolynomialEncoding.blocks_decode_sound he
      have hd : delimit a = [] := (List.append_eq_nil_iff.mp hz).1
      have hl := congrArg List.length hd
      simp only [length_delimit, List.length_nil] at hl
      omega
    | cons x xs =>
      have hz := PolynomialEncoding.blocks_decode_sound he
      change pack a rows = pack x (frames xs) at hz
      have := congrArg afterFrame hz
      exact ⟨xs, by simpa [afterFrame_delimit] using this⟩

private def mulStep (t a b : Bits) : Bool :=
  let n := firstFrame a
  let m := firstFrame b
  let p := afterFrame a
  let q := afterFrame b
  (decide (decodeNat m + decodeNat m + 0 = decodeNat n) &&
    decide (decodeNat q + decodeNat q + 0 = decodeNat p)) ||
  (decide (decodeNat m + decodeNat m + 1 = decodeNat n) &&
    decide (decodeNat q + decodeNat q + decodeNat t = decodeNat p))

private theorem polyMulStep :
    IsPolyTime fun s => mulStep (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := hA.comp hF
  have hb := hA.comp hA
  have hn := ha.comp hF
  have hm := hb.comp hF
  have hp := ha.comp hA
  have hq := hb.comp hA
  have hz : decodeNat [] = 0 := rfl
  have ho : decodeNat [true] = 1 := rfl
  simpa only [mulStep, hz, ho, Function.comp_def] using combine Bool.or
    (combine Bool.and (polyAdd3 hm hm (polyConst []) hn) (polyAdd3 hq hq (polyConst []) hp))
    (combine Bool.and (polyAdd3 hm hm (polyConst [true]) hn) (polyAdd3 hq hq hF hp))

private def checkMul (t n p rows : Bits) : Bool :=
  checkChain mulStep t (pack n p) rows []

private theorem polyMul {t n p rows : Bits → Bits} (ht : IsPolyTime t) (hn : IsPolyTime n)
    (hp : IsPolyTime p) (hr : IsPolyTime rows) :
    IsPolyTime fun s => checkMul (t s) (n s) (p s) (rows s) :=
  polyChain polyMulStep ht (polyPack hn hp) hr (polyConst [])

private theorem mulChain_sound (t : Bits) {a : Bits} {rs : List Bits}
    (h : Chain (fun p q => mulStep t p q = true) a rs []) :
    decodeNat (afterFrame a) = decodeNat (firstFrame a) * decodeNat t := by
  induction rs generalizing a with
  | nil =>
    have he : decodeNat (afterFrame ([] : Bits)) = decodeNat (firstFrame ([] : Bits)) *
        decodeNat t := by change 0 = 0 * decodeNat t; simp
    change mulStep t a [] = true at h
    simp only [mulStep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h <;> rw [← h.1, ← h.2, he] <;> ring
  | cons r rs ih =>
    obtain ⟨h, hr⟩ := h
    simp only [mulStep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h <;> rw [← h.1, ← h.2, ih hr] <;> ring

private theorem checkMul_sound {t n p rows : Bits} (h : checkMul t n p rows = true) :
    decodeNat p = decodeNat n * decodeNat t := by
  obtain ⟨rs, rfl⟩ := checkChain_parse h
  exact (by simpa [firstFrame_delimit, afterFrame_delimit] using
    mulChain_sound t ((checkChain_frames _ _ _ _).mp h))

private abbrev enc := encodeNat

private def mulRows (t : ℕ) : ℕ → ℕ → List Bits
  | 0, _ => []
  | fuel + 1, n =>
    if n = 0 then [] else
      let m := n / 2
      pack (enc m) (enc (m * t)) :: mulRows t fuel m

private theorem mulRows_chain (t n fuel : ℕ) (hn : n < 2 ^ fuel) (raw : Bits)
    (ht : decodeNat raw = t) :
    Chain (fun p q => mulStep raw p q = true)
      (pack (enc n) (enc (n * t))) (mulRows t fuel n) [] := by
  have zero : mulStep raw (pack (enc 0) (enc (0 * t))) [] = true := by
    simp only [mulStep, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, Nat.zero_mul]
    rfl
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    exact zero
  | succ fuel ih =>
    by_cases hz : n = 0
    · subst n
      simpa [mulRows, Chain] using zero
    · rw [mulRows, ite_eq_right hz]
      refine ⟨?_, ih (n / 2) (by rw [pow_succ] at hn; omega)⟩
      simp only [mulStep, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, ht,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      have he : n / 2 + n / 2 + n % 2 = n := by omega
      rcases show n % 2 = 0 ∨ n % 2 = 1 by omega with h | h
      · rw [h] at he
        refine Or.inl ⟨he, ?_⟩
        calc n / 2 * t + n / 2 * t + 0 = (n / 2 + n / 2 + 0) * t := by ring
          _ = n * t := by rw [he]
      · rw [h] at he
        refine Or.inr ⟨he, ?_⟩
        calc n / 2 * t + n / 2 * t + t = (n / 2 + n / 2 + 1) * t := by ring
          _ = n * t := by rw [he]

private theorem checkMul_complete (t n : Bits) :
    checkMul t n (enc (decodeNat n * decodeNat t))
      (frames (mulRows (decodeNat t) (decodeNat n).size (decodeNat n))) = true := by
  apply (checkChain_frames _ _ _ _).mpr
  have h := mulRows_chain (decodeNat t) (decodeNat n) (decodeNat n).size
    (Nat.lt_size_self _) t rfl
  have step (r : Bits) :
      mulStep t (pack (enc (decodeNat n)) (enc (decodeNat n * decodeNat t))) r =
        mulStep t (pack n (enc (decodeNat n * decodeNat t))) r := by
    simp [mulStep, firstFrame_delimit, afterFrame_delimit, decode_encodeNat]
  cases he : mulRows (decodeNat t) (decodeNat n).size (decodeNat n) with
  | nil =>
    rw [he] at h
    change mulStep t (pack n _) [] = true
    rw [← step []]
    exact h
  | cons r rs =>
    rw [he] at h
    refine ⟨?_, h.2⟩
    change mulStep t (pack n _) r = true
    rw [← step r]
    exact h.1

private abbrev jobBits (x : Bits) : Bits := firstFrame x
private abbrev edgeBits (x : Bits) : Bits := firstFrame (afterFrame x)
private abbrev boundBits (x : Bits) : Bits := afterFrame (afterFrame x)

private abbrev jobIndex (r : Bits) : Bits := firstFrame r
private abbrev position (r : Bits) : Bits := firstFrame (afterFrame r)
private abbrev elapsed (r : Bits) : Bits := firstFrame (afterFrame (afterFrame r))
private abbrev score (r : Bits) : Bits := firstFrame (afterFrame (afterFrame (afterFrame r)))
private abbrev arithmetic (r : Bits) : Bits := afterFrame (afterFrame (afterFrame (afterFrame r)))

private def rank (ranks j : Bits) : ℕ := decodeNat (frameAt j ranks)

private theorem rank_congr (ranks : Bits) {a b : Bits} (h : decodeNat a = decodeNat b) :
    rank ranks a = rank ranks b := by
  simp [rank, frameAt, h]

private def edgeCheck (c e : Bits) : Bool :=
  let jobs := jobBits (firstFrame c)
  let ranks := afterFrame c
  frameLt (firstFrame e) jobs && frameLt (afterFrame e) jobs &&
    decide (rank ranks (firstFrame e) < rank ranks (afterFrame e))

private theorem polyEdgeCheck : IsPolyTime fun s => edgeCheck (firstFrame s) (afterFrame s) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hj := (hf.comp hf).comp hf
  have hr := hf.comp ha
  have hl := ha.comp hf
  have hu := ha.comp ha
  exact combine Bool.and (combine Bool.and (polyFrameLt hl hj) (polyFrameLt hu hj))
    (polyNatLt (polyFrameAt hl hr) (polyFrameAt hu hr))

private def scheduleStep (c p r : Bits) : Bool :=
  let jobs := jobBits (firstFrame c)
  let ranks := afterFrame c
  if r.isEmpty then
    frameCountEq (position p) jobs &&
      !decide (decodeNat (boundBits (firstFrame c)) < decodeNat (score p))
  else
    let j := jobIndex r
    let job := frameAt j jobs
    let product := firstFrame (arithmetic r)
    frameLt j jobs &&
      decide (decodeNat (position p) + 1 + 0 = decodeNat (position r)) &&
      decide (rank ranks j = decodeNat (position r)) &&
      decide (decodeNat (elapsed p) + decodeNat (firstFrame job) + 0 = decodeNat (elapsed r)) &&
      checkMul (elapsed r) (afterFrame job) product (afterFrame (arithmetic r)) &&
      decide (decodeNat (score p) + decodeNat product + 0 = decodeNat (score r))

private theorem polyScheduleStep :
    IsPolyTime fun s => scheduleStep (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hp := ha.comp hf
  have hr := ha.comp ha
  have hx := hf.comp hf
  have hjobs := hx.comp hf
  have hranks := hf.comp ha
  have hbound := hx.comp (ha.comp ha)
  have hpos := ha.comp hf
  have htime := (ha.comp ha).comp hf
  have hscore := (ha.comp (ha.comp ha)).comp hf
  have hrest := (ha.comp ha).comp (ha.comp ha)
  have hj := hr.comp hf
  have hjob := polyFrameAt hj hjobs
  have hproduct := (hr.comp hrest).comp hf
  have hzero : decodeNat [] = 0 := rfl
  have hone : decodeNat [true] = 1 := rfl
  have h := polyIteB (hr.comp polyIsEmpty)
      (combine Bool.and (polyFrameCountEq (hp.comp hpos) hjobs)
        (polyNotB (polyNatLt hbound (hp.comp hscore))))
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and
              (combine Bool.and (polyFrameLt hj hjobs)
                (polyAdd3 (hp.comp hpos) (polyConst [true]) (polyConst []) (hr.comp hpos)))
              (polyNatEq (polyFrameAt hj hranks) (hr.comp hpos)))
            (polyAdd3 (hp.comp htime) (hjob.comp hf) (polyConst []) (hr.comp htime)))
          (polyMul (hr.comp htime) (hjob.comp ha) hproduct ((hr.comp hrest).comp ha)))
        (polyAdd3 (hp.comp hscore) hproduct (polyConst []) (hr.comp hscore)))
  convert h using 2 with s
  simp only [scheduleStep, rank, jobBits, boundBits, position, jobIndex, elapsed, score,
    arithmetic, hzero, hone, Function.comp_def]
  congr

private def verifyRaw (x w : Bits) : Bool :=
  let c := pack x (firstFrame w)
  (bitDecode (α := PrecedenceWeightedCompletionInstance) x).isSome &&
    allF edgeCheck c (edgeBits x) &&
    allF (fun _ r => !r.isEmpty) [] (afterFrame w) &&
    checkChain scheduleStep c [] (afterFrame w) []

private theorem polyVerify : IsPolyTime fun q : Bits × Bits => verifyRaw q.1 q.2 := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hc := polyPack hf (ha.comp hf)
  have hw := ha.comp ha
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hi := polyDecodable_prod (polyDecodable_list hp)
    (polyDecodable_prod (polyDecodable_list hp) hn)
  have h : IsPolyTime fun s => verifyRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine Bool.and (combine Bool.and (hi _ hf)
        (polyAllF polyEdgeCheck hc (hf.comp (ha.comp hf))))
        (polyAllF (polyNotB (ha.comp polyIsEmpty)) (polyConst []) hw))
      (polyChain polyScheduleStep hc (polyConst []) hw (polyConst []))
  let step (_ : Unit) (b : Bool) := ((), delimit [b])
  have hs : ∀ x : Bits, scan step (fun _ => []) () x = bitEncode x := by
    intro x
    induction x with
    | nil => rfl
    | cons b x ih =>
      change delimit [b] ++ scan step (fun _ => []) () x = delimit [b] ++ bitEncode x
      rw [ih]
  have hpack : IsPolyTime (fun q : Bits × Bits => pack q.1 q.2) := by
    apply polyEncoded (f := fun s => scan step (fun _ => []) ()
      (pack (unframeBits (firstFrame s)) (unframeBits (afterFrame s))))
    · exact (polyPack (hf.comp (polyBlocks _ _ _)) (ha.comp (polyBlocks _ _ _))).comp
        (polyScan step _ ())
    · rintro ⟨x, w⟩
      change scan step _ () (pack (unframeBits (firstFrame (pack (bitEncode x) (bitEncode w))))
        (unframeBits (afterFrame (pack (bitEncode x) (bitEncode w))))) = _
      rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode, hs]
  simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using hpack.comp h

private theorem decodedNat (s : Bits) : bitDecode (α := ℕ) s = some (decodeNat s) := rfl

private theorem decodedInstance (x : Bits) (i : PrecedenceWeightedCompletionInstance)
    (h : bitDecode x = some i) :
    bitDecode (α := List (ℕ × ℕ)) (jobBits x) = some i.1 ∧
    bitDecode (α := List (ℕ × ℕ)) (edgeBits x) = some i.2.1 ∧
    decodeNat (boundBits x) = i.2.2 := by
  obtain ⟨hj, hr⟩ := decode_pair_fields h
  obtain ⟨he, hb⟩ := decode_pair_fields hr
  exact ⟨hj, he, Option.some.inj ((decodedNat _).symm.trans hb)⟩

private theorem decodedJob {jobs j : Bits} {js : List (ℕ × ℕ)} (h : bitDecode jobs = some js)
    (hj : decodeNat j < js.length) :
    decodeNat (firstFrame (frameAt j jobs)) = (js.getD (decodeNat j) (0, 0)).1 ∧
    decodeNat (afterFrame (frameAt j jobs)) = (js.getD (decodeNat j) (0, 0)).2 := by
  obtain ⟨hp, hw⟩ := decode_pair_fields (frameAt_decode h hj)
  rw [List.getD_eq_getElem _ _ hj]
  exact ⟨Option.some.inj ((decodedNat _).symm.trans hp),
    Option.some.inj ((decodedNat _).symm.trans hw)⟩

private theorem edgeCheck_decode {x ranks : Bits} {i : PrecedenceWeightedCompletionInstance}
    (hx : bitDecode x = some i) :
    allF edgeCheck (pack x ranks) (edgeBits x) = true ↔
    ∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length ∧
      rank ranks (enc e.1) < rank ranks (enc e.2) := by
  obtain ⟨hj, he, _⟩ := decodedInstance x i hx
  rw [allF_decode (Q := fun e => decide (e.1 < i.1.length ∧ e.2 < i.1.length ∧
    rank ranks (enc e.1) < rank ranks (enc e.2))) he]
  · simp
  · intro b e hb
    obtain ⟨hl, hr⟩ := decode_pair_fields hb
    have h₁ := Option.some.inj ((decodedNat _).symm.trans hl)
    have h₂ := Option.some.inj ((decodedNat _).symm.trans hr)
    simp only [edgeCheck, firstFrame_delimit, afterFrame_delimit, frameLt_decode hj]
    rw [rank_congr ranks (show decodeNat (firstFrame b) = decodeNat (enc e.1) by simp [h₁]),
      rank_congr ranks (show decodeNat (afterFrame b) = decodeNat (enc e.2) by simp [h₂]), h₁, h₂]
    apply Bool.eq_iff_iff.mpr
    simp [and_assoc]

private abbrev state (p : Bits) : ℕ × ℕ := (decodeNat (elapsed p), decodeNat (score p))
private abbrev pos (p : Bits) : ℕ := decodeNat (position p)
private abbrev index (p : Bits) : ℕ := decodeNat (jobIndex p)

private theorem nil_step {x ranks p : Bits} {i : PrecedenceWeightedCompletionInstance}
    (hx : bitDecode x = some i) :
    scheduleStep (pack x ranks) p [] = true ↔ pos p = i.1.length ∧ (state p).2 ≤ i.2.2 := by
  obtain ⟨hj, _, hb⟩ := decodedInstance x i hx
  have hpos : i.1.length = decodeNat (position p) ↔ pos p = i.1.length := eq_comm
  simp [scheduleStep, frameCountEq_decode hj, hb, hpos]

private theorem row_step {x ranks p r : Bits} {i : PrecedenceWeightedCompletionInstance}
    (hx : bitDecode x = some i) (hr : r ≠ []) :
    scheduleStep (pack x ranks) p r = true ↔
      index r < i.1.length ∧ pos r = pos p + 1 ∧ rank ranks (enc (index r)) = pos r ∧
      checkMul (elapsed r) (afterFrame (frameAt (jobIndex r) (jobBits x)))
        (firstFrame (arithmetic r)) (afterFrame (arithmetic r)) = true ∧
      (state r).1 = (state p).1 + (i.1.getD (index r) (0, 0)).1 ∧
      (state r).2 = (state p).2 + decodeNat (firstFrame (arithmetic r)) := by
  obtain ⟨hj, _, _⟩ := decodedInstance x i hx
  have hrc : r.isEmpty = false := by cases r <;> simp_all
  have hrank := rank_congr ranks (show decodeNat (jobIndex r) = decodeNat (enc (index r)) by
    rw [decode_encodeNat])
  simp only [scheduleStep, firstFrame_delimit, afterFrame_delimit, hrc, Bool.false_eq_true,
    ↓reduceIte, frameLt_decode hj, Bool.and_eq_true, decide_eq_true_eq, Nat.add_zero, hrank]
  by_cases h : index r < i.1.length
  · have hh := (decodedJob hj h).1
    simp only [h, true_and, hh]
    constructor
    · rintro ⟨⟨⟨⟨hp, hk⟩, ht⟩, hm⟩, hs⟩
      exact ⟨hp.symm, hk, hm, ht.symm, hs.symm⟩
    · rintro ⟨hp, hk, hm, ht, hs⟩
      exact ⟨⟨⟨⟨hp.symm, hk⟩, ht.symm⟩, hm⟩, hs.symm⟩
  · simp [h]

private theorem scheduleChain_sound {x ranks p : Bits} {i : PrecedenceWeightedCompletionInstance}
    (hx : bitDecode x = some i) {rs : List Bits} (hne : ∀ r ∈ rs, r ≠ [])
    (h : Chain (fun p r => scheduleStep (pack x ranks) p r = true) p rs []) :
    let order := rs.map index
    pos p + order.length = i.1.length ∧
    ((order.foldl (WeightedCompletionStep i.1) (state p)).2 ≤ i.2.2) ∧
    (∀ j ∈ order, j < i.1.length) ∧
    ∀ k (hk : k < order.length), rank ranks (enc order[k]) = pos p + k + 1 := by
  induction rs generalizing p with
  | nil =>
    obtain ⟨hl, hb⟩ := (nil_step hx).mp h
    simpa using ⟨hl, hb⟩
  | cons r rs ih =>
    have hr := hne r (by simp)
    obtain ⟨hj, hp, hk, hm, ht, hs⟩ := (row_step hx hr).mp h.1
    have hmul := checkMul_sound hm
    have hweight := (decodedJob (decodedInstance x i hx).1 hj).2
    rw [hweight] at hmul
    have hstate : state r = WeightedCompletionStep i.1 (state p) (index r) := by
      apply Prod.ext
      · exact ht
      · change decodeNat (elapsed r) = (state p).1 + (i.1.getD (index r) (0, 0)).1 at ht
        rw [hs, hmul, ht]
        rfl
    obtain ⟨hlen, hb, hall, hrank⟩ := ih (fun y hy => hne y (List.mem_cons_of_mem _ hy)) h.2
    simp only [List.map_cons, List.length_cons, List.foldl_cons]
    refine ⟨by omega, by rwa [← hstate], ?_, ?_⟩
    · intro j hj'
      rcases List.mem_cons.mp hj' with rfl | hj'
      · exact hj
      · exact hall j hj'
    · intro k hk'
      cases k with
      | zero => simpa [hp] using hk
      | succ k =>
        have hkr := hrank k (by omega)
        simpa [hp, Nat.add_assoc, Nat.add_comm 1 k] using hkr

private theorem empty_state : state ([] : Bits) = (0, 0) := rfl

private theorem empty_position : pos ([] : Bits) = 0 := rfl

private theorem verify_sound {x w : Bits} (h : verifyRaw x w = true) :
    precedenceWeightedCompletionDec x = true := by
  cases hx : bitDecode (α := PrecedenceWeightedCompletionInstance) x with
  | none => simp [verifyRaw, hx] at h
  | some i =>
    simp only [verifyRaw, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at h
    obtain ⟨⟨he, hn⟩, hc⟩ := h
    obtain ⟨rs, hrs⟩ := checkChain_parse hc
    rw [hrs] at hn hc
    have hne : ∀ r ∈ rs, r ≠ [] := by
      simpa [allF, undelimitBlocks_flatten_delimit, List.all_eq_true] using hn
    obtain ⟨hlen, hb, hi, hr⟩ := scheduleChain_sound hx hne
      ((checkChain_frames _ _ _ _).mp hc)
    simp only [empty_position, Nat.zero_add] at hlen hr
    rw [empty_state] at hb
    let order := rs.map index
    have nd : order.Nodup := by
      apply List.nodup_iff_injective_getElem.mpr
      intro j k heq
      have h₁ := hr j.val j.isLt
      have h₂ := hr k.val k.isLt
      change order[j.val] = order[k.val] at heq
      rw [heq, h₂] at h₁
      exact Fin.ext (by omega)
    have hp : order.Perm (List.range i.1.length) :=
      (nd.subperm (fun j hj => List.mem_range.mpr (hi j hj))).perm_of_length_le
        (by simpa only [List.length_range] using hlen.ge)
    have hrank (a : ℕ) (ha : a < i.1.length) :
        rank (firstFrame w) (enc a) = order.idxOf a + 1 := by
      have hlt := List.idxOf_lt_length_of_mem (hp.mem_iff.mpr (List.mem_range.mpr ha))
      have hk := hr (order.idxOf a) hlt
      rwa [List.getElem_idxOf hlt] at hk
    have hem := (edgeCheck_decode hx).mp he
    simp only [precedenceWeightedCompletionDec, hx, decide_eq_true_eq]
    refine ⟨fun e he' => ?_, order, hp, fun e he' => ?_, hb⟩
    · obtain ⟨ha, hb', hlt⟩ := hem e he'
      refine ⟨ha, hb', ?_⟩
      intro hab
      rw [hab] at hlt
      exact (Nat.lt_irrefl _ hlt)
    · obtain ⟨ha, hb', hlt⟩ := hem e he'
      rw [hrank _ ha, hrank _ hb'] at hlt
      omega

private def makeRow (j k t s weight : ℕ) : Bits :=
  pack (enc j) (pack (enc k) (pack (enc t) (pack (enc s)
    (pack (enc (weight * t)) (frames (mulRows t weight.size weight))))))

private theorem makeRow_ne (j k t s w : ℕ) : makeRow j k t s w ≠ [] := by
  intro h
  have hd : delimit (enc j) = [] := (List.append_eq_nil_iff.mp h).1
  have hl := congrArg List.length hd
  simp only [length_delimit, List.length_nil] at hl
  omega

private theorem makeRow_fields (j k t s w : ℕ) :
    index (makeRow j k t s w) = j ∧ pos (makeRow j k t s w) = k ∧
    state (makeRow j k t s w) = (t, s) := by
  simp only [makeRow, index, jobIndex, pos, position, state, elapsed, score, pack,
    firstFrame_delimit, afterFrame_delimit, decode_encodeNat, and_self]

private def scheduleRows (jobs : List (ℕ × ℕ)) (k : ℕ) (st : ℕ × ℕ) : List ℕ → List Bits
  | [] => []
  | j :: js =>
    let next := WeightedCompletionStep jobs st j
    makeRow j (k + 1) next.1 next.2 (jobs.getD j (0, 0)).2 ::
      scheduleRows jobs (k + 1) next js

private theorem scheduleRows_nonempty (jobs : List (ℕ × ℕ)) (k : ℕ) (st : ℕ × ℕ)
    (order : List ℕ) : ∀ r ∈ scheduleRows jobs k st order, r ≠ [] := by
  induction order generalizing k st with
  | nil => simp [scheduleRows]
  | cons j js ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact makeRow_ne _ _ _ _ _
    · exact ih _ _ _ hr

private theorem scheduleRows_chain {x ranks p : Bits} {i : PrecedenceWeightedCompletionInstance}
    (hx : bitDecode x = some i) (order : List ℕ)
    (hlen : pos p + order.length = i.1.length)
    (hval : ∀ j ∈ order, j < i.1.length)
    (hrank : ∀ k (hk : k < order.length), rank ranks (enc order[k]) = pos p + k + 1)
    (hb : (order.foldl (WeightedCompletionStep i.1) (state p)).2 ≤ i.2.2) :
    Chain (fun a b => scheduleStep (pack x ranks) a b = true) p
      (scheduleRows i.1 (pos p) (state p) order) [] := by
  induction order generalizing p with
  | nil =>
    exact (nil_step hx).mpr ⟨by simpa using hlen, hb⟩
  | cons j js ih =>
    let job := i.1.getD j (0, 0)
    let next := WeightedCompletionStep i.1 (state p) j
    let r := makeRow j (pos p + 1) next.1 next.2 job.2
    obtain ⟨hj, hk, hs⟩ : index r = j ∧ pos r = pos p + 1 ∧ state r = next :=
      makeRow_fields _ _ _ _ _
    have hjlen := hval j (by simp)
    have hdecode := (decodedJob (decodedInstance x i hx).1 (show index r < i.1.length by
      rwa [hj])).2
    change decodeNat (afterFrame (frameAt (jobIndex r) (jobBits x))) = (i.1.getD (index r) (0, 0)).2
      at hdecode
    rw [hj] at hdecode
    have htrace : arithmetic r =
        pack (enc (job.2 * next.1)) (frames (mulRows next.1 job.2.size job.2)) := by
      simp only [r, makeRow, arithmetic, pack, afterFrame_delimit]
    change scheduleStep (pack x ranks) p r = true ∧
      Chain (fun a b => scheduleStep (pack x ranks) a b = true) r
        (scheduleRows i.1 (pos p + 1) next js) []
    have hne : r ≠ [] := makeRow_ne _ _ _ _ _
    refine ⟨(row_step hx hne).mpr ?_, ?_⟩
    · rw [hj, hk, hs]
      have hfirst : rank ranks (enc j) = pos p + 1 := hrank 0 (Nat.zero_lt_succ _)
      refine ⟨hjlen, rfl, hfirst, ?_, rfl, ?_⟩
      · have hm := checkMul_complete (elapsed r)
          (afterFrame (frameAt (jobIndex r) (jobBits x)))
        have ht : decodeNat (elapsed r) = next.1 := congrArg Prod.fst hs
        rw [hdecode, ht] at hm
        simpa only [htrace, pack, firstFrame_delimit, afterFrame_delimit] using hm
      · rw [htrace, firstFrame_delimit, decode_encodeNat]
        rfl
    · have htail := ih (p := r) (by rw [hk]; simp at hlen; omega)
          (fun a ha => hval a (List.mem_cons_of_mem _ ha)) (fun k hk' => by
            have hh := hrank (k + 1) (by simp; omega)
            simpa [hk, Nat.add_assoc, Nat.add_comm 1 k] using hh) (by simpa [hs] using hb)
      simpa only [hk, hs] using htail

private def rankList (jobs : List (ℕ × ℕ)) (order : List ℕ) : List ℕ :=
  (List.range jobs.length).map fun j => order.idxOf j + 1

private theorem rankList_lookup (jobs : List (ℕ × ℕ)) (order : List ℕ) {j : ℕ}
    (hj : j < jobs.length) :
    rank (bitEncode (rankList jobs order)) (enc j) = order.idxOf j + 1 := by
  have hlen : j < (rankList jobs order).length := by simpa [rankList] using hj
  have hj' : decodeNat (enc j) < (rankList jobs order).length := by
    simpa only [decode_encodeNat] using hlen
  have h := frameAt_decode (bitDecode_bitEncode (rankList jobs order)) hj'
  have he := Option.some.inj ((decodedNat _).symm.trans h)
  simpa [rank, rankList, decode_encodeNat] using he

private theorem verify_complete {x : Bits} {i : PrecedenceWeightedCompletionInstance}
    (hx : bitDecode x = some i) {order : List ℕ} (hp : order.Perm (List.range i.1.length))
    (he : ∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length ∧ order.idxOf e.1 < order.idxOf e.2)
    (hb : WeightedCompletion i.1 order ≤ i.2.2) :
    verifyRaw x (pack (bitEncode (rankList i.1 order))
      (frames (scheduleRows i.1 0 (0, 0) order))) = true := by
  have hval (j : ℕ) (hj : j ∈ order) : j < i.1.length :=
    List.mem_range.mp (hp.mem_iff.mp hj)
  have hn : order.Nodup := hp.nodup_iff.mpr List.nodup_range
  simp only [verifyRaw, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    firstFrame_delimit, afterFrame_delimit]
  refine ⟨⟨(edgeCheck_decode hx).mpr ?_, ?_⟩, (checkChain_frames _ _ _ _).mpr ?_⟩
  · intro e hmem
    obtain ⟨ha, hb', he'⟩ := he e hmem
    rw [rankList_lookup _ _ ha, rankList_lookup _ _ hb']
    exact ⟨ha, hb', by omega⟩
  · simpa [allF, undelimitBlocks_flatten_delimit, List.all_eq_true] using
      scheduleRows_nonempty i.1 0 (0, 0) order
  · have hc := scheduleRows_chain (p := []) (ranks := bitEncode (rankList i.1 order)) hx order
        (by simpa [empty_position] using hp.length_eq) hval (fun k hk => by
          rw [rankList_lookup _ _ (hval _ (List.getElem_mem hk)), hn.idxOf_getElem k hk,
            empty_position, Nat.zero_add]) hb
    exact hc

private theorem decode_size (b : Bits) : (decodeNat b).size ≤ b.length + 1 := by
  simpa only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat] using Cslib.Complexity.FramedCNF.length_normalizeNat_le b

private theorem input_bounds {x : Bits} {i : PrecedenceWeightedCompletionInstance}
    (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.2.size ≤ x.length + 1 ∧
      ∀ a ∈ i.1, max a.1.size a.2.size ≤ x.length := by
  obtain ⟨jobs, rest, rfl, hj, hr⟩ := PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨edges, k, rfl, _, hk⟩ := PolynomialEncoding.decoded_pair_parts hr
  have hs := sum_le_of_decode (fun a : ℕ × ℕ => max a.1.size a.2.size)
    (fun b a ha => by
      obtain ⟨p, w, rfl, hp, hw⟩ := PolynomialEncoding.decoded_pair_parts ha
      have h₁ := Option.some.inj ((decodedNat p).symm.trans hp)
      have h₂ := Option.some.inj ((decodedNat w).symm.trans hw)
      rw [← h₁, ← h₂, max_le_iff, List.length_append, length_delimit]
      have hp' := decode_size p
      have hw' := decode_size w
      omega) hj
  have hl := decoded_list_length_le hj
  have hk' := decode_size k
  have hk'' : i.2.2.size ≤ k.length + 1 := by
    simpa only [Option.some.inj ((decodedNat k).symm.trans hk)] using hk'
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, by exact hk''.trans (by omega), fun a ha => ?_⟩
  have hm := List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun a : ℕ × ℕ => max a.1.size a.2.size) ha)
  omega

private theorem fold_score_mono (jobs : List (ℕ × ℕ)) (order : List ℕ) (st : ℕ × ℕ) :
    st.2 ≤ (order.foldl (WeightedCompletionStep jobs) st).2 := by
  induction order generalizing st with
  | nil => exact le_rfl
  | cons j js ih =>
    exact (Nat.le_add_right _ _).trans (ih (WeightedCompletionStep jobs st j))

private theorem mulRows_length (t fuel n B : ℕ) (hn : n.size ≤ B) (hp : (n * t).size ≤ B) :
    (frames (mulRows t fuel n)).length ≤ fuel * (6 * B + 3) := by
  induction fuel generalizing n with
  | zero => simp [mulRows]
  | succ fuel ih =>
    by_cases hz : n = 0
    · simp [mulRows, hz]
    · have h := Nat.div_le_self n 2
      have h₁ := (Nat.size_le_size h).trans hn
      have h₂ := (Nat.size_le_size (Nat.mul_le_mul_right t h)).trans hp
      have hr := ih (n / 2) h₁ h₂
      rw [mulRows, ite_eq_right hz]
      change (delimit (pack (enc (n / 2)) (enc (n / 2 * t))) ++
        frames (mulRows t fuel (n / 2))).length ≤ _
      simp only [pack, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat,
        Nat.add_mul, Nat.one_mul]
      omega

private theorem scheduleRows_length (jobs : List (ℕ × ℕ)) (order : List ℕ)
    (N k : ℕ) (st : ℕ × ℕ)
    (hsize : ∀ j ∈ order, j < N ∧ max (jobs.getD j (0, 0)).1.size
      (jobs.getD j (0, 0)).2.size ≤ N)
    (hlen : k + order.length ≤ N) (htime : st.1 ≤ k * 2 ^ N)
    (hscore : (order.foldl (WeightedCompletionStep jobs) st).2 < 2 ^ N) :
    (frames (scheduleRows jobs k st order)).length ≤
      order.length * (2 * (5 * (4 * N + 1) + N * (12 * N + 3)) + 1) := by
  induction order generalizing k st with
  | nil => simp [scheduleRows]
  | cons j js ih =>
    let a := jobs.getD j (0, 0)
    let next := WeightedCompletionStep jobs st j
    obtain ⟨hj, hsize'⟩ := hsize j (by simp)
    have hpk : a.1 < 2 ^ N := Nat.size_le.mp ((le_max_left _ _).trans hsize')
    have hw : a.2.size ≤ N := (le_max_right _ _).trans hsize'
    have ht : next.1 ≤ (k + 1) * 2 ^ N := by
      change st.1 + a.1 ≤ _
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add htime hpk.le
    have hkn : k + 1 ≤ N := by simp at hlen; omega
    have ht' : next.1 < 2 ^ (2 * N) := by
      have hh := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := N))
        (Nat.pow_pos (n := N) (by decide : 0 < 2))
      rw [show 2 * N = N + N by omega, pow_add]
      exact (ht.trans (Nat.mul_le_mul_right _ hkn)).trans_lt hh
    have hns : next.2 < 2 ^ N :=
      (fold_score_mono jobs js next).trans_lt hscore
    have hprod : a.2 * next.1 ≤ next.2 := Nat.le_add_left _ _
    have hB : N ≤ 2 * N := by omega
    have hj' : j.size ≤ 2 * N := (Nat.size_le.mpr (hj.trans Nat.lt_two_pow_self)).trans hB
    have hk' : (k + 1).size ≤ 2 * N :=
      (Nat.size_le.mpr (hkn.trans_lt Nat.lt_two_pow_self)).trans hB
    have ht'' := Nat.size_le.mpr ht'
    have hs' := (Nat.size_le.mpr hns).trans hB
    have hp' := (Nat.size_le.mpr (hprod.trans_lt hns)).trans hB
    have hm := mulRows_length next.1 a.2.size a.2 (2 * N) (hw.trans hB) hp'
    have hmr : (frames (mulRows next.1 a.2.size a.2)).length ≤ N * (12 * N + 3) := by
      apply hm.trans
      rw [show 6 * (2 * N) + 3 = 12 * N + 3 by omega]
      exact Nat.mul_le_mul_right _ hw
    have hr : (makeRow j (k + 1) next.1 next.2 a.2).length ≤
        5 * (4 * N + 1) + N * (12 * N + 3) := by
      simp only [makeRow, pack, List.length_append, length_delimit,
        BinaryNatEncoding.length_encodeNat]
      omega
    have hl := ih (k + 1) next (fun l hl => hsize l (List.mem_cons_of_mem _ hl))
      (by simp at hlen; omega) ht hscore
    change (delimit (makeRow j (k + 1) next.1 next.2 a.2) ++
      frames (scheduleRows jobs (k + 1) next js)).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private noncomputable def witnessBound : Polynomial ℕ :=
  let N := Polynomial.X + 1
  Polynomial.C 2 * (N * (Polynomial.C 2 * N + 1)) + 1 +
    N * (Polynomial.C 2 * (Polynomial.C 5 * (Polynomial.C 4 * N + 1) +
      N * (Polynomial.C 12 * N + Polynomial.C 3)) + 1)

private theorem witness_length {x : Bits} {i : PrecedenceWeightedCompletionInstance}
    (hx : bitDecode x = some i) {order : List ℕ} (hp : order.Perm (List.range i.1.length))
    (hb : WeightedCompletion i.1 order ≤ i.2.2) :
    (pack (bitEncode (rankList i.1 order)) (frames (scheduleRows i.1 0 (0, 0) order))).length ≤
      witnessBound.eval x.length := by
  let N := x.length + 1
  obtain ⟨hj, hk, hs⟩ := input_bounds hx
  have ho : order.length = i.1.length := by simpa using hp.length_eq
  have hN : order.length ≤ N := by omega
  have hsize (j : ℕ) (hmem : j ∈ order) :
      j < N ∧ max (i.1.getD j (0, 0)).1.size (i.1.getD j (0, 0)).2.size ≤ N := by
    have hl := List.mem_range.mp (hp.mem_iff.mp hmem)
    have hm := hs i.1[j] (List.getElem_mem hl)
    rw [List.getD_eq_getElem _ _ hl]
    exact ⟨by omega, by omega⟩
  have hrows := scheduleRows_length i.1 order N 0 (0, 0) hsize (by simpa using hN)
    (by simp) (hb.trans_lt (Nat.size_le.mp hk))
  have hrows' := hrows.trans (Nat.mul_le_mul_right _ hN)
  have hrank := PolynomialEncoding.list_nat_encode_length_le (rankList i.1 order) N (by
    intro a ha
    obtain ⟨j, hj', rfl⟩ := List.mem_map.mp ha
    have hmem := hp.mem_iff.mpr hj'
    have hl := List.idxOf_lt_length_of_mem hmem
    exact Nat.size_le.mpr ((show order.idxOf j + 1 ≤ N by omega).trans_lt Nat.lt_two_pow_self))
  have hrank' : (bitEncode (rankList i.1 order)).length ≤ N * (2 * N + 1) :=
    hrank.trans (Nat.mul_le_mul_right _ (by simp [rankList]; omega))
  simp only [witnessBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, pack, List.length_append, length_delimit]
  change 2 * (bitEncode (rankList i.1 order)).length + 1 +
    (frames (scheduleRows i.1 0 (0, 0) order)).length ≤ _
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hrank') 1) hrows'

end Helpers

/-- **SINGLE-MACHINE WEIGHTED COMPLETION WITH PRECEDENCE belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem precedenceWeightedCompletion_mem_NP :
    precedenceWeightedCompletionDec ∈ Cslib.Complexity.NP
    := by
  refine ⟨witnessBound, fun q => verifyRaw q.1 q.2, polyVerify, fun x => ?_⟩
  constructor
  · intro hx
    cases hd : BitstringEncoding.bitDecode (α := PrecedenceWeightedCompletionInstance) x with
    | none => simp [precedenceWeightedCompletionDec, hd] at hx
    | some i =>
      simp only [precedenceWeightedCompletionDec, hd, decide_eq_true_eq] at hx
      obtain ⟨hw, order, hp, he, hb⟩ := hx
      exact ⟨pack (BitstringEncoding.bitEncode (rankList i.1 order))
        (frames (scheduleRows i.1 0 (0, 0) order)), witness_length hd hp hb,
        verify_complete hd hp (fun e h => ⟨(hw e h).1, (hw e h).2.1, he e h⟩) hb⟩
  · rintro ⟨w, -, hw⟩
    exact verify_sound hw

end MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion
