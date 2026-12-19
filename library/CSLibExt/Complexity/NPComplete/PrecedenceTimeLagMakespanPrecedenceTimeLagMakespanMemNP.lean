/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceTimeLagMakespanDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Logics.Propositional.CookReckhowProperties
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.OfFn
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# NP membership for single-machine scheduling with precedence time lags

`precedenceTimeLagMakespan_mem_NP` uses the list of binary job start times as its certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceTimeLagMakespan

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan
open Cslib.Complexity (isPolyTime_id)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)
open ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

local notation "F" => firstFrame
local notation "A" => afterFrame
local infixr:65 " ⋈ " => fun p r => delimit p ++ r

private theorem polyBit {g : Bits → Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => [g s] :=
  hg.comp isPolyTime_singleton

private theorem val_cons (a : Bits) :
    bitsVal a = (a.headD false).toNat + 2 * bitsVal a.tail := by
  cases a with
  | nil => rfl
  | cons b a =>
    change 2 * bitsVal a + cond b 1 0 = b.toNat + 2 * bitsVal a
    cases b <;> simp only [Bool.toNat, Bool.cond_true, Bool.cond_false] <;> omega

-- Compare a binary sum with a third number, reading the least significant digits first.
-- The state stores the addition carry and the comparison of the digits already read.
private def carryBit (a b c : Bool) : Bool :=
  (a && b) || ((a || b) && c)

private def lessBit (a b c d lt : Bool) : Bool :=
  if ((a ^^ b) ^^ c) == d then lt else d

private def sumStep (s : Bits) : Bits :=
  let a := F s
  let b := F (A s)
  let d := F (A (A s))
  let v := A (A (A s))
  let x := a.headD false
  let y := b.headD false
  let c := v.headD false
  a.tail ⋈ b.tail ⋈ d.tail ⋈
    [carryBit x y c, lessBit x y c (d.headD false) (v.tail.headD false)]

private theorem sumDigit (a b c d lt : Bool) (x y z : ℕ) :
    (if x + y + (carryBit a b c).toNat = z then lessBit a b c d lt
      else decide (x + y + (carryBit a b c).toNat < z)) =
    (if (a.toNat + 2 * x) + (b.toNat + 2 * y) + c.toNat = d.toNat + 2 * z then lt
      else decide ((a.toNat + 2 * x) + (b.toNat + 2 * y) + c.toNat < d.toNat + 2 * z)) := by
  let m := x + y + (carryBit a b c).toNat
  let p := (a ^^ b) ^^ c
  have hs : a.toNat + b.toNat + c.toNat = p.toNat + 2 * (carryBit a b c).toNat := by
    cases a <;> cases b <;> cases c <;> rfl
  have he : (a.toNat + 2 * x) + (b.toNat + 2 * y) + c.toNat = p.toNat + 2 * m := by
    dsimp only [m]
    omega
  rw [he]
  change (if m = z then (if p == d then lt else d) else decide (m < z)) = _
  rcases lt_trichotomy m z with h | h | h
  · have hl : p.toNat + 2 * m < d.toNat + 2 * z := by
      cases p <;> cases d <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    simp [h, h.ne, hl, hl.ne]
  · rw [h]
    have hp (u v : Bool) :
        (if u == v then lt else v) =
          (if u.toNat + 2 * z = v.toNat + 2 * z then lt
            else decide (u.toNat + 2 * z < v.toNat + 2 * z)) := by
      cases u <;> cases v
      · simp
      · have he' : 2 * z < 1 + 2 * z := by omega
        simp [he']
      · have he' : 2 * z < 1 + 2 * z := by omega
        simp [not_lt.mpr he'.le]
      · simp
    simpa only [ite_true] using hp p d
  · have hl : d.toNat + 2 * z < p.toNat + 2 * m := by
      cases p <;> cases d <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    simp [h.ne', not_lt.mpr h.le, hl.ne', not_lt.mpr hl.le]

private theorem sumStep_iterate (k : ℕ) (a b d : Bits) (c lt : Bool)
    (ha : a.length < k) (hb : b.length < k) (hd : d.length < k) :
    sumStep^[k] (a ⋈ b ⋈ d ⋈ [c, lt]) =
      ([] ⋈ [] ⋈ [] ⋈ [false,
        if bitsVal a + bitsVal b + c.toNat = bitsVal d then lt
        else decide (bitsVal a + bitsVal b + c.toNat < bitsVal d)]) := by
  induction k generalizing a b d c lt with
  | zero => omega
  | succ k ih =>
    have hs : sumStep (a ⋈ b ⋈ d ⋈ [c, lt]) =
        (a.tail ⋈ b.tail ⋈ d.tail ⋈
          [carryBit (a.headD false) (b.headD false) c,
           lessBit (a.headD false) (b.headD false) c (d.headD false) lt]) := by
      simp [sumStep]
    rw [Function.iterate_succ_apply, hs]
    cases k with
    | zero =>
      have ea : a = [] := List.eq_nil_of_length_eq_zero (by omega)
      have eb : b = [] := List.eq_nil_of_length_eq_zero (by omega)
      have ed : d = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst a b d
      cases c <;> rfl
    | succ k =>
      rw [ih _ _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega), sumDigit,
        val_cons a, val_cons b, val_cons d]

private theorem polySumStep : IsPolyTime sumStep := by
  have hf := polyFirstFrame
  have hg := polyAfterFrame
  have ha := hf
  have hb := hg.comp hf
  have hd := (hg.comp hg).comp hf
  have hv := (hg.comp hg).comp hg
  have hx := polyHead ha
  have hy := polyHead hb
  have hz := polyHead hd
  have hc := polyHead hv
  have ht := polyHead (hv.comp polyTail)
  have hpar := combine Bool.xor (combine Bool.xor hx hy) hc
  have hcarry := combine Bool.or (combine Bool.and hx hy)
    (combine Bool.and (combine Bool.or hx hy) hc)
  have hless := polyIteB (combine (fun x y : Bool => x == y) hpar hz) ht hz
  exact polyPack (ha.comp polyTail) (polyPack (hb.comp polyTail) (polyPack (hd.comp polyTail)
    (polyAppend (polyBit hcarry) (polyBit hless))))

private def sumLt (s : Bits) : Bool :=
  let t := normalizeNat (F s) ⋈ normalizeNat (F (A s)) ⋈ normalizeNat (A (A s)) ⋈ [false, false]
  (A (A (A (sumStep^[(bitEncode t).length + 1] t)))).tail.headD false

private theorem sumLt_eq (s : Bits) :
    sumLt s = decide (decodeNat (F s) + decodeNat (F (A s)) < decodeNat (A (A s))) := by
  unfold sumLt
  dsimp only
  rw [sumStep_iterate]
  · simp only [afterFrame_delimit, List.tail_cons, List.headD_cons,
      normalizeNat_eq_encode_decode, bitsVal_encodeNat, Bool.toNat_false, Nat.add_zero]
    split <;> simp_all
  all_goals rw [length_bitEncode_bits]; simp only [List.length_append, length_delimit]; omega

private theorem polySumLt : IsPolyTime sumLt := by
  have hf := polyFirstFrame
  have hg := polyAfterFrame
  have hn := isPolyTime_normalizeNat
  have hinit := polyPack (hf.comp hn) (polyPack ((hg.comp hf).comp hn)
    (polyPack ((hg.comp hg).comp hn) (polyConst [false, false])))
  have hiter := IsPolyTime.iterate polySumStep 15 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have h₁ := length_frames s
    have h₂ := length_frames (A s)
    have h₃ := length_frames (A (A s))
    simp only [sumStep, List.length_append, length_delimit, List.length_tail, List.length_cons,
      List.length_nil]
    omega)
  exact (hinit.comp hiter).comp
    (polyHead (((hg.comp hg).comp hg).comp polyTail))

-- Scan successive suffixes and exclude each head from the rest of the list.
private def distinctStep (s : Bits) : Bits :=
  let w := A s
  [((F s).headD false && !anyF (fun a b => decide (decodeNat a = decodeNat b))
    (F w) (A w))] ⋈ A w

private theorem polyDistinctStep : IsPolyTime distinctStep :=
  polyPack (polyBit (combine Bool.and (polyHead polyFirstFrame)
    (polyNotB (polyAnyF (polyNatEq polyFirstFrame polyAfterFrame)
      (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)))))
    (polyAfterFrame.comp polyAfterFrame)

private def distinct (w : Bits) : Bool :=
  let s := [true] ⋈ w
  (F (distinctStep^[(bitEncode s).length + 1] s)).headD false

private theorem polyDistinct : IsPolyTime distinct := by
  have hiter := IsPolyTime.iterate polyDistinctStep 9 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have h₁ := length_afterFrame_le s
    have h₂ := length_afterFrame_le (A s)
    simp only [distinctStep, List.length_append, length_delimit, List.length_cons,
      List.length_nil]
    omega)
  exact ((polyPack (polyConst [true]) isPolyTime_id).comp hiter).comp (polyHead polyFirstFrame)

private theorem nat_of_decode {p : Bits} {n : ℕ} (h : bitDecode p = some n) :
    decodeNat p = n := Option.some.inj h

private theorem distinct_iterate (k : ℕ) (w : Bits) (ss : List ℕ) (v : Bool)
    (hw : bitDecode w = some ss) (hk : ss.length ≤ k) :
    (F (distinctStep^[k] ([v] ⋈ w))).headD false = (v && decide ss.Nodup) := by
  induction k generalizing w ss v with
  | zero =>
    have hs : ss = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ss
    simp
  | succ k ih =>
    cases he : undelimit w with
    | none =>
      by_cases hz : w = []
      · subst w
        have hs : ss = [] := (Option.some.inj hw).symm
        subst ss
        rw [Function.iterate_succ_apply]
        have hf : distinctStep ([v] ⋈ []) = ([v] ⋈ []) := by
          simp only [distinctStep, firstFrame_delimit, afterFrame_delimit, List.headD_cons]
          change ([v && !false] ⋈ []) = _
          cases v <;> rfl
        rw [hf, ih [] [] v rfl (by simp)]
      · rw [decode_list_none_of_undelimit_none hz he] at hw
        cases hw
    | some p =>
      obtain ⟨a, r⟩ := p
      have heq := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp he
      subst w
      rw [decode_list_delimit] at hw
      cases hr : bitDecode (α := List ℕ) r with
      | none => simp [hr] at hw
      | some rs =>
        have hs : ss = decodeNat a :: rs := by
          simpa [show bitDecode (α := ℕ) a = some (decodeNat a) from rfl, hr] using hw.symm
        subst ss
        have ha : anyF (fun a b => decide (decodeNat a = decodeNat b)) a r =
            rs.any (fun n => decide (decodeNat a = n)) :=
          anyF_decode hr (fun _ _ h => by rw [nat_of_decode h])
        rw [Function.iterate_succ_apply]
        have hh : distinctStep ([v] ⋈ a ⋈ r) =
            ([v && !rs.any (fun n => decide (decodeNat a = n))] ⋈ r) := by
          simp [distinctStep, ha]
        have hmem : (rs.any fun n => decide (decodeNat a = n)) = decide (decodeNat a ∈ rs) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨n, hn, rfl⟩
            exact hn
          · intro hn
            exact ⟨decodeNat a, hn, rfl⟩
        rw [hh, ih _ _ _ hr (by simpa using hk), hmem]
        simp [List.nodup_cons, Bool.and_assoc]

private theorem distinct_decode {w : Bits} {ss : List ℕ} (h : bitDecode w = some ss) :
    distinct w = decide ss.Nodup := by
  unfold distinct
  dsimp only
  rw [distinct_iterate _ _ _ _ h]
  · simp
  · rw [length_bitEncode_bits]
    have := decoded_list_length_le h
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega

private def edgeRange (jobs e : Bits) : Bool :=
  frameLt (F e) jobs && frameLt (A e) jobs

private theorem polyEdgeRange : IsPolyTime fun s => edgeRange (F s) (A s) :=
  combine Bool.and (polyFrameLt (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
    (polyFrameLt (polyAfterFrame.comp polyAfterFrame) polyFirstFrame)

private def edgeLag (context e : Bits) : Bool :=
  let w := F context
  sumLt (frameAt (F e) w ⋈ A context ⋈ frameAt (A e) w)

set_option maxHeartbeats 800000 in
-- Elaborating the composition of the two frame lookups and the binary comparison takes extra fuel.
private theorem polyEdgeLag : IsPolyTime fun s => edgeLag (F s) (A s) := by
  have hw := polyFirstFrame.comp polyFirstFrame
  have he := polyAfterFrame
  have hpack := polyPack (polyFrameAt (he.comp polyFirstFrame) hw) (polyPack
    (polyFirstFrame.comp polyAfterFrame) (polyFrameAt (he.comp polyAfterFrame) hw))
  simpa only [edgeLag, Function.comp_def] using hpack.comp polySumLt

private def sameEdge (e f : Bits) : Bool :=
  decide (decodeNat (F e) = decodeNat (F f)) && decide (decodeNat (A e) = decodeNat (A f))

private theorem polySameEdge : IsPolyTime fun s => sameEdge (F s) (A s) :=
  combine Bool.and (polyNatEq (polyFirstFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyFirstFrame)) (polyNatEq (polyFirstFrame.comp polyAfterFrame)
    (polyAfterFrame.comp polyAfterFrame))

private def closes (context f : Bits) : Bool :=
  let e := A context
  !(decide (decodeNat (A e) = decodeNat (F f))) ||
    anyF sameEdge (F e ⋈ A f) (F context)

private theorem polyCloses : IsPolyTime fun s => closes (F s) (A s) := by
  have he := polyFirstFrame.comp polyAfterFrame
  have hf := polyAfterFrame
  exact combine Bool.or (polyNotB (polyNatEq (he.comp polyAfterFrame) (hf.comp polyFirstFrame)))
    (polyAnyF polySameEdge (polyPack (he.comp polyFirstFrame) (hf.comp polyAfterFrame))
      (polyFirstFrame.comp polyFirstFrame))

private def closedFrom (es e : Bits) : Bool :=
  allF closes (es ⋈ e) es

private theorem polyClosedFrom : IsPolyTime fun s => closedFrom (F s) (A s) :=
  polyAllF polyCloses (polyPack polyFirstFrame polyAfterFrame) polyFirstFrame

private def verify (x w : Bits) : Bool :=
  let jobs := F x
  let es := F (A x)
  let lag := F (A (A x))
  let bound := A (A (A x))
  (bitDecode (α := PrecedenceTimeLagMakespanInstance) x).isSome &&
  (bitDecode (α := List ℕ) w).isSome &&
  all2 (fun _ _ _ => true) [] jobs w &&
  allF (fun _ p => decide (decodeNat p = 1)) [] jobs &&
  distinct w &&
  allF (fun k t => decide (decodeNat t < decodeNat k)) bound w &&
  allF edgeRange jobs es &&
  allF edgeLag (w ⋈ lag) es &&
  allF closedFrom es es

private theorem polyVerify : IsPolyTime (fun q : Bits × Bits => verify q.1 q.2) := by
  have hx : IsPolyTime (fun s => unframeBits (F s)) :=
    polyFirstFrame.comp (polyBlocks _ _ _)
  have hw : IsPolyTime (fun s => unframeBits (A s)) :=
    polyAfterFrame.comp (polyBlocks _ _ _)
  have hjobs := hx.comp polyFirstFrame
  have hrest := hx.comp polyAfterFrame
  have hes := hrest.comp polyFirstFrame
  have ht := hrest.comp polyAfterFrame
  have hl := ht.comp polyFirstFrame
  have hk := ht.comp polyAfterFrame
  have hdec := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hunit := polyNatEq polyAfterFrame (polyConst (encodeNat 1))
  have hone : decodeNat (encodeNat 1) = 1 := by decide
  rw [hone] at hunit
  have htrue := polyHead (polyConst [true])
  refine polyEncoded
    (polyBit (g := fun s => verify (unframeBits (F s)) (unframeBits (A s))) ?_) (fun ⟨x, w⟩ => ?_)
  · exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (hdec _ hx) (polyDecodable_list polyDecodable_nat _ hw))
      (polyAll2 htrue (polyConst []) hjobs hw))
      (polyAllF hunit (polyConst []) hjobs))
      (hw.comp polyDistinct))
      (polyAllF (polyNatLt polyAfterFrame polyFirstFrame) hk hw))
      (polyAllF polyEdgeRange hjobs hes))
      (polyAllF polyEdgeLag (polyPack hw hl) hes))
      (polyAllF polyClosedFrom hes hes)
  · change [verify (unframeBits (F (bitEncode x ⋈ bitEncode w)))
      (unframeBits (A (bitEncode x ⋈ bitEncode w)))] = _
    simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
    rfl

private theorem edge_fields {e : Bits} {p : ℕ × ℕ} (h : bitDecode e = some p) :
    decodeNat (F e) = p.1 ∧ decodeNat (A e) = p.2 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact ⟨nat_of_decode ha, nat_of_decode hb⟩

private theorem sameEdge_decode {e f : Bits} {p q : ℕ × ℕ}
    (he : bitDecode e = some p) (hf : bitDecode f = some q) :
    sameEdge e f = decide (p = q) := by
  rcases edge_fields he with ⟨he₁, he₂⟩
  rcases edge_fields hf with ⟨hf₁, hf₂⟩
  apply Bool.eq_iff_iff.mpr
  simp [sameEdge, he₁, he₂, hf₁, hf₂, Prod.ext_iff]

private theorem closedFrom_decode {es e : Bits} {ps : List (ℕ × ℕ)} {p : ℕ × ℕ}
    (hes : bitDecode es = some ps) (he : bitDecode e = some p) :
    closedFrom es e = ps.all (fun q => decide (p.2 = q.1 → (p.1, q.2) ∈ ps)) := by
  unfold closedFrom
  apply allF_decode hes
  intro f q hf
  rcases edge_fields he with ⟨he₁, he₂⟩
  rcases edge_fields hf with ⟨hf₁, hf₂⟩
  have hm : anyF sameEdge (F e ⋈ A f) es = decide ((p.1, q.2) ∈ ps) := by
    rw [anyF_decode hes (Q := fun r => decide ((p.1, q.2) = r)) (fun b r hb =>
      sameEdge_decode (by
        change (match undelimit (F e ⋈ A f) with
          | none => none
          | some (u, v) => match bitDecode (α := ℕ) u, bitDecode (α := ℕ) v with
            | some a, some b => some (a, b)
            | _, _ => none) = some (p.1, q.2)
        simp [show bitDecode (α := ℕ) (F e) = some p.1 from congrArg some he₁,
          show bitDecode (α := ℕ) (A f) = some q.2 from congrArg some hf₂]) hb)]
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true]
  simp only [closes, firstFrame_delimit, afterFrame_delimit, hm, he₂, hf₁]
  by_cases h : p.2 = q.1 <;> simp [h]

private def startsAt (ss : List ℕ) (j : ℕ) : ℕ := ss[j]?.getD 0

private theorem startsAt_get (ss : List ℕ) (j : ℕ) (hj : j < ss.length) :
    startsAt ss j = ss[j] := by simp [startsAt, List.getElem?_eq_getElem hj]

private theorem lag_decode {w lag es : Bits} {ss : List ℕ} {l : ℕ} {ps : List (ℕ × ℕ)}
    (hw : bitDecode w = some ss) (hl : bitDecode lag = some l) (hes : bitDecode es = some ps)
    (hr : ∀ p ∈ ps, p.1 < ss.length ∧ p.2 < ss.length) :
    allF edgeLag (w ⋈ lag) es = ps.all (fun p =>
      decide (startsAt ss p.1 + l < startsAt ss p.2)) := by
  -- Off-list payloads cannot occur in the decoded list.
  have hraw (e : Bits) (p : ℕ × ℕ) (he : bitDecode e = some p) (hp : p ∈ ps) :
      edgeLag (w ⋈ lag) e = decide (startsAt ss p.1 + l < startsAt ss p.2) := by
    obtain ⟨he₁, he₂⟩ := edge_fields he
    have ha := frameAt_decode hw (j := F e) (by rw [he₁]; exact (hr p hp).1)
    have hb := frameAt_decode hw (j := A e) (by rw [he₂]; exact (hr p hp).2)
    simp only [edgeLag, firstFrame_delimit, afterFrame_delimit, sumLt_eq,
      nat_of_decode ha, nat_of_decode hb, nat_of_decode hl, he₁, he₂,
      startsAt_get _ _ (hr p hp).1, startsAt_get _ _ (hr p hp).2]
  change (undelimitBlocks es).bind (List.mapM bitDecode) = some ps at hes
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hes
  simp only [allF, hb]
  clear hes hb hr
  revert hraw
  induction bs generalizing ps with
  | nil => intro _; cases hm; rfl
  | cons b bs ih =>
    intro hraw
    rw [List.mapM_cons] at hm
    cases he : bitDecode (α := ℕ × ℕ) b with
    | none => simp [he] at hm
    | some p =>
      cases ht : bs.mapM (bitDecode (α := ℕ × ℕ)) with
      | none => simp [he, ht] at hm
      | some qs =>
        have hq : ps = p :: qs := by simpa [he, ht] using hm.symm
        subst ps
        have htail : bs.all (edgeLag (w ⋈ lag)) =
            qs.all (fun p => decide (startsAt ss p.1 + l < startsAt ss p.2)) := by
          apply ih
          · exact ht
          · exact fun e r her hmem => hraw e r her (List.mem_cons_of_mem _ hmem)
        simp only [List.all_cons, hraw _ _ he (by simp), htail]

private def ScheduleChecks (i : PrecedenceTimeLagMakespanInstance) (ss : List ℕ) : Prop :=
  i.1.length = ss.length ∧ (∀ p ∈ i.1, p = 1) ∧ ss.Nodup ∧
    (∀ t ∈ ss, t < i.2.2.2) ∧
    (∀ p ∈ i.2.1, p.1 < i.1.length ∧ p.2 < i.1.length) ∧
    (∀ p ∈ i.2.1, startsAt ss p.1 + i.2.2.1 < startsAt ss p.2) ∧
    (∀ p ∈ i.2.1, ∀ q ∈ i.2.1, p.2 = q.1 → (p.1, q.2) ∈ i.2.1)

private theorem verify_decode {x w : Bits} {i : PrecedenceTimeLagMakespanInstance} {ss : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some ss) :
    verify x w = true ↔ ScheduleChecks i ss := by
  obtain ⟨jobs, es, l, k⟩ := i
  obtain ⟨hj, hx'⟩ := decode_pair_fields hx
  obtain ⟨he, hx''⟩ := decode_pair_fields hx'
  obtain ⟨hl, hk⟩ := decode_pair_fields hx''
  have hc := all2_decode (P := fun _ _ _ => true) (c := []) hj hw
    (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl)
  have hu := allF_decode (P := fun _ p => decide (decodeNat p = 1)) (c := []) hj
    (Q := fun n => decide (n = 1)) (fun _ _ h => by rw [nat_of_decode h])
  have hm := allF_decode (P := fun k t => decide (decodeNat t < decodeNat k))
    (c := A (A (A x))) hw (Q := fun n => decide (n < k))
    (fun _ _ h => by rw [nat_of_decode h, nat_of_decode hk])
  have hr := allF_decode (P := edgeRange) (c := F x) he
    (Q := fun p => decide (p.1 < jobs.length ∧ p.2 < jobs.length)) (fun _ _ h => by
      obtain ⟨h₁, h₂⟩ := edge_fields h
      apply Bool.eq_iff_iff.mpr
      simp [edgeRange, frameLt_decode hj, h₁, h₂])
  have ht := allF_decode (P := closedFrom) (c := F (A x)) he
    (Q := fun p => es.all (fun q => decide (p.2 = q.1 → (p.1, q.2) ∈ es)))
    (fun _ _ h => closedFrom_decode he h)
  have hg (hlen : jobs.length = ss.length) (hb : ∀ p ∈ es,
      p.1 < jobs.length ∧ p.2 < jobs.length) :=
    lag_decode hw hl he (by simpa only [hlen] using hb)
  have hzip : (jobs.zip ss).all (fun _ => true) = true := List.all_eq_true.mpr fun _ _ => rfl
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, hc, hu, distinct_decode hw,
    hm, hr, ht, hzip, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, ScheduleChecks]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hlen, hunit⟩, hd⟩, hbound⟩, hrange⟩, hlag⟩, htrans⟩
    rw [hg hlen hrange] at hlag
    exact ⟨hlen, hunit, hd, hbound, hrange,
      fun p hp => of_decide_eq_true (List.all_eq_true.mp hlag p hp), htrans⟩
  · rintro ⟨hlen, hunit, hd, hbound, hrange, hlag, htrans⟩
    refine ⟨⟨⟨⟨⟨⟨hlen, hunit⟩, hd⟩, hbound⟩, hrange⟩, ?_⟩, htrans⟩
    rw [hg hlen hrange]
    exact List.all_eq_true.mpr (fun p hp => decide_eq_true (hlag p hp))

private theorem feasible_of_checks {i : PrecedenceTimeLagMakespanInstance} {ss : List ℕ}
    (h : ScheduleChecks i ss) : WellFormed i ∧ PrecedenceTimeLagMakespanFeasible i := by
  obtain ⟨hlen, hu, hd, hk, hr, hl, ht⟩ := h
  let σ (j : Job i) := startsAt ss j.val
  have get_eq (j : Job i) : σ j = ss[j.val]'(hlen ▸ j.isLt) :=
    startsAt_get ss j.val (hlen ▸ j.isLt)
  refine ⟨⟨hu, hr, ?_⟩, σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact {
      irrefl := fun j hj => by have := hl (j.val, j.val) hj; simp at this
      trans := fun a b c hab hbc => ht (a.val, b.val) hab (b.val, c.val) hbc rfl }
  · intro a b hab
    apply Fin.ext
    have he := (List.nodup_iff_injective_get.mp hd)
      (a₁ := ⟨a.val, hlen ▸ a.isLt⟩) (a₂ := ⟨b.val, hlen ▸ b.isLt⟩)
    exact congrArg (fun j : Fin ss.length => j.val)
      (he ((get_eq a).symm.trans (hab.trans (get_eq b))))
  · intro a b hab
    exact Nat.succ_le_of_lt hab
  · intro a b hab
    have hlt := hl (a.val, b.val) hab
    change σ a + 1 + i.2.2.1 ≤ σ b
    change σ a + i.2.2.1 < σ b at hlt
    omega
  · intro j
    have hj : j.val < ss.length := hlen ▸ j.isLt
    have hlt := hk ss[j.val] (List.getElem_mem hj)
    rw [← get_eq j] at hlt
    omega

private theorem checks_of_feasible {i : PrecedenceTimeLagMakespanInstance}
    (hw : WellFormed i) {σ : Job i → ℕ}
    (hs : SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule (fun _ => 1) σ)
    (hl : ∀ j j', Prec i j j' → σ j + 1 + i.2.2.1 ≤ σ j')
    (hk : ∀ j, σ j + 1 ≤ i.2.2.2) :
    ScheduleChecks i (List.ofFn σ) := by
  obtain ⟨hu, hr, ho⟩ := hw
  have hsAt (j : Job i) : startsAt (List.ofFn σ) j.val = σ j := by
    rw [startsAt_get _ _ (by simp)]
    simp
  refine ⟨by simp, hu, List.nodup_ofFn.mpr hs.1, ?_, hr, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact Nat.lt_of_succ_le (hk j)
  · intro p hp
    obtain ⟨a, b⟩ := p
    obtain ⟨ha, hb⟩ := hr (a, b) hp
    rw [show startsAt (List.ofFn σ) a = σ ⟨a, ha⟩ from hsAt ⟨a, ha⟩,
      show startsAt (List.ofFn σ) b = σ ⟨b, hb⟩ from hsAt ⟨b, hb⟩]
    have h := hl ⟨a, ha⟩ ⟨b, hb⟩ hp
    omega
  · rintro ⟨a, b⟩ hp ⟨b', c⟩ hq hab
    change b = b' at hab
    subst b'
    obtain ⟨ha, hb⟩ := hr (a, b) hp
    obtain ⟨_, hc⟩ := hr (b, c) hq
    exact ho.trans ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hp hq

private theorem bound_size {x : Bits} {i : PrecedenceTimeLagMakespanInstance}
    (hx : bitDecode x = some i) : i.2.2.2.size ≤ x.length + 1 := by
  obtain ⟨jobs, r, rfl, _, hr⟩ := decoded_pair_parts hx
  obtain ⟨edges, t, rfl, _, ht⟩ := decoded_pair_parts hr
  obtain ⟨lag, k, rfl, _, hk⟩ := decoded_pair_parts ht
  have h := length_normalizeNat_le k
  rw [normalizeNat_eq_encode_decode, nat_of_decode hk, BinaryNatEncoding.length_encodeNat] at h
  apply h.trans
  simp only [List.length_append, length_delimit]
  omega

private theorem schedule_encode_length {x : Bits} {i : PrecedenceTimeLagMakespanInstance}
    (hx : bitDecode x = some i) {σ : Job i → ℕ} (hk : ∀ j, σ j + 1 ≤ i.2.2.2) :
    (bitEncode (List.ofFn σ)).length ≤ x.length * (2 * (x.length + 1) + 1) := by
  refine (list_nat_encode_length_le (List.ofFn σ) (x.length + 1) ?_).trans ?_
  · intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact (Nat.size_le_size (by have := hk j; omega)).trans (bound_size hx)
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul_right _ (decoded_fst_list_length_le hx)

private theorem membership : precedenceTimeLagMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 2 * (Polynomial.X + 1) + 1),
    fun q => verify q.1 q.2, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PrecedenceTimeLagMakespanInstance) x with
  | none => simp [precedenceTimeLagMakespanDec, hx, verify]
  | some i =>
    simp only [precedenceTimeLagMakespanDec, hx, decide_eq_true_eq, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
    constructor
    · rintro ⟨hw, σ, hs, hl, hk⟩
      exact ⟨bitEncode (List.ofFn σ), schedule_encode_length hx hk,
        (verify_decode hx (bitDecode_bitEncode _)).mpr (checks_of_feasible hw hs hl hk)⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at hv
      | some ss => exact feasible_of_checks ((verify_decode hx hw).mp hv)

end Helpers

/-- **`1|prec(l); pᵢ = 1|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem precedenceTimeLagMakespan_mem_NP :
    precedenceTimeLagMakespanDec ∈ Cslib.Complexity.NP := by
  exact membership

end MetaMathlibExt.Complexity.NPComplete.PrecedenceTimeLagMakespan
