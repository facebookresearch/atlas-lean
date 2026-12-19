/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CubicalGraphRecognitionDefs

import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CUBICAL GRAPH RECOGNITION belongs to NP

The theorem `cubicalGraphRecognition_mem_NP` uses a certificate of cube labels for the
vertices that occur in the edge list. Only coordinates needed to distinguish those vertices
are retained.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicalGraphRecognition

section Helpers

open BitstringEncoding ComplexityTheory Computability Function
open Cslib.Complexity
open KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ
private abbrev Row := ℕ × Bits
private abbrev Certificate := ℕ × List Row

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  isPolyTime_dup.comp isPolyTime_fst

private def bitFrames : Bits → Bits :=
  scan (fun (_ : Unit) b => ((), [true, b, false])) (fun _ => []) ()

private theorem bitFrames_eq (x : Bits) : bitFrames x = bitEncode x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change [true, b, false] ++ bitFrames x = [true, b, false] ++ bitEncode x
    rw [ih]

private theorem polyBitFrames : IsPolyTime bitFrames := polyScan _ _ _

private def bitsEq (a b : Bits) : Bool :=
  all2 (fun _ p q => p.headD false == q.headD false) [] (bitFrames a) (bitFrames b)

private theorem polyBitsEq {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => bitsEq (a x) (b x)) :=
  polyAll2 (IsPolyTime.combine (· == ·)
    (polyHead (polyAfterFrame.comp polyFirstFrame))
    (polyHead (polyAfterFrame.comp polyAfterFrame)))
    (polyConst []) (ha.comp polyBitFrames) (hb.comp polyBitFrames)

private theorem bitsEq_iff (a b : Bits) : bitsEq a b = true ↔ a = b := by
  unfold bitsEq
  rw [bitFrames_eq, bitFrames_eq, all2_decode (bitDecode_bitEncode a)
    (bitDecode_bitEncode b) (Q := (· == ·))]
  · induction a generalizing b with
    | nil => cases b <;> simp
    | cons p a ih =>
      cases b with
      | nil => simp
      | cons q b =>
        simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
          List.all_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.cons.injEq]
        rw [← ih]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        tauto
  · intro x y p q hx hy
    rw [bool_eq_of_decode hx, bool_eq_of_decode hy]
    rfl

private def oneStep (q : Fin 3) (b : Bool) : Fin 3 × Bits :=
  (if b then ⟨min (q.val + 1) 2, by omega⟩ else q, [])

private def oneTrue (a : Bits) : Bool :=
  (scan oneStep (fun q => [q == 1]) 0 a).headD false

private theorem oneTrue_iff (a : Bits) : oneTrue a = true ↔ a.count true = 1 := by
  have hs (q : Fin 3) (l : Bits) :
      (scan oneStep (fun q => [q == 1]) q l).headD false = true ↔
        q.val + l.count true = 1 := by
    induction l generalizing q with
    | nil => simp [scan, Fin.ext_iff]
    | cons b l ih =>
      cases b with
      | false => simpa [scan, oneStep] using ih q
      | true =>
        simp only [scan, oneStep, ↓reduceIte, List.nil_append, ih, List.count_cons,
          BEq.rfl, Nat.add_one]
        omega
  simpa [oneTrue] using hs 0 a

private def adjacentRows (a b : Bits) : Bool := oneTrue (List.zipWith xor a b)

private theorem polyAdjacentRows {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => adjacentRows (a s) (b s)) :=
  ((polyPair ha hb).comp ZipXor.isPolyTime_zipWith_xor).comp
    (polyHead (polyScan oneStep (fun q => [q == 1]) 0))

private def endpointOK (n e : Bits) : Bool :=
  let u := decodeNat (firstFrame e)
  let v := decodeNat (afterFrame e)
  decide (u < decodeNat n) && decide (v < decodeNat n) && !decide (u = v)

private theorem polyEndpointOK :
    IsPolyTime (fun s => endpointOK (firstFrame s) (afterFrame s)) :=
  let hu := polyAfterFrame.comp polyFirstFrame
  let hv := polyAfterFrame.comp polyAfterFrame
  (IsPolyTime.combine Bool.and (polyNatLt hu polyFirstFrame)
    (polyNatLt hv polyFirstFrame)).combine Bool.and (polyNotB (polyNatEq hu hv))

private def sameEdge (e f : Bits) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame f)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame f))

private def edgePairOK (e f : Bits) : Bool :=
  (!sameEdge e f || bitsEq e f) &&
    !(decide (decodeNat (firstFrame e) = decodeNat (afterFrame f)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame f)))

private theorem polyEdgePairOK :
    IsPolyTime (fun s => edgePairOK (firstFrame s) (afterFrame s)) := by
  have heu := polyFirstFrame.comp polyFirstFrame
  have hev := polyFirstFrame.comp polyAfterFrame
  have hfu := polyAfterFrame.comp polyFirstFrame
  have hfv := polyAfterFrame.comp polyAfterFrame
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.or
      (polyNotB (IsPolyTime.combine Bool.and (polyNatEq heu hfu) (polyNatEq hev hfv)))
      (polyBitsEq polyFirstFrame polyAfterFrame))
    (polyNotB (IsPolyTime.combine Bool.and (polyNatEq heu hfv) (polyNatEq hev hfu)))

-- Check raw multiplicities, then compare decoded edges to catch duplicates with
-- distinct binary payloads. The same pairwise pass also rules out reversed edges.
private def instanceOK (x : Bits) : Bool :=
  (bitDecode (α := CubicalGraphRecognitionInstance) x).isSome &&
    allF endpointOK (firstFrame x) (afterFrame x) &&
    FrameCount.countCheck false (afterFrame x) [true, true] &&
    allF (fun es e => allF edgePairOK e es) (afterFrame x) (afterFrame x)

private theorem polyInstanceOK : IsPolyTime instanceOK := by
  have hpairs : IsPolyTime (fun s => allF edgePairOK (afterFrame s) (firstFrame s)) :=
    polyAllF polyEdgePairOK polyAfterFrame polyFirstFrame
  exact (IsPolyTime.combine Bool.and
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) _ polyId)
    (polyAllF polyEndpointOK polyFirstFrame polyAfterFrame)).combine Bool.and
    ((polyPair polyAfterFrame (polyConst [true, true])).comp
      (FrameCount.isPolyTime_countCheck false)) |>.combine Bool.and
    (polyAllF hpairs polyAfterFrame polyAfterFrame)

private theorem nat_field {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
    decodeNat x = n := Option.some.inj h

private theorem edge_fields {x : Bits} {e : Edge} (h : bitDecode x = some e) :
    decodeNat (firstFrame x) = e.1 ∧ decodeNat (afterFrame x) = e.2 :=
  ⟨nat_field (decode_pair_fields h).1, nat_field (decode_pair_fields h).2⟩

private theorem countCheck_false {bs : List Bits} :
    FrameCount.countCheck false (bs.map delimit).flatten [true, true] = true ↔ bs.Nodup := by
  rw [List.nodup_iff_count_le_one]
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true,
    List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not]
  constructor
  · intro h b
    by_cases hb : b ∈ bs
    · have := h b hb
      omega
    · simp [List.count_eq_zero_of_not_mem hb]
  · intro h b _
    have := h b
    omega

private theorem instanceOK_iff (x : Bits) :
    instanceOK x = true ↔ ∃ i : CubicalGraphRecognitionInstance,
      bitDecode x = some i ∧ WellFormed i := by
  cases hd : bitDecode (α := CubicalGraphRecognitionInstance) x with
  | none => simp [instanceOK, hd]
  | some i =>
    obtain ⟨n, es⟩ := i
    obtain ⟨hn, he⟩ := decode_pair_fields hd
    have hends : allF endpointOK (firstFrame x) (afterFrame x) =
        es.all (fun e => decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2)) :=
      allF_decode he (fun b e hb => by
        obtain ⟨hu, hv⟩ := edge_fields hb
        simp [endpointOK, hu, hv, nat_field hn])
    change (undelimitBlocks (afterFrame x)).bind (List.mapM bitDecode) = some es at he
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp he
    have hraw := blocks_decode_sound hb
    let decodeEdge (b : Bits) : Edge := (decodeNat (firstFrame b), decodeNat (afterFrame b))
    have hmap : es = bs.map decodeEdge := by
      have hforall : ∀ {bs : List Bits} {es : List Edge},
          List.Forall₂ (fun b e => bitDecode b = some e) bs es → es = bs.map decodeEdge := by
        intro bs es hf
        induction hf with
        | nil => rfl
        | cons h _ ih =>
          have hp := edge_fields h
          simp [ih, decodeEdge, hp.1, hp.2]
      exact hforall (List.mapM_eq_some_iff_forall₂.mp hm)
    have hpairs : allF (fun es e => allF edgePairOK e es) (afterFrame x) (afterFrame x) = true ↔
        (Set.InjOn decodeEdge {b | b ∈ bs}) ∧
        ∀ e ∈ es, (e.2, e.1) ∉ es := by
      simp only [allF, hb, List.all_eq_true]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          have h' := (Bool.and_eq_true_iff.mp (h a ha b hb)).1
          have heq : sameEdge a b = true := by
            simpa [sameEdge, decodeEdge] using hab
          exact (bitsEq_iff a b).mp (by simpa [heq] using h')
        · intro e he hrev
          rw [hmap, List.mem_map] at he hrev
          obtain ⟨a, ha, rfl⟩ := he
          obtain ⟨b, hb, he⟩ := hrev
          have h' := (Bool.and_eq_true_iff.mp (h a ha b hb)).2
          simp [decodeEdge] at he
          simp [he.1, he.2] at h'
      · rintro ⟨hi, hr⟩ a ha b hb
        apply Bool.and_eq_true_iff.mpr
        constructor
        · by_cases h : sameEdge a b = true
          · have heq : decodeEdge a = decodeEdge b := by simpa [sameEdge, decodeEdge] using h
            rw [hi ha hb heq]
            simp [(bitsEq_iff b b).mpr rfl]
          · cases h' : sameEdge a b <;> simp_all
        · have hn := hr (decodeEdge a) (hmap ▸ List.mem_map_of_mem ha)
          have he : decodeEdge b ≠ ((decodeEdge a).2, (decodeEdge a).1) := by
            intro h
            apply hn
            rw [← h, hmap]
            exact List.mem_map_of_mem hb
          by_cases hu : decodeNat (firstFrame a) = decodeNat (afterFrame b)
          · simp only [hu, decide_true, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]
            intro hv
            exact he (Prod.ext hv.symm hu.symm)
          · simp [hu]
    simp only [instanceOK, hd, Option.isSome_some, true_and, Bool.and_eq_true,
      Option.some.injEq, exists_eq_left']
    rw [hends, hpairs, hraw, countCheck_false]
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, WellFormed]
    rw [show es.Nodup ↔ bs.Nodup ∧ Set.InjOn decodeEdge {b | b ∈ bs} by
      rw [hmap]
      exact ⟨fun h => ⟨h.of_map _, List.inj_on_of_nodup_map h⟩,
        fun ⟨hn, hi⟩ => hn.map_on (fun a ha b hb => hi ha hb)⟩]
    simp only [and_assoc, forall_and]
    tauto

private theorem polyUnframe : IsPolyTime unframeBits := polyBlocks _ _ _

private theorem unframe_decode {x : Bits} {a : Bits} (h : bitDecode x = some a) :
    unframeBits x = a := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = _ at h
  obtain ⟨bs, hb, ha⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb]
  have hf := List.mapM_eq_some_iff_forall₂.mp ha
  clear h ha hb
  induction hf with
  | nil => exact unframeBits_encode []
  | cons h _ ih =>
    rw [bool_eq_of_decode h]
    change unframeBits (delimit [_] ++ _) = _
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    rfl

private def validRow (d r : Bits) : Bool := frameCountEq d (afterFrame r)

private def rowPairOK (r t : Bits) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame t)) ==
    bitsEq (unframeBits (afterFrame r)) (unframeBits (afterFrame t))

private def finishesEdge (ctx t : Bits) : Bool :=
  let e := firstFrame ctx
  let r := afterFrame ctx
  decide (decodeNat (afterFrame e) = decodeNat (firstFrame t)) &&
    adjacentRows (unframeBits (afterFrame r)) (unframeBits (afterFrame t))

private def starts (ctx r : Bits) : Bool :=
  let e := firstFrame ctx
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame r)) &&
    anyF finishesEdge (delimit e ++ r) (afterFrame ctx)

private def covers (rs e : Bits) : Bool := anyF starts (delimit e ++ rs) rs

private def certificateOK (x w : Bits) : Bool :=
  let rs := afterFrame w
  (bitDecode (α := Certificate) w).isSome &&
    allF validRow (firstFrame w) rs &&
    allF (fun c r => allF rowPairOK r c) rs rs &&
    allF covers rs (afterFrame x)

private theorem polyCertificateOK :
    IsPolyTime (fun s => certificateOK (firstFrame s) (afterFrame s)) := by
  have hrow : IsPolyTime fun s => rowPairOK (firstFrame s) (afterFrame s) :=
    IsPolyTime.combine (· == ·)
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyBitsEq ((polyFirstFrame.comp polyAfterFrame).comp polyUnframe)
        ((polyAfterFrame.comp polyAfterFrame).comp polyUnframe))
  have hm : IsPolyTime fun s => finishesEdge (firstFrame s) (afterFrame s) :=
    IsPolyTime.combine Bool.and
      (polyNatEq ((polyFirstFrame.comp polyFirstFrame).comp polyAfterFrame)
        (polyAfterFrame.comp polyFirstFrame))
      (polyAdjacentRows
        ((polyFirstFrame.comp polyAfterFrame).comp (polyAfterFrame.comp polyUnframe))
        ((polyAfterFrame.comp polyAfterFrame).comp polyUnframe))
  have hs : IsPolyTime fun s => starts (firstFrame s) (afterFrame s) :=
    IsPolyTime.combine Bool.and
      (polyNatEq ((polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame)
        (polyAfterFrame.comp polyFirstFrame))
      (polyAnyF hm (polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
        (polyFirstFrame.comp polyAfterFrame))
  have hc : IsPolyTime fun s => covers (firstFrame s) (afterFrame s) :=
    polyAnyF hs (polyPack polyAfterFrame polyFirstFrame) polyFirstFrame
  have hrs := polyAfterFrame.comp polyAfterFrame
  have hpairs : IsPolyTime (fun s => allF rowPairOK (afterFrame s) (firstFrame s)) :=
    polyAllF hrow polyAfterFrame polyFirstFrame
  exact (IsPolyTime.combine Bool.and
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_list polyDecodable_bool))) _ polyAfterFrame)
    (polyAllF (P := validRow)
      (polyFrameCountEq polyFirstFrame (polyAfterFrame.comp polyAfterFrame))
      (polyAfterFrame.comp polyFirstFrame) hrs)).combine Bool.and
    (polyAllF (P := fun c r => allF rowPairOK r c) hpairs hrs hrs) |>.combine Bool.and
    (polyAllF hc hrs (polyFirstFrame.comp polyAfterFrame))

private def verify (q : Bits × Bits) : Bool :=
  instanceOK q.1 && certificateOK q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  let input (s : Bits) := unframeBits (firstFrame s)
  let witness (s : Bits) := unframeBits (afterFrame s)
  have hx : IsPolyTime input := polyFirstFrame.comp polyUnframe
  have hw : IsPolyTime witness := polyAfterFrame.comp polyUnframe
  have hc : IsPolyTime (fun s => certificateOK (input s) (witness s)) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hx hw).comp polyCertificateOK
  apply polyEncoded ((IsPolyTime.combine Bool.and (hx.comp polyInstanceOK) hc).comp
    isPolyTime_singleton)
  rintro ⟨x, w⟩
  let s := delimit (bitEncode x) ++ bitEncode w
  change [instanceOK (input s) && certificateOK (input s) (witness s)] = [verify (x, w)]
  simp [verify, s, input, witness, unframeBits_encode]

private def ValidCertificate (es : List Edge) (d : ℕ) (rs : List Row) : Prop :=
  (∀ r ∈ rs, r.2.length = d) ∧
    (∀ r ∈ rs, ∀ t ∈ rs, r.1 = t.1 ↔ r.2 = t.2) ∧
    ∀ e ∈ es, ∃ a b : Bits, (e.1, a) ∈ rs ∧ (e.2, b) ∈ rs ∧ adjacentRows a b = true

private theorem row_fields {x : Bits} {r : Row} (h : bitDecode x = some r) :
    decodeNat (firstFrame x) = r.1 ∧ unframeBits (afterFrame x) = r.2 :=
  ⟨nat_field (decode_pair_fields h).1, unframe_decode (decode_pair_fields h).2⟩

private theorem rowPairOK_decode {x y : Bits} {r t : Row}
    (hx : bitDecode x = some r) (hy : bitDecode y = some t) :
    rowPairOK x y = true ↔ (r.1 = t.1 ↔ r.2 = t.2) := by
  obtain ⟨hxr, hxs⟩ := row_fields hx
  obtain ⟨hyr, hys⟩ := row_fields hy
  simp only [rowPairOK, hxr, hxs, hyr, hys, beq_iff_eq]
  rw [Bool.eq_iff_iff]
  simp [bitsEq_iff]

private theorem covers_decode {rs : List Row} {c e : Bits} {p : Edge}
    (hr : bitDecode c = some rs) (he : bitDecode e = some p) :
    covers c e = true ↔ ∃ a b : Bits, (p.1, a) ∈ rs ∧ (p.2, b) ∈ rs ∧
      adjacentRows a b = true := by
  obtain ⟨hu, hv⟩ := edge_fields he
  have hmatch (r : Row) {s : Bits} (hs : bitDecode s = some r) :
      anyF finishesEdge (delimit e ++ s) c =
        rs.any (fun t => decide (p.2 = t.1) && adjacentRows r.2 t.2) :=
    anyF_decode hr (fun x t ht => by
      obtain ⟨h1, h2⟩ := row_fields ht
      simp [finishesEdge, hv, h1, h2, (row_fields hs).2])
  unfold covers
  rw [anyF_decode hr (Q := fun r => decide (p.1 = r.1) &&
    rs.any (fun t => decide (p.2 = t.1) && adjacentRows r.2 t.2))]
  · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨u, a⟩, ha, rfl, ⟨⟨v, b⟩, hb, rfl, hab⟩⟩
      exact ⟨a, b, ha, hb, hab⟩
    · rintro ⟨a, b, ha, hb, hab⟩
      exact ⟨(p.1, a), ha, rfl, (p.2, b), hb, rfl, hab⟩
  · intro s r hs
    simp [starts, hu, (row_fields hs).1, hmatch r hs]

private theorem certificateOK_iff {x w : Bits} {i : CubicalGraphRecognitionInstance}
    (hx : bitDecode x = some i) :
    certificateOK x w = true ↔ ∃ d rs, bitDecode (α := Certificate) w = some (d, rs) ∧
      ValidCertificate i.2 d rs := by
  cases hw : bitDecode (α := Certificate) w with
  | none => simp [certificateOK, hw]
  | some cert =>
    obtain ⟨d, rs⟩ := cert
    obtain ⟨hd, hrs⟩ := decode_pair_fields hw
    have hes := (decode_pair_fields hx).2
    have hlen : allF validRow (firstFrame w) (afterFrame w) =
        rs.all (fun r => decide (r.2.length = d)) :=
      allF_decode hrs (fun b r hb => by
        simp [validRow, frameCountEq_decode (decode_pair_fields hb).2, nat_field hd])
    have hpair : allF (fun c r => allF rowPairOK r c) (afterFrame w) (afterFrame w) =
        rs.all (fun r => rs.all fun t => decide (r.1 = t.1 ↔ r.2 = t.2)) :=
      allF_decode hrs (fun b r hb =>
        allF_decode hrs (fun c t hc => by
          rw [Bool.eq_iff_iff, decide_eq_true_eq, rowPairOK_decode hb hc]))
    classical
    have hcovers : allF covers (afterFrame w) (afterFrame x) = true ↔
        ∀ e ∈ i.2, ∃ a b : Bits, (e.1, a) ∈ rs ∧ (e.2, b) ∈ rs ∧
          adjacentRows a b = true := by
      rw [allF_decode hes (Q := fun e => decide (∃ a b : Bits,
        (e.1, a) ∈ rs ∧ (e.2, b) ∈ rs ∧ adjacentRows a b = true))]
      · simp [List.all_eq_true]
      · intro b e hb
        rw [Bool.eq_iff_iff, decide_eq_true_eq, covers_decode hrs hb]
    simp [certificateOK, hw, hlen, hpair, hcovers, ValidCertificate, List.all_eq_true, and_assoc]

private theorem adjacentRows_ofFn {d : ℕ} (f g : Fin d → Bool) :
    adjacentRows (List.ofFn f) (List.ofFn g) = true ↔ (SimpleGraph.hypercubeGraph d).Adj f g := by
  have hz {n : ℕ} (a b : Fin n → Bool) :
      List.zipWith xor (List.ofFn a) (List.ofFn b) = List.ofFn (fun j => xor (a j) (b j)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.ofFn_succ, List.zipWith_cons_cons]
      rw [ih]
  classical
  rw [adjacentRows, oneTrue_iff, hz, List.count_ofFn, Finset.card_eq_one,
    SimpleGraph.hypercubeGraph_adj]
  have hxor (a b : Bool) : xor a b = true ↔ a ≠ b := by cases a <;> cases b <;> decide
  constructor
  · rintro ⟨j, hj⟩
    have hk (k : Fin d) : f k ≠ g k ↔ k = j := by
      have h := Finset.ext_iff.mp hj k
      simpa [hxor] using h
    exact ⟨j, (hk j).mpr rfl, fun k => (hk k).mp⟩
  · rintro ⟨j, hj, huniq⟩
    refine ⟨j, Finset.ext fun k => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hxor]
    exact ⟨huniq k, fun h => h.symm ▸ hj⟩

private def active (es : List Edge) : Finset ℕ :=
  (es.flatMap fun e => [e.1, e.2]).toFinset

private theorem mem_active {es : List Edge} {v : ℕ} :
    v ∈ active es ↔ ∃ e ∈ es, v = e.1 ∨ v = e.2 := by
  simp [active, List.mem_flatMap]

private theorem active_card (es : List Edge) : (active es).card ≤ 2 * es.length := by
  have hlen (l : List Edge) : (l.flatMap fun e => [e.1, e.2]).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
        ih, Nat.mul_succ]
      omega
  exact (List.toFinset_card_le _).trans (hlen es).le

private theorem active_lt {i : CubicalGraphRecognitionInstance} (hw : WellFormed i)
    {v : ℕ} (hv : v ∈ active i.2) : v < i.1 := by
  obtain ⟨e, he, rfl | rfl⟩ := mem_active.mp hv
  · exact (hw.2 e he).1
  · exact (hw.2 e he).2.1

private theorem listed_adj {i : CubicalGraphRecognitionInstance} (hw : WellFormed i)
    {e : Edge} (he : e ∈ i.2) :
    (Graph i).Adj (⟨e.1, (hw.2 e he).1⟩ : Fin i.1) ⟨e.2, (hw.2 e he).2.1⟩ :=
  ⟨fun h => (hw.2 e he).2.2.1 (congrArg Fin.val h), Or.inl he⟩

private theorem sparseLabels (i : CubicalGraphRecognitionInstance) (hw : WellFormed i)
    (hf : CubicalGraphRecognitionFeasible i) :
    ∃ d ≤ (active i.2).card ^ 2, ∃ f : ↥(active i.2) → Fin d → Bool,
      Injective f ∧ ∀ (u v : ↥(active i.2)), (u.val, v.val) ∈ i.2 →
        (SimpleGraph.hypercubeGraph d).Adj (f u) (f v) := by
  classical
  obtain ⟨m, ⟨f⟩⟩ := hf
  let A := ↥(active i.2)
  let lift (v : A) : Fin i.1 := ⟨v.val, active_lt hw v.property⟩
  have hinj : Injective (fun v : A => f (lift v)) :=
    f.injective.comp (fun _ _ h => Subtype.ext (congrArg Fin.val h))
  -- Every edge's unique differing coordinate is selected by its two endpoints.
  let pairs := (Finset.univ : Finset (A × A)).filter fun p => p.1 ≠ p.2
  have hdiff (p : ↥pairs) : ∃ j : Fin m, f (lift p.val.1) j ≠ f (lift p.val.2) j := by
    have hne := (Finset.mem_filter.mp p.property).2
    exact Function.ne_iff.mp (fun h => hne (hinj h))
  let pick (p : ↥pairs) := Classical.choose (hdiff p)
  let used := Finset.univ.image pick
  let project (j : Fin used.card) : Fin m := (used.equivFin.symm j).val
  have hproject : Injective project :=
    Subtype.val_injective.comp used.equivFin.symm.injective
  have sep {u v : A} (h : u ≠ v) :
      ∃ j, f (lift u) (project j) ≠ f (lift v) (project j) := by
    let p : ↥pairs := ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    have hp : pick p ∈ used := Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
    refine ⟨used.equivFin ⟨pick p, hp⟩, ?_⟩
    simpa [project, pick, p] using Classical.choose_spec (hdiff p)
  refine ⟨used.card, ?_, fun v j => f (lift v) (project j), ?_, ?_⟩
  · calc
      used.card ≤ pairs.card := Finset.card_image_le.trans (by simp)
      _ ≤ (active i.2).card ^ 2 := by
        simpa [A, pow_two] using Finset.card_filter_le
          (s := (Finset.univ : Finset (A × A))) (fun p => p.1 ≠ p.2)
  · intro u v h
    by_contra hn
    obtain ⟨j, hj⟩ := sep hn
    exact hj (congrFun h j)
  · intro u v he
    have hUV : (Graph i).Adj (lift u) (lift v) := listed_adj hw he
    rw [SimpleGraph.hypercubeGraph_adj]
    obtain ⟨_, _, huniq⟩ := (SimpleGraph.hypercubeGraph_adj _ _ _).mp (f.toHom.map_rel hUV)
    obtain ⟨k, hk⟩ := sep (fun h => hUV.ne (congrArg lift h))
    exact ⟨k, hk, fun l hl => hproject ((huniq _ hl).trans (huniq _ hk).symm)⟩

private theorem validCertificate_sound {i : CubicalGraphRecognitionInstance}
    {d : ℕ} {rs : List Row} (h : ValidCertificate i.2 d rs) :
    CubicalGraphRecognitionFeasible i := by
  classical
  have hex {v : ℕ} (hv : v ∈ active i.2) : ∃ b : Bits, (v, b) ∈ rs := by
    obtain ⟨e, he, rfl | rfl⟩ := mem_active.mp hv <;>
      obtain ⟨a, b, ha, hb, _⟩ := h.2.2 e he
    · exact ⟨a, ha⟩
    · exact ⟨b, hb⟩
  let row (v : ↥(active i.2)) := Classical.choose (hex v.property)
  have hmem (v : ↥(active i.2)) : (v.val, row v) ∈ rs := Classical.choose_spec (hex v.property)
  have hlen (v : ↥(active i.2)) : (row v).length = d := h.1 _ (hmem v)
  let core (v : ↥(active i.2)) (j : Fin d) : Bool :=
    (row v)[j.val]'(by rw [hlen v]; exact j.isLt)
  have hof (v : ↥(active i.2)) : List.ofFn (core v) = row v := by
    apply List.ext_getElem
    · simp [hlen v]
    · intro k hk _
      simp [core]
  have hinj : Injective core := by
    intro u v huv
    apply Subtype.ext
    exact (h.2.1 _ (hmem u) _ (hmem v)).mpr (by rw [← hof u, ← hof v, huv])
  -- Allocate an extra coordinate for each isolated vertex in the embedding.
  -- These coordinates are absent from the certificate.
  let f (u : Fin i.1) : Fin (d + i.1) → Bool :=
    Fin.addCases (if hu : u.val ∈ active i.2 then core ⟨u.val, hu⟩ else fun _ => false)
      (fun j => decide (u = j ∧ u.val ∉ active i.2))
  have left (u : Fin i.1) (hu : u.val ∈ active i.2) (j : Fin d) :
      f u (Fin.castAdd i.1 j) = core ⟨u.val, hu⟩ j := by simp [f, hu]
  have right (u : Fin i.1) (j : Fin i.1) :
      f u (Fin.natAdd d j) = decide (u = j ∧ u.val ∉ active i.2) := by simp [f]
  have inj : Injective f := by
    intro u v huv
    by_cases hu : u.val ∈ active i.2
    · by_cases hv : v.val ∈ active i.2
      · apply Fin.ext
        exact congrArg Subtype.val (hinj (funext fun j => by
          simpa only [left u hu, left v hv] using congrFun huv (Fin.castAdd i.1 j)))
      · have he := congrFun huv (Fin.natAdd d v)
        simp [right, hu, hv] at he
    · have he := congrFun huv (Fin.natAdd d u)
      have he' : decide (v = u ∧ v.val ∉ active i.2) = true := by
        simpa [right, hu] using he.symm
      exact (of_decide_eq_true he').1.symm
  have adj (u v : Fin i.1) (he : (u.val, v.val) ∈ i.2) :
      (SimpleGraph.hypercubeGraph (d + i.1)).Adj (f u) (f v) := by
    have hu := mem_active.mpr ⟨(u.val, v.val), he, Or.inl rfl⟩
    have hv := mem_active.mpr ⟨(u.val, v.val), he, Or.inr rfl⟩
    obtain ⟨a, b, ha, hb, hab⟩ := h.2.2 _ he
    have hea : row ⟨u.val, hu⟩ = a := (h.2.1 _ (hmem ⟨u.val, hu⟩) _ ha).mp rfl
    have heb : row ⟨v.val, hv⟩ = b := (h.2.1 _ (hmem ⟨v.val, hv⟩) _ hb).mp rfl
    have hc : (SimpleGraph.hypercubeGraph d).Adj (core ⟨u.val, hu⟩) (core ⟨v.val, hv⟩) := by
      apply (adjacentRows_ofFn _ _).mp
      rwa [hof, hof, hea, heb]
    rw [SimpleGraph.hypercubeGraph_adj] at hc ⊢
    obtain ⟨j, hj, huniq⟩ := hc
    refine ⟨Fin.castAdd i.1 j, by simpa only [left u hu, left v hv] using hj, ?_⟩
    refine Fin.addCases (fun k hk => ?_) (fun k hk => ?_)
    · exact congrArg (Fin.castAdd i.1) (huniq k (by simpa only [left u hu, left v hv] using hk))
    · simp [right, hu, hv] at hk
  refine ⟨d + i.1, ⟨⟨⟨f, ?_⟩, inj⟩⟩⟩
  intro u v huv
  change u ≠ v ∧ ((u.val, v.val) ∈ i.2 ∨ (v.val, u.val) ∈ i.2) at huv
  exact huv.2.elim (adj u v) (fun h => (adj v u h).symm)

private theorem encodeRows_length (rs : List Row) (s d : ℕ)
    (h : ∀ r ∈ rs, r.1.size ≤ s ∧ r.2.length = d) :
    (bitEncode rs).length ≤ rs.length * (4 * s + 6 * d + 3) := by
  induction rs with
  | nil =>
    change 0 ≤ 0 * _
    exact Nat.zero_le _
  | cons r rs ih =>
    have hr := h r (List.mem_cons_self)
    have ht := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    change (delimit (delimit (bitEncode r.1) ++ bitEncode r.2) ++ bitEncode rs).length ≤ _
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      length_bitEncode_bits, hr.2]
    omega

private noncomputable def witnessBound : Polynomial ℕ := Polynomial.C 100 * (Polynomial.X + 1) ^ 3

private theorem witness_complete {x : Bits} {i : CubicalGraphRecognitionInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : CubicalGraphRecognitionFeasible i) :
    ∃ w, w.length ≤ witnessBound.eval x.length ∧ certificateOK x w = true := by
  classical
  obtain ⟨d, hd, f, hinj, hadj⟩ := sparseLabels i hw hf
  let row (v : ↥(active i.2)) : Row := (v.val, List.ofFn (f v))
  let rs := (active i.2).attach.toList.map row
  have hrows {r : Row} : r ∈ rs ↔ ∃ v, row v = r := by simp [rs]
  have hvalid : ValidCertificate i.2 d rs := by
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨v, rfl⟩ := hrows.mp hr
      simp [row]
    · intro r hr t ht
      obtain ⟨u, rfl⟩ := hrows.mp hr
      obtain ⟨v, rfl⟩ := hrows.mp ht
      change u.val = v.val ↔ List.ofFn (f u) = List.ofFn (f v)
      constructor
      · intro h
        rw [show u = v from Subtype.ext h]
      · intro h
        exact congrArg Subtype.val (hinj (List.ofFn_injective h))
    · intro e he
      let u : ↥(active i.2) := ⟨e.1, mem_active.mpr ⟨e, he, Or.inl rfl⟩⟩
      let v : ↥(active i.2) := ⟨e.2, mem_active.mpr ⟨e, he, Or.inr rfl⟩⟩
      exact ⟨(row u).2, (row v).2, hrows.mpr ⟨u, rfl⟩, hrows.mpr ⟨v, rfl⟩,
        (adjacentRows_ofFn _ _).mpr (hadj u v he)⟩
  have hes := decoded_snd_list_length_le hx
  have ha := (active_card i.2).trans (Nat.mul_le_mul_left 2 hes)
  have hdim : d ≤ 4 * x.length ^ 2 := by
    calc
      d ≤ (active i.2).card ^ 2 := hd
      _ ≤ (2 * x.length) ^ 2 := Nat.pow_le_pow_left ha 2
      _ = _ := by ring
  have hn : i.1.size ≤ x.length + 1 := by
    obtain ⟨p, s, hxs, hp, _⟩ := decoded_pair_parts hx
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, nat_field hp,
      BinaryNatEncoding.length_encodeNat] at h
    simp only [hxs, List.length_append, length_delimit]
    omega
  have henc := encodeRows_length rs (x.length + 1) d (fun r hr => by
    obtain ⟨v, rfl⟩ := hrows.mp hr
    exact ⟨(Nat.size_le_size (active_lt hw v.property).le).trans hn, by simp [row]⟩)
  have hnum : rs.length ≤ 2 * x.length := by simpa [rs] using ha
  refine ⟨bitEncode ((d, rs) : Certificate), ?_,
    (certificateOK_iff hx).mpr ⟨d, rs, bitDecode_bitEncode _, hvalid⟩⟩
  have hsum := Nat.mul_le_mul hnum
    (show 4 * (x.length + 1) + 6 * d + 3 ≤ 4 * (x.length + 1) + 6 * (4 * x.length ^ 2) + 3
      by omega)
  have hsize : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  change (delimit (bitEncode d) ++ bitEncode rs).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
    witnessBound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  nlinarith [henc.trans hsum, Nat.zero_le (x.length ^ 3), Nat.zero_le (x.length ^ 2)]

end Helpers

/-- **CUBICAL GRAPH RECOGNITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem cubicalGraphRecognition_mem_NP :
    cubicalGraphRecognitionDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨witnessBound, verify, polyVerify, fun x => ?_⟩
  constructor
  · intro hx
    cases hd : BitstringEncoding.bitDecode (α := CubicalGraphRecognitionInstance) x with
    | none => simp [cubicalGraphRecognitionDec, hd] at hx
    | some i =>
      have h : WellFormed i ∧ CubicalGraphRecognitionFeasible i := by
        simpa [cubicalGraphRecognitionDec, hd] using hx
      obtain ⟨w, hw, hc⟩ := witness_complete hd h.1 h.2
      have hi := (instanceOK_iff x).mpr ⟨i, hd, h.1⟩
      exact ⟨w, hw, by simp [verify, hi, hc]⟩
  · rintro ⟨w, _, hw⟩
    have h : instanceOK x = true ∧ certificateOK x w = true := Bool.and_eq_true_iff.mp hw
    obtain ⟨i, hd, hi⟩ := (instanceOK_iff x).mp h.1
    obtain ⟨d, rs, _, hc⟩ := (certificateOK_iff hd).mp h.2
    simpa [cubicalGraphRecognitionDec, hd, hi] using validCertificate_sound (d := d) (rs := rs) hc

end MetaMathlibExt.Complexity.NPComplete.CubicalGraphRecognition
