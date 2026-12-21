/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesMakespanDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Membership of two-machine multipurpose-machine makespan scheduling in NP

* `multipurposeParallelTwoMachinesMakespan_mem_NP`

The certificate lists, for every job in order, its one-based index, its machine, its processing
time, its start time and its completion time. A polynomial-time verifier checks these rows
against the instance with framed-list loops on the raw bitstrings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesMakespan

open MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation IsMPMJobShopSchedule eligible opLength)
open BitstringEncoding
open Computability (decodeNat encodeNat)
open Cslib.Complexity (IsPolyTime)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (ssCheck)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan

section Helpers

private theorem single_operation {i : MPMJobShopInstance} (hw : WellFormed i)
    (j : Fin i.2.1.length) : (i.2.1.get j).length = 1 :=
  hw.2 _ (List.get_mem _ _)

/-! Arithmetic checks on raw binary fields -/

private abbrev Bits := List Bool

private def sumCheck (as : List Bits) (c : Bits) : Bool :=
  ssCheck (delimit (normalizeNat c) ++ as.flatMap (delimit ∘ normalizeNat))
    (List.replicate as.length true)

private theorem pick_all (as : List ℕ) :
    Cslib.Complexity.Karp.SSVerify.pick as (List.replicate as.length true) = as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp [Cslib.Complexity.Karp.SSVerify.pick, List.replicate_succ, ih]

private theorem sumCheck_spec (as : List Bits) (c : Bits) :
    sumCheck as c = true ↔ (as.map decodeNat).sum = decodeNat c := by
  have he : delimit (normalizeNat c) ++ as.flatMap (delimit ∘ normalizeNat) =
      encodeSS (as.map decodeNat) (decodeNat c) := by
    simp [encodeSS, normalizeNat_eq_encode_decode, List.flatMap_map, Function.comp_def]
  unfold sumCheck
  rw [he, Cslib.Complexity.Karp.SSVerify.ssCheck_encode, ← List.length_map (f := decodeNat),
    pick_all]

private theorem polySumCheck {as : List (Bits → Bits)} (ha : ∀ f ∈ as, IsPolyTime f)
    {c : Bits → Bits} (hc : IsPolyTime c) :
    IsPolyTime fun s => sumCheck (as.map (· s)) (c s) := by
  have frame {f : Bits → Bits} (hf : IsPolyTime f) :
      IsPolyTime fun s => delimit (normalizeNat (f s)) :=
    (hf.comp isPolyTime_normalizeNat).comp polyDelimit
  have fields : IsPolyTime fun s => (as.map (· s)).flatMap (delimit ∘ normalizeNat) := by
    induction as with
    | nil => exact polyConst []
    | cons f fs ih =>
      exact polyAppend (frame (ha f (by simp))) (ih (fun g hg => ha g (by simp [hg])))
  simpa only [sumCheck, List.length_map, Function.comp_def] using
    (polyPair (polyAppend (frame hc) fields)
      (polyConst (List.replicate as.length true))).comp isPolyTime_ssCheck

private theorem polySum2 {a b c : Bits → Bits} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => sumCheck [a s, b s] (c s) :=
  polySumCheck (as := [a, b]) (by simpa using And.intro ha hb) hc

private theorem decode_nat {x : List Bool} {n : ℕ} (h : bitDecode x = some n) :
    decodeNat x = n :=
  Option.some.inj h

private theorem nat_size_of_decode {x : List Bool} {n : ℕ} (h : bitDecode x = some n) :
    n.size ≤ x.length + 1 := by
  rw [← decode_nat h, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le x

private theorem first_length_le (s : List Bool) : (firstFrame s).length ≤ s.length := by
  have := length_frames s
  omega

private theorem bAny_iff {α : Type} {f : α → Bool} {l : List α} :
    l.any f = true ↔ ∃ a ∈ l, f a = true :=
  List.any_eq_true

private theorem bAll_iff {α : Type} {f : α → Bool} {l : List α} :
    l.all f = true ↔ ∀ a ∈ l, f a = true :=
  List.all_eq_true

/-! The certificate and its verifier -/

-- Each row records the one-based job index, machine, processing time, start, and completion.
private abbrev Row := List ℕ
private abbrev Certificate := List Row

private def value (k : ℕ) (r : Row) : ℕ :=
  r[k]?.getD 0

private def fieldAt (k : ℕ) (x : Bits) : Bits :=
  frameAt (encodeNat k) x

private theorem fieldAt_spec {x : Bits} {r : Row} (hr : bitDecode x = some r) (k : ℕ) :
    bitDecode (fieldAt k x) = some (value k r) := by
  by_cases hk : k < r.length
  · have hs := frameAt_decode hr (j := encodeNat k) (by simpa using hk)
    simpa [fieldAt, value, List.getElem?_eq_getElem hk] using hs
  · change (undelimitBlocks x).bind (List.mapM bitDecode) = some r at hr
    obtain ⟨ps, hp, hd⟩ := Option.bind_eq_some_iff.mp hr
    have hlen := length_eq_of_mapM_eq_some bitDecode hd
    have hk' : ps.length ≤ k := by omega
    simp [fieldAt, frameAt, hp, value, List.getElem?_eq_none (by omega : r.length ≤ k),
      List.getElem?_eq_none hk']
    rfl

private def eqNat (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)
private def leNat (a b : Bits) : Bool := !(decide (decodeNat b < decodeNat a))

private theorem polyLeNat {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => leNat (a s) (b s) :=
  polyNotB (polyNatLt hb ha)

private theorem polyFieldAt {f : Bits → Bits} (hf : IsPolyTime f) (k : ℕ) :
    IsPolyTime fun s => fieldAt k (f s) :=
  polyFrameAt (polyConst (encodeNat k)) hf

private def fits (p q : Bits) : Bool :=
  eqNat (fieldAt 0 p) (fieldAt 0 q) ||
    !eqNat (fieldAt 1 p) (fieldAt 1 q) ||
    eqNat (fieldAt 2 p) [] || eqNat (fieldAt 2 q) [] ||
    leNat (fieldAt 4 p) (fieldAt 3 q) || leNat (fieldAt 4 q) (fieldAt 3 p)

private def rowCheck (K r : Bits) : Bool :=
  !eqNat (fieldAt 0 r) [] &&
    sumCheck [fieldAt 2 r, fieldAt 3 r] (fieldAt 4 r) &&
    leNat (fieldAt 4 r) K

private def jobCheck (m j r : Bits) : Bool :=
  let o := firstFrame j
  let ms := afterFrame o
  frameCountEq [true] j &&
    eqNat (firstFrame o) (fieldAt 2 r) &&
    anyF eqNat (fieldAt 1 r) ms &&
    allF (fun c k => leNat [true] k && leNat k c) m ms

private def adjacentCheck (_ p q : Bits) : Bool :=
  eqNat (fieldAt 0 q) [] || sumCheck [fieldAt 0 p, [true]] (fieldAt 0 q)

private def sentinel : Row := [0]

private def checkRaw (x w : Bits) : Bool :=
  let m := firstFrame x
  let jobs := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  eqNat m [false, true] &&
    all2 jobCheck m jobs w &&
    allF rowCheck K w &&
    allF (fun context r => allF fits r context) w w &&
    all2 adjacentCheck [] (bitEncode [sentinel] ++ w) (w ++ bitEncode [sentinel])

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := MPMJobShopInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem polyRowCheck : IsPolyTime fun s => rowCheck (firstFrame s) (afterFrame s) := by
  let a := polyFieldAt polyAfterFrame
  exact combine Bool.and
    (combine Bool.and (polyNotB (polyNatEq (a 0) (polyConst [])))
      (polySum2 (a 2) (a 3) (a 4)))
    (polyLeNat (a 4) polyFirstFrame)

private theorem polyJobCheck :
    IsPolyTime fun s => jobCheck (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  let f := polyFirstFrame
  let a := polyAfterFrame
  let j := a.comp f
  let r := polyFieldAt (a.comp a)
  let o := j.comp f
  let ms := o.comp a
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and (polyFrameCountEq (polyConst [true]) j) (polyNatEq (o.comp f) (r 2)))
      (polyAnyF (polyNatEq f a) (r 1) ms))
    (polyAllF (combine Bool.and (polyLeNat (polyConst [true]) a) (polyLeNat a f)) f ms)

private theorem polyFits : IsPolyTime fun s => fits (firstFrame s) (afterFrame s) := by
  let p := polyFieldAt polyFirstFrame
  let q := polyFieldAt polyAfterFrame
  let z := polyConst []
  exact combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
    (combine Bool.or (polyNatEq (p 0) (q 0)) (polyNotB (polyNatEq (p 1) (q 1))))
    (polyNatEq (p 2) z)) (polyNatEq (q 2) z)) (polyLeNat (p 4) (q 3))) (polyLeNat (q 4) (p 3))

private theorem polyAdjacent :
    IsPolyTime fun s => adjacentCheck (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  let p := polyFieldAt (polyAfterFrame.comp polyFirstFrame)
  let q := polyFieldAt (polyAfterFrame.comp polyAfterFrame)
  exact combine Bool.or (polyNatEq (q 0) (polyConst []))
    (polySum2 (p 0) (polyConst [true]) (q 0))

private theorem polyCheckRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkRaw (x s) (w s) := by
  let f := polyFirstFrame
  let a := polyAfterFrame
  let m := hx.comp f
  let j := (hx.comp a).comp f
  let k := (hx.comp a).comp a
  let z := polyConst []
  have hpairs : IsPolyTime fun s => allF (fun context r => allF fits r context) (w s) (w s) :=
    polyAllF (P := fun c r => allF fits r c) (polyAllF (P := fits) polyFits a f) hw hw
  have hinit := polyAppend (polyConst (bitEncode [sentinel])) hw
  have hend := polyAppend hw (polyConst (bitEncode [sentinel]))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatEq m (polyConst [false, true])) (polyAll2 polyJobCheck m j hw))
      (polyAllF polyRowCheck k hw)) hpairs) (polyAll2 polyAdjacent z hinit hend)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hi : PolyDecodable MPMJobShopInstance :=
    polyDecodable_prod hn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod hn (polyDecodable_list hn))))
      hn)
  have hc : PolyDecodable Certificate := polyDecodable_list (polyDecodable_list hn)
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (polyCheckRaw hx hw)) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! Soundness and completeness of the schedule checks -/

private def Aligned {α β : Type} (P : α → β → Prop) (xs : List α) (ys : List β) : Prop :=
  xs.length = ys.length ∧ ∀ k (hx : k < xs.length) (hy : k < ys.length), P xs[k] ys[k]

private theorem all2_spec {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} {Q : α → β → Prop}
    {c x y : Bits} {xs : List α} {ys : List β}
    (hx : bitDecode x = some xs) (hy : bitDecode y = some ys)
    (h : ∀ a b u v, bitDecode a = some u → bitDecode b = some v →
      (P c a b = true ↔ Q u v)) :
    all2 P c x y = true ↔ Aligned Q xs ys := by
  classical
  rw [all2_decode (Q := fun u v => decide (Q u v)) hx hy]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bAll_iff, Aligned]
    constructor
    · rintro ⟨hlen, hgood⟩
      refine ⟨hlen, fun k hk₁ hk₂ => ?_⟩
      have hk : k < (xs.zip ys).length := by simpa using ⟨hk₁, hk₂⟩
      have hq := hgood (xs.zip ys)[k] (List.getElem_mem hk)
      simpa [List.getElem_zip] using hq
    · rintro ⟨hlen, hgood⟩
      refine ⟨hlen, fun p hp => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      have hk' : k < xs.length ∧ k < ys.length := by simpa using hk
      simpa [List.getElem_zip] using hgood k hk'.1 hk'.2
  · intro a b u v ha hb
    exact Bool.eq_iff_iff.mpr ((h a b u v ha hb).trans (by simp))

private theorem allF_spec {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {Q : α → Prop} {c x : Bits} {xs : List α} (hx : bitDecode x = some xs)
    (h : ∀ a u, bitDecode a = some u → (P c a = true ↔ Q u)) :
    allF P c x = true ↔ ∀ u ∈ xs, Q u := by
  classical
  rw [allF_decode (Q := fun u => decide (Q u)) hx]
  · simp only [bAll_iff, decide_eq_true_eq]
  · intro a u hu
    exact Bool.eq_iff_iff.mpr ((h a u hu).trans (by simp))

private theorem anyF_spec {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {Q : α → Prop} {c x : Bits} {xs : List α} (hx : bitDecode x = some xs)
    (h : ∀ a u, bitDecode a = some u → (P c a = true ↔ Q u)) :
    anyF P c x = true ↔ ∃ u ∈ xs, Q u := by
  classical
  rw [anyF_decode (Q := fun u => decide (Q u)) hx]
  · simp only [bAny_iff, decide_eq_true_eq]
  · intro a u hu
    exact Bool.eq_iff_iff.mpr ((h a u hu).trans (by simp))

private theorem decode_append {α : Type} [BitstringEncoding α]
    {x y : Bits} {xs ys : List α} (hx : bitDecode x = some xs) (hy : bitDecode y = some ys) :
    bitDecode (x ++ y) = some (xs ++ ys) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some xs at hx
  change (undelimitBlocks y).bind (List.mapM bitDecode) = some ys at hy
  obtain ⟨ps, hp, hxs⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨qs, hq, hys⟩ := Option.bind_eq_some_iff.mp hy
  rw [blocks_decode_sound hp, blocks_decode_sound hq]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [← List.flatten_append, ← List.map_append, undelimitBlocks_flatten_delimit]
  simp [List.mapM_append, hxs, hys]

private def JobMatch (m : ℕ) (j : List (ℕ × List ℕ)) (r : Row) : Prop :=
  ∃ ms : List ℕ, j = [(value 2 r, ms)] ∧ value 1 r ∈ ms ∧ ∀ k ∈ ms, 1 ≤ k ∧ k ≤ m

private def ValidRow (K : ℕ) (r : Row) : Prop :=
  value 0 r ≠ 0 ∧ value 2 r + value 3 r = value 4 r ∧ value 4 r ≤ K

private def Compatible (p q : Row) : Prop :=
  value 0 p = value 0 q ∨ value 1 p ≠ value 1 q ∨ value 2 p = 0 ∨ value 2 q = 0 ∨
    value 4 p ≤ value 3 q ∨ value 4 q ≤ value 3 p

private def Adjacent (p q : Row) : Prop :=
  value 0 q = 0 ∨ value 0 p + 1 = value 0 q

private theorem jobCheck_spec {m j r : Bits} {n : ℕ} {job : List (ℕ × List ℕ)} {row : Row}
    (hm : bitDecode m = some n) (hj : bitDecode j = some job) (hr : bitDecode r = some row) :
    jobCheck m j r = true ↔ JobMatch n job row := by
  unfold jobCheck
  rw [frameCountEq_decode hj]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases he : job.length = 1
  · obtain ⟨⟨p, ms⟩, rfl⟩ := List.length_eq_one_iff.mp he
    have ho : bitDecode (firstFrame j) = some (p, ms) := by
      change (undelimitBlocks j).bind (List.mapM bitDecode) = some [(p, ms)] at hj
      obtain ⟨ps, hps, hd⟩ := Option.bind_eq_some_iff.mp hj
      have hlen := length_eq_of_mapM_eq_some bitDecode hd
      obtain ⟨raw, rfl⟩ := List.length_eq_one_iff.mp hlen.symm
      rw [blocks_decode_sound hps]
      change bitDecode (firstFrame (delimit raw ++ [])) = _
      rw [firstFrame_delimit]
      cases hraw : bitDecode (α := ℕ × List ℕ) raw with
      | none => simp [hraw] at hd
      | some u => simpa [hraw] using hd
    obtain ⟨hp, hms⟩ := decode_pair_fields ho
    have hmem := anyF_spec (P := eqNat) (c := fieldAt 1 r) (Q := fun k => value 1 row = k) hms
      (fun _ _ h => by simp [eqNat, decode_nat (fieldAt_spec hr 1), decode_nat h])
    have hall := allF_spec (P := fun c k => leNat [true] k && leNat k c) (c := m)
      (Q := fun k => 1 ≤ k ∧ k ≤ n) hms
      (fun _ _ h => by
        simp only [leNat, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decode_nat hm, decode_nat h, show decodeNat [true] = 1 by rfl, Nat.not_lt])
    rw [hmem, hall]
    simp [JobMatch, eqNat, decode_nat hp, decode_nat (fieldAt_spec hr 2),
      show decodeNat [true] = 1 by rfl, eq_comm, and_assoc]
  · have hn : job.length ≠ decodeNat [true] := he
    simp only [hn, false_and, false_iff]
    rintro ⟨ms, rfl, _, _⟩
    exact he rfl

private theorem rowCheck_spec {c r : Bits} {K : ℕ} {row : Row} (hc : bitDecode c = some K)
    (hr : bitDecode r = some row) :
    rowCheck c r = true ↔ ValidRow K row := by
  simp [rowCheck, ValidRow, eqNat, leNat, sumCheck_spec, Bool.and_eq_true,
    decode_nat (fieldAt_spec hr _), decode_nat hc, show decodeNat [] = 0 by rfl, and_assoc]

private theorem fits_spec {p q : Bits} {l r : Row}
    (hp : bitDecode p = some l) (hq : bitDecode q = some r) :
    fits p q = true ↔ Compatible l r := by
  simp [fits, Compatible, eqNat, leNat, decode_nat (fieldAt_spec hp _),
    decode_nat (fieldAt_spec hq _), show decodeNat [] = 0 by rfl, or_assoc]

private theorem adjacentCheck_spec {c p q : Bits} {l r : Row}
    (hp : bitDecode p = some l) (hq : bitDecode q = some r) :
    adjacentCheck c p q = true ↔ Adjacent l r := by
  simp [adjacentCheck, Adjacent, eqNat, sumCheck_spec,
    decode_nat (fieldAt_spec hp _), decode_nat (fieldAt_spec hq _),
    show decodeNat [] = 0 by rfl, show decodeNat [true] = 1 by rfl]

private def Checks (i : MPMJobShopInstance) (rows : List Row) : Prop :=
  i.1 = 2 ∧ Aligned (JobMatch i.1) i.2.1 rows ∧
    (∀ r ∈ rows, ValidRow i.2.2 r) ∧ (∀ p ∈ rows, ∀ q ∈ rows, Compatible p q) ∧
    Aligned Adjacent (sentinel :: rows) (rows ++ [sentinel])

private theorem checkRaw_spec {x w : Bits} {i : MPMJobShopInstance} {rows : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rows) :
    checkRaw x w = true ↔ Checks i rows := by
  obtain ⟨hm, hjk⟩ := decode_pair_fields hx
  obtain ⟨hj, hk⟩ := decode_pair_fields hjk
  have hLeft : bitDecode (bitEncode [sentinel] ++ w) = some (sentinel :: rows) :=
    decode_append (bitDecode_bitEncode [sentinel]) hw
  have hRight : bitDecode (w ++ bitEncode [sentinel]) = some (rows ++ [sentinel]) :=
    decode_append hw (bitDecode_bitEncode [sentinel])
  have hJobs := all2_spec (P := jobCheck) (c := firstFrame x)
    (Q := JobMatch i.1) hj hw
    (fun _ _ _ _ d e => jobCheck_spec hm d e)
  have hRows := allF_spec (P := rowCheck) (c := afterFrame (afterFrame x))
    (Q := ValidRow i.2.2) hw (fun _ _ => rowCheck_spec hk)
  have hPairs := allF_spec (P := fun c r => allF fits r c) (c := w)
    (Q := fun r => ∀ q ∈ rows, Compatible r q) hw
    (fun _ _ d => allF_spec (P := fits) hw (fun _ _ e => fits_spec d e))
  have hAdj := all2_spec (P := adjacentCheck) (c := []) (Q := Adjacent) hLeft hRight
    (fun _ _ _ _ d e => adjacentCheck_spec d e)
  simp only [checkRaw, Checks, Bool.and_eq_true, hJobs, hRows, hPairs, hAdj,
    eqNat, decode_nat hm, show decodeNat [false, true] = 2 by rfl, decide_eq_true_eq, and_assoc]

private theorem aligned_tail {α β : Type} {P : α → β → Prop} {a : α} {b : β}
    {as : List α} {bs : List β} (h : Aligned P (a :: as) (b :: bs)) : Aligned P as bs := by
  refine ⟨by simpa using h.1, fun k ha hb => ?_⟩
  exact h.2 (k + 1) (by simpa using ha) (by simpa using hb)

private theorem row_index {prev : Row} {rows : List Row} {K : ℕ}
    (h : Aligned Adjacent (prev :: rows) (rows ++ [sentinel]))
    (hvalid : ∀ r ∈ rows, ValidRow K r) (k : ℕ) (hk : k < rows.length) :
    value 0 rows[k] = value 0 prev + k + 1 := by
  induction rows generalizing k prev with
  | nil => simp at hk
  | cons r rs ih =>
    have hstep : value 0 prev + 1 = value 0 r :=
      (h.2 0 (by simp) (by simp)).resolve_left (hvalid r (by simp)).1
    cases k with
    | zero => simpa using hstep.symm
    | succ k =>
      have hrs := ih (aligned_tail h) (fun q hq => hvalid q (by simp [hq])) k (by simpa using hk)
      simp only [List.getElem_cons_succ]
      omega

private def jobOperation {i : MPMJobShopInstance} (hw : WellFormed i) (j : Fin i.2.1.length) :
    Operation i :=
  ⟨j, ⟨0, by rw [single_operation hw j]; decide⟩⟩

private theorem operation_ext {i : MPMJobShopInstance} (hw : WellFormed i) {t u : Operation i}
    (h : t.1.val = u.1.val) : t = u := by
  obtain ⟨j, k⟩ := t
  obtain ⟨j', k'⟩ := u
  have hj : j = j' := Fin.ext h
  subst j'
  have hlen := single_operation hw j
  have hk : k = k' := Fin.ext (by have := k.isLt; have := k'.isLt; omega)
  subst k'
  rfl

private theorem operation_precedence {i : MPMJobShopInstance} (hw : WellFormed i)
    (σ : Operation i → ℕ) (j : Fin i.2.1.length) (k k' : Fin (i.2.1.get j).length)
    (h : k'.val = k.val + 1) : σ ⟨j, k⟩ + opLength i ⟨j, k⟩ ≤ σ ⟨j, k'⟩ := by
  have := single_operation hw j
  have := k.isLt
  have := k'.isLt
  omega

private theorem checks_sound {i : MPMJobShopInstance} {rows : List Row}
    (h : Checks i rows) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesMakespanFeasible i := by
  classical
  obtain ⟨hm, hjobs, hv, hf, ha⟩ := h
  let R (j : Fin i.2.1.length) : Row := rows[j.val]'(hjobs.1 ▸ j.isLt)
  have hj (j : Fin i.2.1.length) :
      ∃ ms : List ℕ, i.2.1.get j = [(value 2 (R j), ms)] ∧
        value 1 (R j) ∈ ms ∧ ∀ k ∈ ms, 1 ≤ k ∧ k ≤ i.1 :=
    hjobs.2 _ j.isLt (hjobs.1 ▸ j.isLt)
  have hwell : WellFormed i := by
    have shape (job : List (ℕ × List ℕ)) (hj' : job ∈ i.2.1) :
        ∃ (p : ℕ) (ms : List ℕ), job = [(p, ms)] ∧ ms ≠ [] ∧
          ∀ k ∈ ms, 1 ≤ k ∧ k ≤ i.1 := by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj'
      obtain ⟨ms, he, hmem, hall⟩ := hj ⟨k, hk⟩
      exact ⟨_, ms, he, List.ne_nil_of_mem hmem, hall⟩
    refine ⟨⟨hm, ?_, ?_, ?_⟩, ?_⟩
    · intro job hj'
      obtain ⟨p, ms, rfl, _, _⟩ := shape job hj'
      simp
    · intro job hj' o ho
      obtain ⟨p, ms, rfl, hn, _⟩ := shape job hj'
      obtain rfl : o = (p, ms) := by simpa using ho
      exact hn
    · intro job hj' o ho
      obtain ⟨p, ms, rfl, _, hall⟩ := shape job hj'
      obtain rfl : o = (p, ms) := by simpa using ho
      exact hall
    · intro job hj'
      obtain ⟨p, ms, rfl, _, _⟩ := shape job hj'
      rfl
  have hout (t : Operation i) :
      opLength i t = value 2 (R t.1) ∧ value 1 (R t.1) ∈ eligible i t := by
    obtain ⟨j, k⟩ := t
    obtain ⟨ms, hjob, hmem, _⟩ := hj j
    have hk : k.val = 0 := by have := k.isLt; have := single_operation hwell j; omega
    have he := congrArg (fun l : List (ℕ × List ℕ) => l[k.val]?) hjob
    change (i.2.1.get j)[k.val]? = _ at he
    rw [List.getElem?_eq_getElem k.isLt] at he
    have ho : (i.2.1.get j).get k = (value 2 (R j), ms) := by
      simpa [hk] using he
    change ((i.2.1.get j).get k).1 = value 2 (R j) ∧
      value 1 (R j) ∈ ((i.2.1.get j).get k).2
    rw [ho]
    exact ⟨rfl, hmem⟩
  have hmem (j : Fin i.2.1.length) : R j ∈ rows :=
    List.getElem_mem (hjobs.1 ▸ j.isLt)
  have hidx (j : Fin i.2.1.length) : value 0 (R j) = j.val + 1 := by
    simpa [R, value, sentinel] using row_index ha hv j.val (hjobs.1 ▸ j.isLt)
  refine ⟨hwell, fun t => value 1 (R t.1), fun t => value 3 (R t.1),
    ⟨fun t => (hout t).2, ?_, operation_precedence hwell (fun t => value 3 (R t.1))⟩, ?_⟩
  · intro t u hne hsame hp hq
    have hn : t.1.val ≠ u.1.val := fun he => hne (operation_ext hwell he)
    have h := hf _ (hmem t.1) _ (hmem u.1)
    change value 1 (R t.1) = value 1 (R u.1) at hsame
    simp [Compatible, hidx, hn, hsame] at h
    rw [(hout t).1] at hp
    rw [(hout u).1] at hq
    have ht := (hv _ (hmem t.1)).2.1
    have hu := (hv _ (hmem u.1)).2.1
    dsimp only
    rw [(hout t).1, (hout u).1]
    omega
  · intro t
    obtain ⟨_, hsum, hK⟩ := hv _ (hmem t.1)
    dsimp only
    rw [(hout t).1]
    omega

private def rowOf {i : MPMJobShopInstance} (hw : WellFormed i) (a σ : Operation i → ℕ)
    (j : Fin i.2.1.length) : Row :=
  let t := jobOperation hw j
  [j.val + 1, a t, opLength i t, σ t, σ t + opLength i t]

private theorem checks_complete {i : MPMJobShopInstance} (hw : WellFormed i)
    {a σ : Operation i → ℕ} (hs : IsMPMJobShopSchedule i a σ)
    (hK : ∀ t, σ t + opLength i t ≤ i.2.2) :
    Checks i (List.ofFn (rowOf hw a σ)) := by
  classical
  let n := i.2.1.length
  let e := jobOperation hw
  let R := rowOf hw a σ
  let rows := List.ofFn R
  have atrow (k : ℕ) (hk : k < rows.length) :
      rows[k] = R ⟨k, by simpa [rows] using hk⟩ := by simp [rows]
  refine ⟨hw.1.1, ⟨by simp, ?_⟩, ?_, ?_, ⟨by simp, ?_⟩⟩
  · intro k hk hr
    let j : Fin n := ⟨k, hk⟩
    obtain ⟨o, ho⟩ := List.length_eq_one_iff.mp (single_operation hw j)
    have hop : (i.2.1.get j).get (e j).2 = o := by
      have he := congrArg (fun l : List (ℕ × List ℕ) => l[0]?) ho
      have hlt : 0 < (i.2.1.get j).length := by rw [ho]; simp
      change (i.2.1.get j)[0]? = some o at he
      rw [List.getElem?_eq_getElem hlt] at he
      exact Option.some.inj he
    have hel : eligible i (e j) = o.2 := congrArg Prod.snd hop
    have hp : opLength i (e j) = o.1 := congrArg Prod.fst hop
    refine ⟨o.2, ?_, ?_, fun k hk => hw.1.2.2.2 _ (List.get_mem _ j) o
      (by rw [ho]; simp) k hk⟩
    · rw [atrow k hr]
      change i.2.1.get j = [(opLength i (e j), o.2)]
      rwa [hp]
    · rw [atrow k hr]
      change a (e j) ∈ o.2
      rw [← hel]
      exact hs.1 _
  · intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨by simp [rowOf, value], by simp [rowOf, value, Nat.add_comm],
      hK (jobOperation hw j)⟩
  · intro p hp q hq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq
    by_cases hj : j = k
    · exact Or.inl (congrArg (fun u => value 0 (R u)) hj)
    have hne : e j ≠ e k := fun he => hj (Fin.ext (congrArg (fun t => t.1.val) he))
    by_cases ha : a (e j) = a (e k)
    · by_cases h₁ : opLength i (e j) = 0
      · exact Or.inr (Or.inr (Or.inl h₁))
      by_cases h₂ : opLength i (e k) = 0
      · exact Or.inr (Or.inr (Or.inr (Or.inl h₂)))
      exact Or.inr (Or.inr (Or.inr (Or.inr
        (hs.2.1 _ _ hne ha (Nat.pos_of_ne_zero h₁) (Nat.pos_of_ne_zero h₂)))))
    · exact Or.inr (Or.inl ha)
  · intro k h₁ h₂
    have hk : k ≤ n := by simpa [rows, n, Nat.lt_succ_iff] using h₁
    by_cases hkn : k = n
    · have hend : (rows ++ [sentinel])[k] = sentinel := by
        rw [List.getElem_append_right (by simp [rows, hkn, n])]
        simp [rows, hkn]
      rw [hend]
      exact Or.inl rfl
    · have hr : k < rows.length := by simp [rows]; omega
      rw [List.getElem_append_left hr, atrow k hr]
      refine Or.inr ?_
      cases k with
      | zero => rfl
      | succ k =>
        have hkr : k < rows.length := by omega
        simp only [List.getElem_cons_succ]
        rw [atrow k hkr]
        rfl

/-! Bounds on the encoded certificate -/

private theorem row_list_length (rs : List Row) (d : ℕ)
    (h : ∀ r ∈ rs, (bitEncode r).length ≤ d) :
    (bitEncode rs).length ≤ rs.length * (2 * d + 1) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have hr := h r (by simp)
    have hh := ih (fun p hp => h p (by simp [hp]))
    change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem input_bounds {x : Bits} {i : MPMJobShopInstance} (hx : bitDecode x = some i) :
    let H := 2 ^ (x.length + 1)
    i.2.1.length ≤ x.length ∧ i.1 < H ∧ i.2.2 < H := by
  obtain ⟨hm, hjk⟩ := decode_pair_fields hx
  obtain ⟨hjobs, hk⟩ := decode_pair_fields hjk
  have hf := first_length_le x
  have hA := length_afterFrame_le x
  have hJ : (firstFrame (afterFrame x)).length ≤ x.length := (first_length_le _).trans hA
  have hK : (afterFrame (afterFrame x)).length ≤ x.length := (length_afterFrame_le _).trans hA
  have hv {y : Bits} {a : ℕ} (hy : y.length ≤ x.length) (hd : bitDecode y = some a) :
      a < 2 ^ (x.length + 1) :=
    Nat.size_le.mp ((nat_size_of_decode hd).trans (by omega))
  exact ⟨(decoded_list_length_le hjobs).trans hJ, hv hf hm, hv hK hk⟩

private theorem certificate_length {i : MPMJobShopInstance} {x : Bits}
    (hx : bitDecode x = some i) (hw : WellFormed i) {a σ : Operation i → ℕ}
    (hs : IsMPMJobShopSchedule i a σ) (hK : ∀ t, σ t + opLength i t ≤ i.2.2) :
    (bitEncode (List.ofFn (rowOf hw a σ))).length ≤ 32 * (x.length + 1) ^ 2 := by
  classical
  let B := x.length + 1
  let rows := List.ofFn (rowOf hw a σ)
  obtain ⟨hn, hm, hKH⟩ := input_bounds hx
  have hH : B < 2 ^ B := Nat.lt_two_pow_self
  have hsmall {v : ℕ} (hv : v < 2 ^ B) : v.size ≤ B := Nat.size_le.mpr hv
  have hrows : ∀ r ∈ rows, (bitEncode r).length ≤ 5 * (2 * B + 1) := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have hm' : a (jobOperation hw j) ≤ i.1 :=
      (hw.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ (jobOperation hw j).2) _
        (hs.1 (jobOperation hw j))).2
    have hc : σ (jobOperation hw j) + opLength i (jobOperation hw j) ≤ i.2.2 := hK _
    have hmB : i.1 < 2 ^ B := hm
    have hKB : i.2.2 < 2 ^ B := hKH
    have hl := list_nat_encode_length_le (rowOf hw a σ j) B (by
      simp only [rowOf, List.mem_cons, List.not_mem_nil, or_false]
      intro v hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact hsmall (by have := j.isLt; omega)
      · exact hsmall (by omega)
      · exact hsmall (by omega)
      · exact hsmall (by omega)
      · exact hsmall (by omega))
    simpa [rowOf] using hl
  have hr := row_list_length rows _ hrows
  have hrB : rows.length ≤ B := by simp [rows]; omega
  have hr' := hr.trans (Nat.mul_le_mul_right _ hrB)
  have hB : B ≤ B * B := Nat.le_mul_of_pos_left B (by omega)
  change (bitEncode rows).length ≤ 32 * B ^ 2
  calc
    _ ≤ B * (2 * (5 * (2 * B + 1)) + 1) := hr'
    _ = 20 * (B * B) + 11 * B := by ring
    _ ≤ 32 * B ^ 2 := by rw [sq]; omega

end Helpers

/-- **`PMPM2||C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeParallelTwoMachinesMakespan_mem_NP :
    multipurposeParallelTwoMachinesMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MPMJobShopInstance) x with
  | none => simp [multipurposeParallelTwoMachinesMakespanDec, hx, verify]
  | some i =>
    simp only [multipurposeParallelTwoMachinesMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, a, σ, hs, hK⟩
      let c : Certificate := List.ofFn (rowOf hw a σ)
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa using certificate_length hx hw hs hK
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (checkRaw_spec hx (bitDecode_bitEncode c)).mpr (checks_complete hw hs hK)
    · rintro ⟨w, _, hv⟩
      cases hd : bitDecode (α := Certificate) w with
      | none => simp [verify, hd] at hv
      | some rows =>
        simp only [verify, hx, hd, Option.isSome_some, Bool.true_and] at hv
        exact checks_sound ((checkRaw_spec hx hd).mp hv)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesMakespan
