/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDateDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts

/-!
# Weighted earliness-tardiness about a common due date is in NP

This module proves `weightedEarlinessTardinessCommonDueDate_mem_NP`.

The certificate has one row per job: its start, completion, processing time, deviation
`|C_j - d|`, weighted deviation, the suffix sums of the weighted deviations and of the
processing times, a descending index, and a binary multiplication trace for the weighted
deviation. Jobs of weight zero can be moved after every job of positive weight, so a
yes-instance has a schedule whose start times are bounded by `d + K + n * d`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDate

section Helpers

open Computability BitstringEncoding ComplexityTheory
open ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyPair polyDelimit)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Job := ℕ × ℕ
-- A multiplication row stores the remaining multiplier, its product, and its low bit.
private abbrev Digit := ℕ × ℕ × ℕ
-- Each job row stores its start, completion, processing time, deviation, charge, suffix cost,
-- suffix processing time, descending index, and multiplication trace.
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List Digit

local notation "F" => firstFrame
local notation "A" => afterFrame
local notation "V" => decodeNat

private theorem nat_of_decode {s : Bits} {n : ℕ} (h : bitDecode s = some n) :
    V s = n := Option.some.inj h

private theorem list_cons_parts {α : Type} [BitstringEncoding α] {s : Bits}
    {a : α} {as : List α} (h : bitDecode s = some (a :: as)) :
    ∃ p r, s = delimit p ++ r ∧ bitDecode p = some a ∧ bitDecode r = some as := by
  cases hs : undelimit s with
  | none =>
    cases s with
    | nil => cases h
    | cons b s => rw [decode_list_none_of_undelimit_none (by simp) hs] at h; cases h
  | some pr =>
    obtain ⟨p, r⟩ := pr
    have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hs
    rw [he, decode_list_delimit] at h
    obtain ⟨b, hb, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, heq⟩ := Option.map_eq_some_iff.mp hr
    cases heq
    exact ⟨p, r, he, hb, hbs⟩

private theorem list_nil_bits {α : Type} [BitstringEncoding α] {s : Bits}
    (h : bitDecode (α := List α) s = some []) : s = [] := by
  cases s with
  | nil => rfl
  | cons b s =>
    cases hs : undelimit (b :: s) with
    | none => rw [decode_list_none_of_undelimit_none (by simp) hs] at h; cases h
    | some pr =>
      obtain ⟨p, r⟩ := pr
      rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hs, decode_list_delimit] at h
      obtain ⟨_, _, hr⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hr
      cases he

private theorem decode_append_last {α : Type} [BitstringEncoding α] {s : Bits} {as : List α}
    (h : bitDecode s = some as) (z : α) :
    bitDecode (s ++ delimit (bitEncode z)) = some (as ++ [z]) := by
  induction as generalizing s with
  | nil =>
    have hs := list_nil_bits h
    subst s
    rw [List.nil_append, List.nil_append, ← List.append_nil (delimit (bitEncode z)),
      decode_list_delimit, bitDecode_bitEncode]
    rfl
  | cons a as ih =>
    obtain ⟨p, r, rfl, hp, hr⟩ := list_cons_parts h
    rw [List.append_assoc, decode_list_delimit, hp, ih hr]
    rfl

private theorem decode_head {α : Type} [BitstringEncoding α] {s : Bits} {as : List α}
    (h : bitDecode s = some as) (z : α) :
    bitDecode (F (s ++ delimit (bitEncode z))) = some (as.headD z) := by
  cases as with
  | nil =>
    rw [list_nil_bits h, List.nil_append, ← List.append_nil (delimit (bitEncode z)),
      firstFrame_delimit, bitDecode_bitEncode]
    rfl
  | cons a as =>
    obtain ⟨p, r, he, hp, _⟩ := list_cons_parts h
    rw [he, List.append_assoc, firstFrame_delimit]
    exact hp

private def sum3 (a b c t : Bits) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat t) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat a) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat b) ++
       delimit (Cslib.Complexity.FramedCNF.normalizeNat c)))) [true, true, true]

private theorem sum3_eq (a b c t : Bits) :
    sum3 a b c t = decide (V a + V b + V c = V t) := by
  have he : sum3 a b c t = Cslib.Complexity.Karp.SSVerify.ssCheck
      (encodeSS [V a, V b, V c] (V t)) [true, true, true] := by
    simp only [sum3, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, encodeSS,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
  apply Bool.eq_iff_iff.mpr
  rw [he, Cslib.Complexity.Karp.SSVerify.ssCheck_encode, decide_eq_true_eq]
  simp [Cslib.Complexity.Karp.SSVerify.pick, Nat.add_assoc]

private theorem polySum3 {a b c t : Bits → Bits}
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) (ht : IsPolyTime t) :
    IsPolyTime fun s => sum3 (a s) (b s) (c s) (t s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat.comp polyDelimit
  exact (polyPair (polyAppend (ht.comp hn)
    (polyAppend (ha.comp hn) (polyAppend (hb.comp hn) (hc.comp hn))))
    (polyConst [true, true, true])).comp isPolyTime_ssCheck

private def digitStep (m : Bits) (p q : Bits) : Bool :=
  let b := A (A p)
  (if b.isEmpty then sum3 (F (A q)) (F (A q)) [] (F (A p))
   else sum3 (F (A q)) (F (A q)) m (F (A p))) &&
  !(decide (1 < V b)) && sum3 (F q) (F q) b (F p)

private def digitRel (m : ℕ) (p q : Digit) : Prop :=
  (q.2.1 + q.2.1 + (if p.2.2 = 0 then 0 else m) = p.2.1) ∧
    p.2.2 ≤ 1 ∧ q.1 + q.1 + p.2.2 = p.1

private instance (m : ℕ) (p q : Digit) : Decidable (digitRel m p q) := by
  unfold digitRel
  infer_instance

private theorem digitStep_eq (m : Bits) {p q : Bits} {a b : Digit}
    (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    digitStep m p q = decide (digitRel (V m) a b) := by
  obtain ⟨a₁, a₂⟩ := decode_pair_fields hp
  obtain ⟨a₂, a₃⟩ := decode_pair_fields a₂
  obtain ⟨b₁, b₂⟩ := decode_pair_fields hq
  obtain ⟨b₂, _⟩ := decode_pair_fields b₂
  have he : (A (A p)).isEmpty = decide (a.2.2 = 0) := by
    rw [← nat_of_decode a₃]
    apply Bool.eq_iff_iff.mpr
    simp [decodeNat_eq_zero_iff, List.isEmpty_iff]
  apply Bool.eq_iff_iff.mpr
  by_cases h : a.2.2 = 0 <;>
    simp [digitStep, digitRel, sum3_eq, he, h, nat_of_decode a₁, nat_of_decode a₂,
      nat_of_decode a₃, nat_of_decode b₁, nat_of_decode b₂, and_assoc,
      show V [] = 0 from rfl]

private theorem polyDigitStep :
    IsPolyTime fun s => digitStep (F s) (F (A s)) (A (A s)) := by
  have hp := polyAfterFrame.comp polyFirstFrame
  have hq := polyAfterFrame.comp polyAfterFrame
  have hb := hp.comp hq
  have hp₂ := (hp.comp polyAfterFrame).comp polyFirstFrame
  have hq₂ := (hq.comp polyAfterFrame).comp polyFirstFrame
  exact combine Bool.and (combine Bool.and
    (polyIteB (hb.comp polyIsEmpty)
      (polySum3 hq₂ hq₂ (polyConst []) hp₂)
      (polySum3 hq₂ hq₂ polyFirstFrame hp₂))
    (polyNotB (polyNatLt (polyConst (encodeNat 1)) hb)))
    (polySum3 (hq.comp polyFirstFrame) (hq.comp polyFirstFrame) hb (hp.comp polyFirstFrame))

-- A list of rows is checked against its one-position shift, with a fixed terminal row.
private def adjacent (P : Bits → Bits → Bits → Bool) (z c xs : Bits) : Bool :=
  if xs.isEmpty then true else all2 P c xs (A xs ++ delimit z)

private theorem polyAdjacent {P : Bits → Bits → Bits → Bool} {z : Bits}
    (hP : IsPolyTime fun s => P (F s) (F (A s)) (A (A s)))
    {c xs : Bits → Bits} (hc : IsPolyTime c) (hxs : IsPolyTime xs) :
    IsPolyTime fun s => adjacent P z (c s) (xs s) :=
  polyIteB (hxs.comp polyIsEmpty) (polyHead (polyConst [true]))
    (polyAll2 hP hc hxs (polyAppend (hxs.comp polyAfterFrame) (polyConst (delimit z))))

private def chain {α : Type} (R : α → α → Prop) (z : α) : List α → Prop
  | [] => True
  | a :: as => R a (as.headD z) ∧ chain R z as

private theorem zip_chain {α : Type} (R : α → α → Prop) [∀ a b, Decidable (R a b)]
    (z : α) (as : List α) :
    (as.zip (as.tail ++ [z])).all (fun p => decide (R p.1 p.2)) = true ↔ chain R z as := by
  induction as with
  | nil => simp [chain]
  | cons a as ih =>
    cases as with
    | nil => simp [chain]
    | cons b bs =>
      change ((decide (R a b) && ((b :: bs).zip (bs ++ [z])).all _) = true) ↔
        R a b ∧ chain R z (b :: bs)
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact and_congr Iff.rfl ih

private theorem adjacent_eq {α : Type} [BitstringEncoding α]
    {xs : Bits} {as : List α} (h : bitDecode xs = some as) {c : Bits} {z : α}
    {P : Bits → Bits → Bits → Bool} {R : α → α → Prop} [∀ a b, Decidable (R a b)]
    (he : ∀ p q a b, bitDecode p = some a → bitDecode q = some b →
      P c p q = decide (R a b)) :
    adjacent P (bitEncode z) c xs = true ↔ chain R z as := by
  cases as with
  | nil => simp [list_nil_bits h, adjacent, chain]
  | cons a as =>
    obtain ⟨p, r, rfl, _, hr⟩ := list_cons_parts h
    have hd := decode_append_last hr z
    have hn : (delimit p ++ r).isEmpty = false := by cases p <;> rfl
    simp only [adjacent, hn, Bool.false_eq_true, ↓reduceIte]
    rw [afterFrame_delimit, all2_decode h hd he, Bool.and_eq_true, decide_eq_true_eq]
    simpa [List.length_append] using zip_chain R z (a :: as)

private def digitZero : Digit := (0, 0, 0)

private def mulCheck (m n p xs : Bits) : Bool :=
  let head := F (xs ++ delimit (bitEncode digitZero))
  decide (V (F head) = V n) && decide (V (F (A head)) = V p) &&
    adjacent digitStep (bitEncode digitZero) m xs

private theorem polyMulCheck {m n p xs : Bits → Bits}
    (hm : IsPolyTime m) (hn : IsPolyTime n) (hp : IsPolyTime p) (hx : IsPolyTime xs) :
    IsPolyTime fun s => mulCheck (m s) (n s) (p s) (xs s) := by
  have hh := (polyAppend hx (polyConst (delimit (bitEncode digitZero)))).comp polyFirstFrame
  exact combine Bool.and (combine Bool.and (polyNatEq (hh.comp polyFirstFrame) hn)
    (polyNatEq ((hh.comp polyAfterFrame).comp polyFirstFrame) hp))
    (polyAdjacent polyDigitStep hm hx)

private def mulTraceOK (m n p : ℕ) (xs : List Digit) : Prop :=
  (xs.headD digitZero).1 = n ∧ (xs.headD digitZero).2.1 = p ∧
    chain (digitRel m) digitZero xs

private theorem mulCheck_eq (m n p : Bits) {xs : Bits} {as : List Digit}
    (h : bitDecode xs = some as) :
    mulCheck m n p xs = true ↔ mulTraceOK (V m) (V n) (V p) as := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields (decode_head h digitZero)
  obtain ⟨h₂, _⟩ := decode_pair_fields h₂
  simp only [mulCheck, Bool.and_eq_true, decide_eq_true_eq, nat_of_decode h₁, nat_of_decode h₂,
    adjacent_eq h (fun _ _ _ _ => digitStep_eq m), mulTraceOK, and_assoc]
  rfl

private theorem mulTrace_sound (m : ℕ) (xs : List Digit)
    (h : chain (digitRel m) digitZero xs) :
    (xs.headD digitZero).2.1 = m * (xs.headD digitZero).1 := by
  induction xs with
  | nil => simp [digitZero]
  | cons a as ih =>
    obtain ⟨⟨hp, hb, hn⟩, ht⟩ := h
    have he : (if a.2.2 = 0 then 0 else m) = m * a.2.2 := by
      by_cases h₀ : a.2.2 = 0
      · simp [h₀]
      · have h₁ : a.2.2 = 1 := by omega
        simp [h₁]
    change a.2.1 = m * a.1
    rw [← hp, ih ht, he, ← Nat.mul_add, ← Nat.mul_add, hn]

private def digits (m : ℕ) : ℕ → ℕ → List Digit
  | 0, _ => []
  | k + 1, n => (n, m * n, n % 2) :: digits m k (n / 2)

private theorem digits_head (m k n : ℕ) (h : n < 2 ^ k) :
    ((digits m k n).headD digitZero).1 = n ∧
      ((digits m k n).headD digitZero).2.1 = m * n := by
  cases k with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [digits, digitZero, hn]
  | succ k => exact ⟨rfl, rfl⟩

private theorem digits_ok (m k n : ℕ) (h : n < 2 ^ k) :
    mulTraceOK m n (m * n) (digits m k n) := by
  refine ⟨(digits_head m k n h).1, (digits_head m k n h).2, ?_⟩
  induction k generalizing n with
  | zero => trivial
  | succ k ih =>
    have hd : n / 2 < 2 ^ k := by rw [pow_succ] at h; omega
    have ⟨en, ep⟩ := digits_head m k (n / 2) hd
    refine ⟨⟨?_, by dsimp; omega, ?_⟩, ih _ hd⟩
    · change _ + _ + (if n % 2 = 0 then 0 else m) = m * n
      rw [ep]
      have eb : (if n % 2 = 0 then 0 else m) = m * (n % 2) := by
        by_cases hz : n % 2 = 0
        · simp [hz]
        · have ho : n % 2 = 1 := by omega
          simp [ho]
      rw [eb, ← Nat.mul_add, ← Nat.mul_add]
      congr 1
      omega
    · change _ + _ + n % 2 = n
      rw [en]
      omega

private def rowZero : Row := (0, 0, 0, 0, 0, 0, 0, 0, [])

private abbrev start (r : Row) := r.1
private abbrev finish (r : Row) := r.2.1
private abbrev len (r : Row) := r.2.2.1
private abbrev dev (r : Row) := r.2.2.2.1
private abbrev charge (r : Row) := r.2.2.2.2.1
private abbrev total (r : Row) := r.2.2.2.2.2.1
private abbrev psum (r : Row) := r.2.2.2.2.2.2.1
private abbrev index (r : Row) := r.2.2.2.2.2.2.2.1
private abbrev trace (r : Row) := r.2.2.2.2.2.2.2.2

private abbrev rawStart (r : Bits) := F r
private abbrev rawFinish (r : Bits) := F (A r)
private abbrev rawLen (r : Bits) := F (A (A r))
private abbrev rawDev (r : Bits) := F (A (A (A r)))
private abbrev rawCharge (r : Bits) := F (A (A (A (A r))))
private abbrev rawTotal (r : Bits) := F (A (A (A (A (A r)))))
private abbrev rawPsum (r : Bits) := F (A (A (A (A (A (A r))))))
private abbrev rawIndex (r : Bits) := F (A (A (A (A (A (A (A r)))))))
private abbrev rawTrace (r : Bits) := A (A (A (A (A (A (A (A r)))))))

private theorem polyRawStart : IsPolyTime rawStart := polyFirstFrame

private theorem polyRawFinish : IsPolyTime rawFinish := polyAfterFrame.comp polyFirstFrame

private theorem polyRawLen : IsPolyTime rawLen :=
  (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame

private theorem polyRawDev : IsPolyTime rawDev :=
  ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame

private theorem polyRawCharge : IsPolyTime rawCharge :=
  (((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
    polyFirstFrame

private theorem polyRawTotal : IsPolyTime rawTotal :=
  ((((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
    polyAfterFrame).comp polyFirstFrame

private theorem polyRawPsum : IsPolyTime rawPsum :=
  (((((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
    polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame

private theorem polyRawIndex : IsPolyTime rawIndex :=
  ((((((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
    polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame

private theorem polyRawTrace : IsPolyTime rawTrace :=
  ((((((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
    polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame

private theorem row_fields {s : Bits} {r : Row} (h : bitDecode s = some r) :
    V (rawStart s) = start r ∧ V (rawFinish s) = finish r ∧ V (rawLen s) = len r ∧
    V (rawDev s) = dev r ∧ V (rawCharge s) = charge r ∧ V (rawTotal s) = total r ∧
    V (rawPsum s) = psum r ∧ V (rawIndex s) = index r ∧
    bitDecode (rawTrace s) = some (trace r) := by
  obtain ⟨h₁, h⟩ := decode_pair_fields h
  obtain ⟨h₂, h⟩ := decode_pair_fields h
  obtain ⟨h₃, h⟩ := decode_pair_fields h
  obtain ⟨h₄, h⟩ := decode_pair_fields h
  obtain ⟨h₅, h⟩ := decode_pair_fields h
  obtain ⟨h₆, h⟩ := decode_pair_fields h
  obtain ⟨h₇, h⟩ := decode_pair_fields h
  obtain ⟨h₈, h₉⟩ := decode_pair_fields h
  exact ⟨nat_of_decode h₁, nat_of_decode h₂, nat_of_decode h₃, nat_of_decode h₄,
    nat_of_decode h₅, nat_of_decode h₆, nat_of_decode h₇, nat_of_decode h₈, h₉⟩

private def rowRel (p q : Row) : Prop :=
  total p = charge p + total q ∧ psum p = len p + psum q ∧ index p = index q + 1

private instance (p q : Row) : Decidable (rowRel p q) := by
  unfold rowRel
  infer_instance

private def rowStep (_ : Bits) (p q : Bits) : Bool :=
  sum3 (rawCharge p) (rawTotal q) [] (rawTotal p) &&
    sum3 (rawLen p) (rawPsum q) [] (rawPsum p) &&
    sum3 (rawIndex q) (encodeNat 1) [] (rawIndex p)

private theorem rowStep_eq (c : Bits) {p q : Bits} {a b : Row}
    (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    rowStep c p q = decide (rowRel a b) := by
  obtain ⟨_, _, pl, _, pc, pt, ps, pi, _⟩ := row_fields hp
  obtain ⟨_, _, _, _, _, qt, qs, qi, _⟩ := row_fields hq
  apply Bool.eq_iff_iff.mpr
  rw [rowStep, Bool.and_eq_true, Bool.and_eq_true, sum3_eq, sum3_eq, sum3_eq, decide_eq_true_eq,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, pl, pc, pt, ps, pi, qt, qs, qi,
    decode_encodeNat, show V [] = 0 from rfl]
  unfold rowRel
  omega

private theorem polyRowStep :
    IsPolyTime fun s => rowStep (F s) (F (A s)) (A (A s)) := by
  have p := polyAfterFrame.comp polyFirstFrame
  have q := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.and (combine Bool.and
    (polySum3 (p.comp polyRawCharge) (q.comp polyRawTotal) (polyConst []) (p.comp polyRawTotal))
    (polySum3 (p.comp polyRawLen) (q.comp polyRawPsum) (polyConst []) (p.comp polyRawPsum)))
    (polySum3 (q.comp polyRawIndex) (polyConst (encodeNat 1)) (polyConst [])
      (p.comp polyRawIndex))

private def jobCheck (c : Bits) (j r : Bits) : Bool :=
  let l := F j
  let w := A j
  !l.isEmpty && decide (V (rawLen r) = V l) && sum3 (rawStart r) l [] (rawFinish r) &&
    (sum3 (rawFinish r) (rawDev r) [] c || sum3 c (rawDev r) [] (rawFinish r)) &&
    mulCheck w (rawDev r) (rawCharge r) (rawTrace r)

private def jobOK (d : ℕ) (j : Job) (r : Row) : Prop :=
  0 < j.1 ∧ len r = j.1 ∧ start r + j.1 = finish r ∧
    (finish r + dev r = d ∨ d + dev r = finish r) ∧
    mulTraceOK j.2 (dev r) (charge r) (trace r)

private instance chainDecidable {α : Type} (R : α → α → Prop)
    [∀ a b, Decidable (R a b)] (z : α) : (as : List α) → Decidable (chain R z as)
  | [] => isTrue trivial
  | a :: as =>
    letI := chainDecidable R z as
    inferInstanceAs (Decidable (R a (as.headD z) ∧ chain R z as))

private instance (m n p : ℕ) (xs : List Digit) : Decidable (mulTraceOK m n p xs) := by
  unfold mulTraceOK
  infer_instance

private instance (d : ℕ) (j : Job) (r : Row) : Decidable (jobOK d j r) := by
  unfold jobOK
  infer_instance

private theorem not_empty_pos (s : Bits) : (!s.isEmpty) = decide (0 < V s) := by
  apply Bool.eq_iff_iff.mpr
  simp [Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]

private theorem jobCheck_eq {c : Bits} {d : ℕ} (hc : V c = d) {j r : Bits} {a : Job} {b : Row}
    (hj : bitDecode j = some a) (hr : bitDecode r = some b) :
    jobCheck c j r = decide (jobOK d a b) := by
  obtain ⟨hl, hw⟩ := decode_pair_fields hj
  obtain ⟨hs, hf, hn, hd, hch, _, _, _, ht⟩ := row_fields hr
  apply Bool.eq_iff_iff.mpr
  simp only [jobCheck, jobOK, Bool.and_eq_true, Bool.or_eq_true, not_empty_pos, sum3_eq,
    mulCheck_eq _ _ _ ht, decide_eq_true_eq, hs, hf, hn, hd, hch, hc, nat_of_decode hl,
    nat_of_decode hw, show V [] = 0 from rfl, Nat.add_zero, and_assoc]

private theorem polyJobCheck :
    IsPolyTime fun s => jobCheck (F s) (F (A s)) (A (A s)) := by
  have j := polyAfterFrame.comp polyFirstFrame
  have r := polyAfterFrame.comp polyAfterFrame
  have l := j.comp polyFirstFrame
  have w := j.comp polyAfterFrame
  have rs := r.comp polyRawStart
  have rf := r.comp polyRawFinish
  have rd := r.comp polyRawDev
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (l.comp polyIsEmpty)) (polyNatEq (r.comp polyRawLen) l))
    (polySum3 rs l (polyConst []) rf))
    (combine Bool.or (polySum3 rf rd (polyConst []) polyFirstFrame)
      (polySum3 polyFirstFrame rd (polyConst []) rf)))
    (polyMulCheck w rd (r.comp polyRawCharge) (r.comp polyRawTrace))

private def separated (p q : Row) : Prop :=
  index p = index q ∨ finish p ≤ start q ∨ finish q ≤ start p

private instance (p q : Row) : Decidable (separated p q) := by
  unfold separated
  infer_instance

private def sepCheck (p q : Bits) : Bool :=
  decide (V (rawIndex p) = V (rawIndex q)) ||
    (!(decide (V (rawStart q) < V (rawFinish p))) ||
     !(decide (V (rawStart p) < V (rawFinish q))))

private theorem sepCheck_eq {p q : Bits} {a b : Row}
    (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    sepCheck p q = decide (separated a b) := by
  obtain ⟨ps, pf, _, _, _, _, _, pi, _⟩ := row_fields hp
  obtain ⟨qs, qf, _, _, _, _, _, qi, _⟩ := row_fields hq
  apply Bool.eq_iff_iff.mpr
  simp [sepCheck, separated, ps, pf, pi, qs, qf, qi]

private theorem polySepCheck : IsPolyTime fun s => sepCheck (F s) (A s) := by
  have p := polyFirstFrame
  have q := polyAfterFrame
  exact combine Bool.or (polyNatEq (p.comp polyRawIndex) (q.comp polyRawIndex))
    (combine Bool.or
      (polyNotB (polyNatLt (q.comp polyRawStart) (p.comp polyRawFinish)))
      (polyNotB (polyNatLt (p.comp polyRawStart) (q.comp polyRawFinish))))

private def checkRaw (x w : Bits) : Bool :=
  let d := F (A x)
  let k := A (A x)
  let head := F (w ++ delimit (bitEncode rowZero))
  all2 jobCheck d (F x) w &&
    adjacent rowStep (bitEncode rowZero) [] w &&
    allF (fun rows p => allF sepCheck p rows) w w &&
    !(decide (V k < V (rawTotal head))) &&
    !(decide (V d < V (rawPsum head)))

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := WeightedEarlinessTardinessCommonDueDateInstance) p.1).isSome &&
    (bitDecode (α := List Row) p.2).isSome && checkRaw p.1 p.2

private theorem polyCheckRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkRaw (x s) (w s) := by
  have hd := hx.comp (polyAfterFrame.comp polyFirstFrame)
  have hk := hx.comp (polyAfterFrame.comp polyAfterFrame)
  have hh := (polyAppend hw (polyConst (delimit (bitEncode rowZero)))).comp polyFirstFrame
  have hs : IsPolyTime fun s => allF sepCheck (A s) (F s) :=
    polyAllF polySepCheck polyAfterFrame polyFirstFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAll2 polyJobCheck hd (hx.comp polyFirstFrame) hw)
    (polyAdjacent polyRowStep (polyConst []) hw))
    (polyAllF (P := fun rows p => allF sepCheck p rows) hs hw hw))
    (polyNotB (polyNatLt hk (hh.comp polyRawTotal))))
    (polyNotB (polyNatLt hd (hh.comp polyRawPsum)))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hj : PolyDecodable Job := polyDecodable_prod hn hn
  have hg : PolyDecodable Digit := polyDecodable_prod hn (polyDecodable_prod hn hn)
  have hi : PolyDecodable WeightedEarlinessTardinessCommonDueDateInstance :=
    polyDecodable_prod (polyDecodable_list hj) (polyDecodable_prod hn hn)
  have hr : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn
      (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn
        (polyDecodable_prod hn (polyDecodable_list hg)))))))))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hr _ hw))
    (polyCheckRaw hx hw)) ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

private def checked (i : WeightedEarlinessTardinessCommonDueDateInstance) (rs : List Row) :
    Prop :=
  i.1.length = rs.length ∧
    (∀ p ∈ i.1.zip rs, jobOK i.2.1 p.1 p.2) ∧ chain rowRel rowZero rs ∧
    (∀ p ∈ rs, ∀ q ∈ rs, separated p q) ∧ total (rs.headD rowZero) ≤ i.2.2 ∧
    psum (rs.headD rowZero) ≤ i.2.1

private theorem checkRaw_eq {x w : Bits} {i : WeightedEarlinessTardinessCommonDueDateInstance}
    {rs : List Row} (hx : bitDecode x = some i) (hw : bitDecode w = some rs) :
    checkRaw x w = true ↔ checked i rs := by
  obtain ⟨hj, hdk⟩ := decode_pair_fields hx
  obtain ⟨hd, hk⟩ := decode_pair_fields hdk
  obtain ⟨_, _, _, _, _, ht, hp, _, _⟩ := row_fields (decode_head hw rowZero)
  have h₁ : all2 jobCheck (F (A x)) (F x) w =
      (decide (i.1.length = rs.length) &&
        (i.1.zip rs).all fun p => decide (jobOK i.2.1 p.1 p.2)) :=
    all2_decode hj hw (fun _ _ _ _ => jobCheck_eq (nat_of_decode hd))
  have h₂ : adjacent rowStep (bitEncode rowZero) [] w = true ↔ chain rowRel rowZero rs :=
    adjacent_eq hw (fun _ _ _ _ => rowStep_eq [])
  have h₃ : allF (fun rows p => allF sepCheck p rows) w w =
      rs.all (fun a => rs.all fun b => decide (separated a b)) :=
    allF_decode (Q := fun a => rs.all fun b => decide (separated a b)) hw (fun _ a hp =>
      allF_decode (Q := fun b => decide (separated a b)) hw (fun _ _ hq => sepCheck_eq hp hq))
  simp only [checkRaw, h₁, h₃, Bool.and_eq_true, h₂, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, nat_of_decode hk, nat_of_decode hd, ht, hp, Nat.not_lt,
    List.all_eq_true, checked, and_assoc]

private theorem zip_forall {α β : Type} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) {P : α → β → Prop} :
    (∀ p ∈ xs.zip ys, P p.1 p.2) ↔
      ∀ (t : Fin xs.length), P (xs.get t) (ys.get (Fin.cast hlen t)) := by
  constructor
  · intro h t
    have ht : t.val < (xs.zip ys).length := by simp [List.length_zip, ← hlen]
    have hm := h _ (List.getElem_mem ht)
    rw [List.getElem_zip] at hm
    exact hm
  · intro h p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hk' : k < xs.length := by simpa [List.length_zip, ← hlen] using hk
    simpa [List.getElem_zip] using h ⟨k, hk'⟩

private theorem chain_totals (rs : List Row) (h : chain rowRel rowZero rs) :
    total (rs.headD rowZero) = (rs.map charge).sum ∧
      psum (rs.headD rowZero) = (rs.map len).sum ∧
      index (rs.headD rowZero) = rs.length := by
  induction rs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨⟨ht, hp, hi⟩, hr⟩ := h
    obtain ⟨et, ep, ei⟩ := ih hr
    exact ⟨ht.trans (congrArg (charge r + ·) et), hp.trans (congrArg (len r + ·) ep),
      hi.trans (congrArg (· + 1) ei)⟩

private theorem chain_index (rs : List Row) (h : chain rowRel rowZero rs)
    (k : ℕ) (hk : k < rs.length) : index rs[k] = rs.length - k := by
  induction rs generalizing k with
  | nil => simp at hk
  | cons r rs ih =>
    obtain ⟨hr, ht⟩ := h
    cases k with
    | zero =>
      have h₂ := hr.2.2
      rw [(chain_totals rs ht).2.2] at h₂
      simpa using h₂
    | succ k =>
      simpa [Nat.succ_sub_succ_eq_sub] using ih ht k (by simpa using hk)

private theorem sum_rows {n : ℕ} {rs : List Row} (hlen : n = rs.length)
    (a : Fin n → ℕ) (f : Row → ℕ) (h : ∀ t, a t = f (rs.get (Fin.cast hlen t))) :
    ∑ t, a t = (rs.map f).sum := by
  calc
    _ = ∑ t, f (rs.get (Fin.cast hlen t)) := Finset.sum_congr rfl (fun t _ => h t)
    _ = ∑ t : Fin rs.length, f (rs.get t) :=
      Fintype.sum_equiv (finCongr hlen) _ _ (fun _ => rfl)
    _ = ((List.ofFn rs.get).map f).sum := by rw [List.map_ofFn, Fin.sum_ofFn]; rfl
    _ = (rs.map f).sum := by rw [List.ofFn_get]

private theorem list_sum_get {α : Type} (l : List α) (g : α → ℕ) :
    (l.map g).sum = ∑ t : Fin l.length, g (l.get t) := by
  calc
    _ = ((List.ofFn l.get).map g).sum := by rw [List.ofFn_get]
    _ = _ := by rw [List.map_ofFn, Fin.sum_ofFn]; rfl

private theorem natAbs_sub (c d : ℕ) : ((c : ℤ) - d).natAbs = (c - d) + (d - c) := by
  omega

private theorem checked_sound {i : WeightedEarlinessTardinessCommonDueDateInstance}
    {rs : List Row} (h : checked i rs) :
    WellFormed i ∧ WeightedEarlinessTardinessCommonDueDateFeasible i := by
  obtain ⟨hlen, hj, hc, hp, ht, hs⟩ := h
  let r (t : Fin i.1.length) : Row := rs.get (Fin.cast hlen t)
  have hj' (t : Fin i.1.length) : jobOK i.2.1 (i.1.get t) (r t) := (zip_forall hlen).mp hj t
  have hidx (t : Fin i.1.length) : index (r t) = rs.length - t.val := chain_index rs hc _ _
  have hpair (t u : Fin i.1.length) : separated (r t) (r u) :=
    hp _ (List.get_mem _ _) _ (List.get_mem _ _)
  have hcost (t : Fin i.1.length) : (i.1.get t).2 *
      (((start (r t) + (i.1.get t).1 : ℕ) : ℤ) - i.2.1).natAbs = charge (r t) := by
    obtain ⟨_, _, he, hd, hm⟩ := hj' t
    obtain ⟨hn, hv, hh⟩ := hm
    have hmul := mulTrace_sound (i.1.get t).2 (trace (r t)) hh
    rw [hn, hv] at hmul
    rw [hmul, he, natAbs_sub]
    congr 1
    omega
  refine ⟨⟨?_, ?_⟩, ⟨fun t => start (r t), ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hx
    exact (hj' ⟨k, hk'⟩).1
  · rw [list_sum_get]
    calc
      _ = (rs.map len).sum := sum_rows hlen _ _ (fun t => (hj' t).2.1.symm)
      _ = psum (rs.headD rowZero) := (chain_totals rs hc).2.1.symm
      _ ≤ i.2.1 := hs
  · intro t u hne
    have et := (hj' t).2.2.1
    have eu := (hj' u).2.2.1
    have ht' := t.isLt
    have hu' := u.isLt
    rcases hpair t u with hh | hh | hh
    · rw [hidx, hidx] at hh
      exact absurd (Fin.ext (by omega)) hne
    · left
      change start (r t) + (i.1.get t).1 ≤ start (r u)
      omega
    · right
      change start (r u) + (i.1.get u).1 ≤ start (r t)
      omega
  · calc
      _ = (rs.map charge).sum := sum_rows hlen _ _ hcost
      _ = total (rs.headD rowZero) := (chain_totals rs hc).1.symm
      _ ≤ i.2.2 := ht

private def completion (z : Job × ℕ) : ℕ := z.2 + z.1.1

private def plen (z : Job × ℕ) : ℕ := z.1.1

private def devOf (d : ℕ) (z : Job × ℕ) : ℕ := (completion z - d) + (d - completion z)

private def cost (d : ℕ) (z : Job × ℕ) : ℕ := z.1.2 * devOf d z

private def makeRow (d fuel : ℕ) (z : Job × ℕ) (zs : List (Job × ℕ)) : Row :=
  (z.2, completion z, plen z, devOf d z, cost d z, cost d z + (zs.map (cost d)).sum,
    plen z + (zs.map plen).sum, zs.length + 1, digits z.1.2 fuel (devOf d z))

private def makeRows (d fuel : ℕ) : List (Job × ℕ) → List Row
  | [] => []
  | z :: zs => makeRow d fuel z zs :: makeRows d fuel zs

@[simp] private theorem makeRows_length (d fuel : ℕ) (zs : List (Job × ℕ)) :
    (makeRows d fuel zs).length = zs.length := by
  induction zs <;> simp_all [makeRows]

private theorem makeRows_head (d fuel : ℕ) (zs : List (Job × ℕ)) :
    total ((makeRows d fuel zs).headD rowZero) = (zs.map (cost d)).sum ∧
      psum ((makeRows d fuel zs).headD rowZero) = (zs.map plen).sum ∧
      index ((makeRows d fuel zs).headD rowZero) = zs.length := by
  cases zs <;> exact ⟨rfl, rfl, rfl⟩

private theorem makeRows_chain (d fuel : ℕ) (zs : List (Job × ℕ)) :
    chain rowRel rowZero (makeRows d fuel zs) := by
  induction zs with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨ht, hp, hi⟩ := makeRows_head d fuel zs
    exact ⟨⟨congrArg (cost d z + ·) ht.symm, congrArg (plen z + ·) hp.symm,
      congrArg (· + 1) hi.symm⟩, ih⟩

private theorem makeRows_get (d fuel : ℕ) (zs : List (Job × ℕ)) (k : ℕ)
    (hk : k < zs.length) :
    ∃ tl, (makeRows d fuel zs)[k]'(by simpa using hk) = makeRow d fuel zs[k] tl := by
  induction zs generalizing k with
  | nil => simp at hk
  | cons z zs ih =>
    cases k with
    | zero => exact ⟨zs, rfl⟩
    | succ k =>
      obtain ⟨tl, ht⟩ := ih k (by simpa using hk)
      exact ⟨tl, ht⟩

private theorem cost_eq (d : ℕ) (z : Job × ℕ) :
    cost d z = z.1.2 * (((z.2 + z.1.1 : ℕ) : ℤ) - d).natAbs := by
  rw [cost, devOf, completion, natAbs_sub]

private theorem cost_sum {i : WeightedEarlinessTardinessCommonDueDateInstance}
    (S : Fin i.1.length → ℕ) :
    ((List.ofFn fun t => (i.1.get t, S t)).map (cost i.2.1)).sum =
      ∑ t, (i.1.get t).2 * (((S t + (i.1.get t).1 : ℕ) : ℤ) - i.2.1).natAbs := by
  rw [List.map_ofFn, Fin.sum_ofFn]
  exact Finset.sum_congr rfl (fun t _ => cost_eq _ _)

private theorem plen_sum {i : WeightedEarlinessTardinessCommonDueDateInstance}
    (S : Fin i.1.length → ℕ) :
    ((List.ofFn fun t => (i.1.get t, S t)).map plen).sum = (i.1.map Prod.fst).sum := by
  rw [List.map_ofFn, Fin.sum_ofFn, list_sum_get]
  rfl

private theorem makeRows_checked {i : WeightedEarlinessTardinessCommonDueDateInstance}
    {S : Fin i.1.length → ℕ} (hw : WellFormed i)
    (hs : ∀ j k, j ≠ k → S j + (i.1.get j).1 ≤ S k ∨ S k + (i.1.get k).1 ≤ S j)
    (hb : ∑ j, (i.1.get j).2 * (((S j + (i.1.get j).1 : ℕ) : ℤ) - i.2.1).natAbs ≤ i.2.2)
    {fuel : ℕ} (hfuel : ∀ t, devOf i.2.1 (i.1.get t, S t) < 2 ^ fuel) :
    checked i (makeRows i.2.1 fuel (List.ofFn fun t => (i.1.get t, S t))) := by
  let zs := List.ofFn fun t => (i.1.get t, S t)
  let rs := makeRows i.2.1 fuel zs
  have hlen : i.1.length = rs.length := by simp [rs, zs]
  have hrAt (t : Fin i.1.length) : ∃ tl, rs.get (Fin.cast hlen t) =
      makeRow i.2.1 fuel (i.1.get t, S t) tl := by
    obtain ⟨tl, ht⟩ := makeRows_get i.2.1 fuel zs t.val (by simp [zs])
    exact ⟨tl, by simpa [rs, zs] using ht⟩
  refine ⟨hlen, (zip_forall hlen).mpr ?_, makeRows_chain _ fuel zs, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨tl, ht⟩ := hrAt t
    rw [ht]
    refine ⟨hw.1 _ (List.get_mem _ t), rfl, rfl, ?_, digits_ok _ _ _ (hfuel t)⟩
    change (S t + (i.1.get t).1) + devOf i.2.1 (i.1.get t, S t) = i.2.1 ∨
      i.2.1 + devOf i.2.1 (i.1.get t, S t) = S t + (i.1.get t).1
    simp only [devOf, completion]
    omega
  · intro p hp q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hq
    let t : Fin i.1.length := ⟨k, by simpa [hlen] using hk⟩
    let u : Fin i.1.length := ⟨l, by simpa [hlen] using hl⟩
    by_cases he : t = u
    · have : k = l := congrArg Fin.val he
      subst l
      exact Or.inl rfl
    · obtain ⟨tl, ht⟩ := hrAt t
      obtain ⟨ul, hu⟩ := hrAt u
      change separated (rs.get (Fin.cast hlen t)) (rs.get (Fin.cast hlen u))
      rw [ht, hu]
      exact Or.inr (hs t u he)
  · change total ((makeRows i.2.1 fuel zs).headD rowZero) ≤ i.2.2
    rw [(makeRows_head _ fuel zs).1, cost_sum]
    exact hb
  · change psum ((makeRows i.2.1 fuel zs).headD rowZero) ≤ i.2.1
    rw [(makeRows_head _ fuel zs).2.1, plen_sum]
    exact hw.2

private theorem normalize {i : WeightedEarlinessTardinessCommonDueDateInstance}
    (hw : WellFormed i) (hf : WeightedEarlinessTardinessCommonDueDateFeasible i) :
    ∃ S : Fin i.1.length → ℕ,
      (∀ j k, j ≠ k → S j + (i.1.get j).1 ≤ S k ∨ S k + (i.1.get k).1 ≤ S j) ∧
      ∑ j, (i.1.get j).2 * (((S j + (i.1.get j).1 : ℕ) : ℤ) - i.2.1).natAbs ≤ i.2.2 ∧
      ∀ t, S t + (i.1.get t).1 ≤ i.2.1 + i.2.2 + i.1.length * i.2.1 := by
  obtain ⟨S, hs, hc⟩ := hf
  have hp (t : Fin i.1.length) : (i.1.get t).1 ≤ i.2.1 :=
    (List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem i.1 t))).trans hw.2
  have hpos (t : Fin i.1.length) (h : 0 < (i.1.get t).2) :
      S t + (i.1.get t).1 ≤ i.2.1 + i.2.2 := by
    have h₁ := (Finset.single_le_sum
      (f := fun j => (i.1.get j).2 * (((S j + (i.1.get j).1 : ℕ) : ℤ) - i.2.1).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans hc
    have h₂ := Int.le_natAbs (a := ((S t + (i.1.get t).1 : ℕ) : ℤ) - i.2.1)
    generalize (((S t + (i.1.get t).1 : ℕ) : ℤ) - i.2.1).natAbs = e at h₁ h₂
    have h₃ : e ≤ (i.1.get t).2 * e := Nat.le_mul_of_pos_left _ h
    omega
  have hstep (t : Fin i.1.length) (k : ℕ) (hk : t.val < k) :
      t.val * i.2.1 + (i.1.get t).1 ≤ k * i.2.1 := by
    have := Nat.mul_le_mul_right i.2.1 (show t.val + 1 ≤ k from hk)
    rw [Nat.succ_mul] at this
    have := hp t
    omega
  let T (t : Fin i.1.length) : ℕ :=
    if 0 < (i.1.get t).2 then S t else i.2.1 + i.2.2 + t.val * i.2.1
  refine ⟨T, ?_, ?_, ?_⟩
  · intro j k hjk
    by_cases hj : 0 < (i.1.get j).2 <;> by_cases hk : 0 < (i.1.get k).2
    · simpa only [T, hj, hk, ↓reduceIte] using hs j k hjk
    · simp only [T, hj, hk, ↓reduceIte]
      exact Or.inl ((hpos j hj).trans (Nat.le_add_right _ _))
    · simp only [T, hj, hk, ↓reduceIte]
      exact Or.inr ((hpos k hk).trans (Nat.le_add_right _ _))
    · simp only [T, hj, hk, ↓reduceIte]
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with h | h
      · have := hstep j k h
        exact Or.inl (by omega)
      · have := hstep k j h
        exact Or.inr (by omega)
  · refine le_trans (Finset.sum_le_sum fun t _ => ?_) hc
    by_cases h : 0 < (i.1.get t).2
    · simp only [T, h, ↓reduceIte, le_refl]
    · rw [Nat.eq_zero_of_not_pos h]
      simp
  · intro t
    by_cases h : 0 < (i.1.get t).2
    · simp only [T, h, ↓reduceIte]
      exact (hpos t h).trans (Nat.le_add_right _ _)
    · simp only [T, h, ↓reduceIte]
      have := hstep t i.1.length t.isLt
      omega

private theorem encode_pair_length {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem digits_length_bound (B m k n : ℕ) (hB : 1 ≤ B) (hn : n < 2 ^ B)
    (hp : m * n < 2 ^ B) : (bitEncode (digits m k n)).length ≤ k * (10 * B + 5) := by
  induction k generalizing n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have e₁ : n.size ≤ B := Nat.size_le.mpr hn
    have e₂ : (m * n).size ≤ B := Nat.size_le.mpr hp
    have e₃ : (n % 2).size ≤ B := by
      exact (Nat.size_le.mpr (show n % 2 < 2 ^ 1 by omega)).trans hB
    have hn' : n / 2 ≤ n := Nat.div_le_self _ _
    have ht := ih (n / 2) (hn'.trans_lt hn) ((Nat.mul_le_mul_left _ hn').trans_lt hp)
    change (delimit (bitEncode (n, m * n, n % 2)) ++
      bitEncode (digits m k (n / 2))).length ≤ (k + 1) * (10 * B + 5)
    rw [List.length_append, length_delimit, encode_pair_length, encode_pair_length,
      BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.length_bitEncode, Nat.add_mul]
    omega

private theorem rows_length_bound (d B : ℕ) (zs : List (Job × ℕ)) (hB : 1 ≤ B)
    (hz : zs.length ≤ B) (hc : (zs.map (cost d)).sum < 2 ^ B)
    (hp : (zs.map plen).sum < 2 ^ B)
    (h : ∀ z ∈ zs, completion z < 2 ^ B ∧ devOf d z < 2 ^ B) :
    (bitEncode (makeRows d B zs)).length ≤
      zs.length * (2 * (16 * B + 8 + B * (10 * B + 5)) + 1) := by
  induction zs with
  | nil => exact Nat.zero_le _
  | cons z zs ih =>
    have ⟨he, hv⟩ := h z (by simp)
    simp only [List.map_cons, List.sum_cons] at hc hp
    have hc' : cost d z < 2 ^ B := by omega
    have hs : z.2 < 2 ^ B := by simp only [completion] at he; omega
    have hl : plen z < 2 ^ B := by omega
    have hi : (zs.length + 1).size ≤ B :=
      Nat.size_le.mpr ((show zs.length + 1 ≤ B from hz).trans_lt (Nat.lt_two_pow_self))
    have hd := digits_length_bound B z.1.2 B (devOf d z) hB hv hc'
    have hr := ih (by simpa using Nat.le_of_succ_le hz) (by omega) (by omega)
      (fun a ha => h a (by simp [ha]))
    have hb : (bitEncode (makeRow d B z zs)).length ≤ 16 * B + 8 + B * (10 * B + 5) := by
      simp only [makeRow, encode_pair_length, BinaryNatEncoding.length_bitEncode]
      have hs' := Nat.size_le.mpr hs
      have he' := Nat.size_le.mpr he
      have hl' := Nat.size_le.mpr hl
      have hv' := Nat.size_le.mpr hv
      have hc'' := Nat.size_le.mpr hc'
      have hc''' := Nat.size_le.mpr hc
      have hp' := Nat.size_le.mpr hp
      omega
    change (delimit (bitEncode (makeRow d B z zs)) ++ bitEncode (makeRows d B zs)).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem size_le_of_decode {s : Bits} {n : ℕ} (h : bitDecode s = some n) :
    n.size ≤ s.length + 1 := by
  have hs := Cslib.Complexity.FramedCNF.length_normalizeNat_le s
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, nat_of_decode h,
    BinaryNatEncoding.length_encodeNat] at hs
  exact hs

private theorem certificate_short {x : Bits}
    {i : WeightedEarlinessTardinessCommonDueDateInstance} (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.1 < 2 ^ (x.length + 1) ∧ i.2.2 < 2 ^ (x.length + 1) := by
  obtain ⟨js, k, he, _, hk⟩ := decoded_pair_parts hx
  obtain ⟨db, kb, he₂, hd, hkk⟩ := decoded_pair_parts hk
  have hlen : k.length ≤ x.length := by rw [he, List.length_append]; omega
  have hlen₂ : db.length ≤ k.length ∧ kb.length ≤ k.length := by
    rw [he₂, List.length_append, length_delimit]; omega
  exact ⟨decoded_fst_list_length_le hx,
    Nat.size_le.mp ((size_le_of_decode hd).trans (by omega)),
    Nat.size_le.mp ((size_le_of_decode hkk).trans (by omega))⟩

private theorem representation (x : Bits) :
    weightedEarlinessTardinessCommonDueDateDec x ↔
      ∃ w : Bits, w.length ≤ (Polynomial.C 200 * (Polynomial.X + Polynomial.C 2) ^ 3 :
        Polynomial ℕ).eval x.length ∧ verify (x, w) := by
  cases hx : bitDecode (α := WeightedEarlinessTardinessCommonDueDateInstance) x with
  | none => simp [weightedEarlinessTardinessCommonDueDateDec, verify, hx]
  | some i =>
    simp only [weightedEarlinessTardinessCommonDueDateDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨S, hs, hb, hM⟩ := normalize hw hf
      let B := 2 * x.length + 3
      let zs := List.ofFn fun t => (i.1.get t, S t)
      let rows := makeRows i.2.1 B zs
      obtain ⟨hn, hd, hK⟩ := certificate_short hx
      have hY : x.length < 2 ^ x.length := Nat.lt_two_pow_self
      rw [pow_succ] at hd hK
      have hB : 2 ^ B = 8 * (2 ^ x.length * 2 ^ x.length) := by
        rw [show B = x.length + x.length + 3 by omega, pow_add, pow_add]
        ring
      have hMB : i.2.1 + i.2.2 + i.1.length * i.2.1 < 2 ^ B := by
        rw [hB]
        have hnd : i.1.length * i.2.1 ≤ 2 ^ x.length * (2 ^ x.length * 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h1 : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
        nlinarith
      have hcomp (t : Fin i.1.length) :
          completion (i.1.get t, S t) < 2 ^ B ∧ devOf i.2.1 (i.1.get t, S t) < 2 ^ B := by
        have := hM t
        simp only [devOf, completion]
        constructor <;> omega
      have hb' : (bitEncode rows).length ≤
          zs.length * (2 * (16 * B + 8 + B * (10 * B + 5)) + 1) := by
        apply rows_length_bound i.2.1 B zs (by omega) (by simp [zs, B]; omega)
        · rw [cost_sum]
          omega
        · rw [plen_sum]
          have := hw.2
          omega
        · intro z hz
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
          have ht : k < i.1.length := by simpa [zs] using hk
          simpa [zs] using hcomp ⟨k, ht⟩
      refine ⟨bitEncode rows, hb'.trans ?_, ?_⟩
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X]
        have hlen : zs.length ≤ x.length := by simp [zs]; omega
        calc
          _ ≤ x.length * (2 * (16 * B + 8 + B * (10 * B + 5)) + 1) := Nat.mul_le_mul_right _ hlen
          _ ≤ 200 * (x.length + 2) ^ 3 := by
            dsimp only [B]
            nlinarith only [Nat.zero_le x.length, Nat.zero_le (x.length ^ 2),
              Nat.zero_le (x.length ^ 3)]
      · have hv : checkRaw x (bitEncode rows) = true :=
          (checkRaw_eq hx (bitDecode_bitEncode rows)).mpr
            (makeRows_checked hw hs hb (fun t => (hcomp t).2))
        simp [verify, hx, hv]
    · rintro ⟨w, _, h⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hx, hw] at h
      | some rs =>
        have hc : checkRaw x w = true := by simpa [verify, hx, hw] using h
        exact checked_sound ((checkRaw_eq hx hw).mp hc)

end Helpers

/-- **WEIGHTED EARLINESS-TARDINESS ABOUT A COMMON DUE DATE belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem weightedEarlinessTardinessCommonDueDate_mem_NP :
    weightedEarlinessTardinessCommonDueDateDec ∈ Cslib.Complexity.NP
    := by
  exact ⟨_, verify, polyVerify, representation⟩

end MetaMathlibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDate
