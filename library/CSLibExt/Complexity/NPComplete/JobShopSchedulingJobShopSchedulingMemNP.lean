/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Data.List.Basic
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.JobShopSchedulingDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# JOB-SHOP SCHEDULING belongs to NP

`jobShopScheduling_mem_NP` uses a certificate of start and finish times, with the
processor repeated in each certificate entry so that conflicts can be checked across jobs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.JobShopScheduling

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (ssCheck ssCheck_encode pick)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private theorem polyConstBits (c : List Bool) : IsPolyTime (fun _ : List Bool => c) := by
  let step (_ : Unit) (_ : Bool) : Unit × List Bool := ((), [])
  have he (s : List Bool) : scan step (fun _ => c) () s = c := by
    induction s <;> simp_all [scan, step]
  have hf : scan step (fun _ => c) () = fun _ => c := funext he
  rw [← hf]
  exact polyScan step (fun _ => c) ()

private theorem polyIdBits : IsPolyTime (id : List Bool → List Bool) := by
  let step (_ : Unit) (b : Bool) : Unit × List Bool := ((), [b])
  have he : scan step (fun _ => []) () = id := by
    funext s
    induction s <;> simp_all [scan, step]
  rw [← he]
  exact polyScan step (fun _ => []) ()

private def suffixStep (P : List Bool → List Bool → Bool) (s : List Bool) : List Bool :=
  ((s.headD false) && (s.tail.isEmpty || P (firstFrame s.tail) (afterFrame s.tail))) ::
    afterFrame s.tail

-- Keep a verdict bit followed by the unvisited frames. Each step consumes one frame.
private def suffixAll (P : List Bool → List Bool → Bool) (s : List Bool) : Bool :=
  ((suffixStep P)^[ (bitEncode (true :: s)).length + 1 ] (true :: s)).headD false

private theorem polySuffixAll {P : List Bool → List Bool → Bool}
    (hP : IsPolyTime (fun s => P (firstFrame s) (afterFrame s))) : IsPolyTime (suffixAll P) := by
  have hb := combine Bool.and (polyHead polyIdBits)
    (combine Bool.or (polyTail.comp polyIsEmpty) (polyTail.comp hP))
  have hs : IsPolyTime (suffixStep P) :=
    polyAppend (hb.comp isPolyTime_singleton) (polyTail.comp polyAfterFrame)
  have hi := hs.iterate 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have htail : s.tail.length ≤ s.length := by cases s <;> simp
    have h := (length_afterFrame_le s.tail).trans htail
    simp only [suffixStep, List.length_cons]
    omega)
  exact ((polyAppend (polyConstBits [true]) polyIdBits).comp hi).comp (polyHead polyIdBits)

private def frames (bs : List (List Bool)) : List Bool := (bs.map delimit).flatten

private def checkSuffixes (P : List Bool → List Bool → Bool) : List (List Bool) → Bool
  | [] => true
  | b :: bs => P b (frames bs) && checkSuffixes P bs

private theorem suffix_iterate (P : List Bool → List Bool → Bool) (n : ℕ)
    (bs : List (List Bool)) (v : Bool) (h : bs.length ≤ n) :
    (suffixStep P)^[n] (v :: frames bs) = [v && checkSuffixes P bs] := by
  induction n generalizing bs v with
  | zero =>
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst bs
    simp [frames, checkSuffixes]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases bs with
    | nil =>
      simpa [suffixStep, frames, checkSuffixes] using ih [] v (by simp)
    | cons b bs =>
      have he : (delimit b ++ frames bs).isEmpty = false := by cases b <;> rfl
      have hn : bs.length ≤ n := by simpa using h
      simp only [suffixStep, List.headD_cons, List.tail_cons, frames, List.map_cons,
        List.flatten_cons, show (delimit b ++ (List.map delimit bs).flatten).isEmpty = false
          from he, Bool.false_or, firstFrame_delimit, afterFrame_delimit]
      simpa only [frames, checkSuffixes, Bool.and_assoc] using ih bs (v && P b (frames bs)) hn

private theorem decodeList (α : Type) [BitstringEncoding α] (bs : List (List Bool)) :
    bitDecode (α := List α) (frames bs) = bs.mapM bitDecode := by
  change ((undelimitBlocks (frames bs)).bind (List.mapM bitDecode)) = _
  simp [frames, undelimitBlocks_flatten_delimit]

private theorem suffix_decode {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → Bool} {Q : α → List α → Bool}
    {s : List Bool} {as : List α} (hs : bitDecode s = some as)
    (hP : ∀ p ps a as, bitDecode p = some a → bitDecode ps = some as → P p ps = Q a as) :
    suffixAll P s = (as.tails.zip as).all (fun pair => Q pair.2 pair.1.tail) := by
  change ((undelimitBlocks s).bind (List.mapM bitDecode)) = some as at hs
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hs
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have he : s = frames bs := blocks_decode_sound hb
  have hl := blocks_length_le hb
  rw [he] at hl
  unfold suffixAll
  rw [length_bitEncode_bits, he, suffix_iterate]
  · simp only [List.headD_cons, Bool.true_and]
    clear hs hb he hl hm s
    induction hf with
    | nil => rfl
    | cons hd hr ih =>
      have ht := List.mapM_eq_some_iff_forall₂.mpr hr
      simp only [checkSuffixes, List.tails_cons, List.zip_cons_cons, List.tail_cons,
        List.all_cons, hP _ _ _ _ hd ((decodeList α _).trans ht), ih]
  · simp only [List.length_cons]
    omega

private theorem tails_zip_all {α : Type} (Q : α → List α → Bool) :
    ∀ as : List α, (as.tails.zip as).all (fun pair => Q pair.2 pair.1.tail) = true ↔
      ∀ k (h : k < as.length), Q as[k] (as.drop (k + 1)) = true := by
  intro as
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.tails_cons, List.zip_cons_cons, List.tail_cons, List.all_cons,
      Bool.and_eq_true, ih]
    constructor
    · rintro ⟨ha, hs⟩ k hk
      cases k with
      | zero => exact ha
      | succ k => exact hs k (by simpa using hk)
    · intro h
      exact ⟨h 0 (by simp), fun k hk => h (k + 1) (by simpa using hk)⟩

private theorem pairwise_suffix {α : Type} (R : α → α → Prop) {as : List α} :
    (∀ k (hk : k < as.length), ∀ b ∈ as.drop (k + 1), R as[k] b) ↔ as.Pairwise R := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.pairwise_cons, ← ih]
    constructor
    · intro h
      exact ⟨h 0 (by simp), fun k hk => h (k + 1) (by simpa using hk)⟩
    · rintro ⟨ha, hs⟩ k hk
      cases k with
      | zero => exact ha
      | succ k => exact hs k (by simpa using hk)

private theorem natField {s : List Bool} {n : ℕ} (h : bitDecode s = some n) :
    decodeNat s = n := Option.some.inj h

private def sumCheck (l s f : List Bool) : Bool :=
  ssCheck (delimit (normalizeNat f) ++ delimit (normalizeNat s) ++
    delimit (normalizeNat l)) [true, true]

private theorem sumCheck_spec (l s f : List Bool) :
    sumCheck l s f = true ↔ decodeNat s + decodeNat l = decodeNat f := by
  rw [sumCheck, List.append_assoc]
  simp only [normalizeNat_eq_encode_decode]
  have he : encodeSS [decodeNat s, decodeNat l] (decodeNat f) =
      delimit (encodeNat (decodeNat f)) ++
        (delimit (encodeNat (decodeNat s)) ++ delimit (encodeNat (decodeNat l))) := by
    simp [encodeSS]
  rw [← he, ssCheck_encode]
  simp [pick]

private theorem polySumCheck {l s f : List Bool → List Bool}
    (hl : IsPolyTime l) (hs : IsPolyTime s) (hf : IsPolyTime f) :
    IsPolyTime (fun z => sumCheck (l z) (s z) (f z)) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have h := polyAppend (polyAppend ((hf.comp hn).comp polyDelimit)
    ((hs.comp hn).comp polyDelimit)) ((hl.comp hn).comp polyDelimit)
  exact (polyPair h (polyConstBits [true, true])).comp isPolyTime_ssCheck

private abbrev Entry := ℕ × ℕ × ℕ
private abbrev Certificate := List (List Entry)

private def proc (s : List Bool) : List Bool := firstFrame s
private def start (s : List Bool) : List Bool := firstFrame (afterFrame s)
private def finish (s : List Bool) : List Bool := afterFrame (afterFrame s)

private theorem entryFields {s : List Bool} {e : Entry} (h : bitDecode s = some e) :
    decodeNat (proc s) = e.1 ∧ decodeNat (start s) = e.2.1 ∧ decodeNat (finish s) = e.2.2 := by
  obtain ⟨hp, hs⟩ := decode_pair_fields h
  obtain ⟨hs, hf⟩ := decode_pair_fields hs
  exact ⟨natField hp, natField hs, natField hf⟩

private def taskCheck (bounds task entry : List Bool) : Bool :=
  decide (decodeNat (afterFrame task) = decodeNat (proc entry)) &&
  decide (0 < decodeNat (proc entry)) &&
  !decide (decodeNat (firstFrame bounds) < decodeNat (proc entry)) &&
  sumCheck (firstFrame task) (start entry) (finish entry) &&
  !decide (decodeNat (afterFrame bounds) < decodeNat (finish entry))

private def TaskCheck (m d : ℕ) (t : ℕ × ℕ) (e : Entry) : Prop :=
  t.2 = e.1 ∧ 0 < e.1 ∧ e.1 ≤ m ∧ e.2.1 + t.1 = e.2.2 ∧ e.2.2 ≤ d

private theorem taskCheck_spec {m d : ℕ} {t : ℕ × ℕ} {e : Entry}
    {bounds task entry : List Bool}
    (hm : decodeNat (firstFrame bounds) = m) (hd : decodeNat (afterFrame bounds) = d)
    (ht : bitDecode task = some t) (he : bitDecode entry = some e) :
    taskCheck bounds task entry = true ↔ TaskCheck m d t e := by
  obtain ⟨hl, hp⟩ := decode_pair_fields ht
  obtain ⟨hp', hs, hf⟩ := entryFields he
  simp only [taskCheck, Bool.and_eq_true, decide_eq_true_eq, sumCheck_spec, natField hl,
    natField hp, hp', hs, hf, hm, hd, TaskCheck, Bool.not_eq_true', decide_eq_false_iff_not,
    Nat.not_lt]
  tauto

private theorem polyTaskCheck :
    IsPolyTime fun s => taskCheck (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hb := polyFirstFrame
  have ht := polyAfterFrame.comp polyFirstFrame
  have he := polyAfterFrame.comp polyAfterFrame
  have hp := he.comp polyFirstFrame
  have hs := (he.comp polyAfterFrame).comp polyFirstFrame
  have hf := he.comp polyAfterFrame |>.comp polyAfterFrame
  have h₁ := polyNatEq (ht.comp polyAfterFrame) hp
  have h₂ := polyNatLt (polyConstBits []) hp
  have h₃ := polyNotB (polyNatLt (hb.comp polyFirstFrame) hp)
  have h₄ := polySumCheck (ht.comp polyFirstFrame) hs hf
  have h₅ := polyNotB (polyNatLt (hb.comp polyAfterFrame) hf)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and h₁ h₂) h₃) h₄) h₅

private def Adjacent (a b : Entry) : Prop := a.1 ≠ b.1 ∧ a.2.2 ≤ b.2.1

private def adjCheck (a b : List Bool) : Bool :=
  !decide (decodeNat (proc a) = decodeNat (proc b)) &&
    !decide (decodeNat (start b) < decodeNat (finish a))

private def nextCheck (a rest : List Bool) : Bool :=
  rest.isEmpty || adjCheck a (firstFrame rest)

private def Separate (a b : Entry) : Prop :=
  a.1 ≠ b.1 ∨ (a.2.1 < b.2.1 ∧ a.2.2 ≤ b.2.1) ∨ (b.2.1 < a.2.1 ∧ b.2.2 ≤ a.2.1)

private theorem separate_symm {a b : Entry} : Separate a b → Separate b a := by
  rintro (h | h | h)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

private def sepCheck (a b : List Bool) : Bool :=
  !decide (decodeNat (proc a) = decodeNat (proc b)) ||
    (decide (decodeNat (start a) < decodeNat (start b)) &&
      !decide (decodeNat (start b) < decodeNat (finish a))) ||
    (decide (decodeNat (start b) < decodeNat (start a)) &&
      !decide (decodeNat (start a) < decodeNat (finish b)))

private theorem polyNextCheck :
    IsPolyTime (fun s => nextCheck (firstFrame s) (afterFrame s)) := by
  have ha := polyFirstFrame
  have hb := polyAfterFrame.comp polyFirstFrame
  exact combine Bool.or (polyAfterFrame.comp polyIsEmpty) (combine Bool.and
    (polyNotB (polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame)))
    (polyNotB (polyNatLt ((hb.comp polyAfterFrame).comp polyFirstFrame)
      ((ha.comp polyAfterFrame).comp polyAfterFrame))))

private theorem polySepCheck :
    IsPolyTime (fun s => sepCheck (firstFrame s) (afterFrame s)) := by
  have ha := polyFirstFrame
  have hb := polyAfterFrame
  have hsa := (ha.comp polyAfterFrame).comp polyFirstFrame
  have hsb := (hb.comp polyAfterFrame).comp polyFirstFrame
  have hfa := (ha.comp polyAfterFrame).comp polyAfterFrame
  have hfb := (hb.comp polyAfterFrame).comp polyAfterFrame
  exact combine Bool.or (combine Bool.or
    (polyNotB (polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame)))
    (combine Bool.and (polyNatLt hsa hsb) (polyNotB (polyNatLt hsb hfa))))
    (combine Bool.and (polyNatLt hsb hsa) (polyNotB (polyNatLt hsa hfb)))

open Classical in
private theorem sepCheck_spec {p q : List Bool} {a b : Entry}
    (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    sepCheck p q = decide (Separate a b) := by
  obtain ⟨ha, hs, hf⟩ := entryFields hp
  obtain ⟨hb, hs', hf'⟩ := entryFields hq
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [sepCheck, ha, hb, hs, hs', hf, hf', Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt, Separate]
  exact or_assoc

private def against (a row : List Bool) : Bool := allF sepCheck a row

private def cross (row other : List Bool) : Bool :=
  allF (fun o a => against a o) other row

private def across (row rest : List Bool) : Bool := allF cross row rest

private def jobCheck (bounds job row : List Bool) : Bool :=
  !job.isEmpty && all2 taskCheck bounds job row &&
    suffixAll nextCheck row && suffixAll against row

private theorem polyAgainst {a r : List Bool → List Bool} (ha : IsPolyTime a)
    (hr : IsPolyTime r) : IsPolyTime (fun s => against (a s) (r s)) :=
  polyAllF polySepCheck ha hr

private theorem polyCross : IsPolyTime (fun s => cross (firstFrame s) (afterFrame s)) :=
  polyAllF (P := fun o a => against a o) (polyAgainst polyAfterFrame polyFirstFrame)
    polyAfterFrame polyFirstFrame

private theorem polyJobCheck :
    IsPolyTime fun s => jobCheck (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
  combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB ((polyAfterFrame.comp polyFirstFrame).comp polyIsEmpty))
    (polyAll2 polyTaskCheck polyFirstFrame (polyAfterFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame)))
    ((polyAfterFrame.comp polyAfterFrame).comp (polySuffixAll polyNextCheck)))
    ((polyAfterFrame.comp polyAfterFrame).comp
      (polySuffixAll (polyAgainst polyFirstFrame polyAfterFrame)))

private def verifyRaw (x w : List Bool) : Bool :=
  (bitDecode (α := JobShopSchedulingInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome &&
    decide (0 < decodeNat (firstFrame x)) &&
    decide (0 < decodeNat (afterFrame (afterFrame x))) &&
    all2 jobCheck (delimit (firstFrame x) ++ afterFrame (afterFrame x))
      (firstFrame (afterFrame x)) w &&
    suffixAll across w

private def verify (q : List Bool × List Bool) : Bool := verifyRaw q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  let x (s : List Bool) := unframeBits (firstFrame s)
  let w (s : List Bool) := unframeBits (afterFrame s)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx : IsPolyTime x := polyFirstFrame.comp hu
  have hw : IsPolyTime w := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hdx := polyDecodable_prod hn (polyDecodable_prod
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod hn hn))) hn) x hx
  have hdw := polyDecodable_list (polyDecodable_list
    (polyDecodable_prod hn (polyDecodable_prod hn hn))) w hw
  have hm := hx.comp polyFirstFrame
  have hr := hx.comp polyAfterFrame
  have hd := hr.comp polyAfterFrame
  have hj := hr.comp polyFirstFrame
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hdx hdw) (polyNatLt (polyConstBits []) hm))
    (polyNatLt (polyConstBits []) hd))
    (polyAll2 polyJobCheck (polyPack hm hd) hj hw))
    (hw.comp (polySuffixAll (polyAllF polyCross polyFirstFrame polyAfterFrame)))
  apply polyEncoded (f := fun s => [(verifyRaw (x s) (w s))])
  · exact (show IsPolyTime (fun s => verifyRaw (x s) (w s)) from h).comp
      isPolyTime_singleton
  · rintro ⟨a, b⟩
    change [verifyRaw (x (delimit (bitEncode a) ++ bitEncode b))
      (w (delimit (bitEncode a) ++ bitEncode b))] = _
    simp [x, w, verify, unframeBits_encode]
    rfl

private def Aligned {α β : Type} (R : α → β → Prop) (as : List α) (bs : List β) : Prop :=
  as.length = bs.length ∧ ∀ k (ha : k < as.length) (hb : k < bs.length), R as[k] bs[k]

private theorem zip_spec {α β : Type} {R : α → β → Prop} [DecidableRel R]
    (as : List α) (bs : List β) :
    (decide (as.length = bs.length) && (as.zip bs).all (fun p => decide (R p.1 p.2))) =
      true ↔ Aligned R as bs := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Aligned]
  constructor
  · rintro ⟨hlen, h⟩
    refine ⟨hlen, fun k ha hb => ?_⟩
    have hk : k < (as.zip bs).length := by simp [List.length_zip, ha, hb]
    have hh := h (as.zip bs)[k] (List.getElem_mem hk)
    rw [List.getElem_zip] at hh
    exact hh
  · rintro ⟨hlen, h⟩
    refine ⟨hlen, ?_⟩
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zip, Nat.lt_min] at hk
    simpa only [List.getElem_zip] using h k hk.1 hk.2

open Classical in
private theorem nextCheck_spec {p r : List Bool} {a : Entry} {as : List Entry}
    (hp : bitDecode p = some a) (hr : bitDecode r = some as) :
    nextCheck p r = decide (∀ b ∈ as.head?, Adjacent a b) := by
  change ((undelimitBlocks r).bind (List.mapM bitDecode)) = some as at hr
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hr
  have her := blocks_decode_sound hb
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  subst r
  cases hfa with
  | nil => simp [nextCheck]
  | @cons q b bs as hq _ =>
    obtain ⟨ha, _, hf⟩ := entryFields hp
    obtain ⟨hb, hs, _⟩ := entryFields hq
    have he : (delimit q ++ (bs.map delimit).flatten).isEmpty = false := by cases q <;> rfl
    apply Bool.eq_iff_iff.mpr
    simp [nextCheck, he, adjCheck, ha, hb, hs, hf, Adjacent]

open Classical in
private theorem next_spec {r : List Bool} {as : List Entry}
    (hr : bitDecode r = some as) :
    suffixAll nextCheck r = true ↔
      ∀ k (hk : k + 1 < as.length), Adjacent as[k] as[k + 1] := by
  rw [suffix_decode hr (fun _ _ _ _ hp hs => nextCheck_spec hp hs),
    tails_zip_all (fun a r => decide (∀ b ∈ r.head?, Adjacent a b))]
  simp only [decide_eq_true_eq]
  constructor
  · intro h k hk
    exact h k (by omega) _ (by simp [List.head?_drop, List.getElem?_eq_getElem hk])
  · intro h k hk b hb
    simp only [List.head?_drop] at hb
    by_cases hn : k + 1 < as.length
    · simp [List.getElem?_eq_getElem hn] at hb
      simpa [← hb] using h k hn
    · simp [List.getElem?_eq_none (by omega : as.length ≤ k + 1)] at hb

open Classical in
private theorem against_decode {p r : List Bool} {a : Entry} {as : List Entry}
    (hp : bitDecode p = some a) (hr : bitDecode r = some as) :
    against p r = as.all (fun b => decide (Separate a b)) :=
  allF_decode hr (fun _ _ hq => sepCheck_spec hp hq)

open Classical in
private theorem within_spec {r : List Bool} {as : List Entry} (hr : bitDecode r = some as) :
    suffixAll against r = true ↔ as.Pairwise Separate := by
  rw [suffix_decode hr (fun _ _ _ _ hp ht => against_decode hp ht),
    tails_zip_all (fun a r => r.all (fun b => decide (Separate a b))), ← pairwise_suffix]
  simp [List.all_eq_true]

private def Cross (as bs : List Entry) : Prop := ∀ a ∈ as, ∀ b ∈ bs, Separate a b

open Classical in
private theorem cross_decode {p r : List Bool} {as bs : List Entry}
    (hp : bitDecode p = some as) (hr : bitDecode r = some bs) :
    cross p r = decide (Cross as bs) := by
  rw [cross, allF_decode (P := fun o a => against a o) (c := r)
    (Q := fun a => bs.all (fun b => decide (Separate a b))) hp
    (fun _ _ ha => against_decode ha hr)]
  apply Bool.eq_iff_iff.mpr
  simp [Cross, List.all_eq_true]

open Classical in
private theorem across_spec {w : List Bool} {cs : Certificate}
    (hw : bitDecode w = some cs) :
    suffixAll across w = true ↔ cs.Pairwise Cross := by
  unfold across
  rw [suffix_decode hw (fun _ _ _ _ hp hr =>
    allF_decode hr (fun _ _ hq => cross_decode hp hq)),
    tails_zip_all (fun a r => r.all (fun b => decide (Cross a b))), ← pairwise_suffix]
  simp [List.all_eq_true]

private def RowGood (m d : ℕ) (j : List (ℕ × ℕ)) (r : List Entry) : Prop :=
  j ≠ [] ∧ Aligned (TaskCheck m d) j r ∧
    (∀ k (hk : k + 1 < r.length), Adjacent r[k] r[k + 1]) ∧ r.Pairwise Separate

open Classical in
private theorem jobCheck_spec {m d : ℕ} {bounds p r : List Bool}
    {js : List (ℕ × ℕ)} {as : List Entry}
    (hm : decodeNat (firstFrame bounds) = m) (hd : decodeNat (afterFrame bounds) = d)
    (hp : bitDecode p = some js) (hr : bitDecode r = some as) :
    jobCheck bounds p r = decide (RowGood m d js as) := by
  have he : p.isEmpty = true ↔ js = [] := by
    constructor
    · intro h
      have : p = [] := List.isEmpty_iff.mp h
      subst p
      exact (Option.some.inj hp).symm
    · intro h
      subst js
      change ((undelimitBlocks p).bind (List.mapM bitDecode)) = some [] at hp
      obtain ⟨ps, hps, hmap⟩ := Option.bind_eq_some_iff.mp hp
      have hfa := List.mapM_eq_some_iff_forall₂.mp hmap
      cases hfa
      simp [blocks_decode_sound hps]
  have htask : all2 taskCheck bounds p r = true ↔ Aligned (TaskCheck m d) js as := by
    rw [all2_decode hp hr (Q := fun t e => decide (TaskCheck m d t e))
      (fun _ _ _ _ ht he => Bool.eq_iff_iff.mpr (by
        simpa only [decide_eq_true_eq] using taskCheck_spec hm hd ht he))]
    exact zip_spec _ _
  apply Bool.eq_iff_iff.mpr
  simp only [jobCheck, RowGood, Bool.and_eq_true, Bool.not_eq_true',
    htask, next_spec hr, within_spec hr]
  cases h : p.isEmpty <;> simp_all [and_assoc]

private def Good (i : JobShopSchedulingInstance) (cs : Certificate) : Prop :=
  0 < i.1 ∧ 0 < i.2.2 ∧ Aligned (RowGood i.1 i.2.2) i.2.1 cs ∧ cs.Pairwise Cross

private theorem verify_spec {x w : List Bool} {i : JobShopSchedulingInstance}
    {cs : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some cs) :
    verify (x, w) = true ↔ Good i cs := by
  classical
  obtain ⟨hm, hr⟩ := decode_pair_fields (show bitDecode x = some (i.1, i.2) from hx)
  obtain ⟨hj, hd⟩ := decode_pair_fields (show bitDecode (afterFrame x) = some (i.2.1, i.2.2)
    from hr)
  have hjob : all2 jobCheck (delimit (firstFrame x) ++ afterFrame (afterFrame x))
      (firstFrame (afterFrame x)) w = true ↔ Aligned (RowGood i.1 i.2.2) i.2.1 cs := by
    rw [all2_decode hj hw (Q := fun j r => decide (RowGood i.1 i.2.2 j r)) (fun _ _ _ _ hp hq =>
      jobCheck_spec (by simpa only [firstFrame_delimit] using natField hm)
        (by simpa only [afterFrame_delimit] using natField hd) hp hq)]
    exact zip_spec _ _
  simp only [verify, verifyRaw, hx, hw, Option.isSome_some, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq, natField hm, natField hd, hjob, across_spec hw, Good]
  tauto

private theorem start_finish_le {i : JobShopSchedulingInstance} {s : Task i → ℕ}
    (hc : ∀ j (k k' : Fin (i.2.1.get j).length), k'.1 = k.1 + 1 →
      s ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ s ⟨j, k'⟩)
    (hd : ∀ j (k : Fin (i.2.1.get j).length), k.1 + 1 = (i.2.1.get j).length →
      s ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ i.2.2) (t : Task i) :
    s t + taskLength i t ≤ i.2.2 := by
  obtain ⟨j, k⟩ := t
  generalize hh : (i.2.1.get j).length - k.val = n
  induction n generalizing k with
  | zero => have := k.isLt; omega
  | succ n ih =>
    by_cases h : k.val + 1 < (i.2.1.get j).length
    · let k' : Fin (i.2.1.get j).length := ⟨k.val + 1, h⟩
      have h' := ih k' (by
        change (i.2.1.get j).length - (k.val + 1) = n
        omega)
      exact (hc j k k' rfl).trans ((Nat.le_add_right _ _).trans h')
    · exact hd j k (by have := k.isLt; omega)

private def scheduleEntry {i : JobShopSchedulingInstance} (s : Task i → ℕ) (t : Task i) :
    Entry := (taskProcessor i t, s t, s t + taskLength i t)

private def scheduleRows {i : JobShopSchedulingInstance} (s : Task i → ℕ) : Certificate :=
  List.ofFn fun j : Fin i.2.1.length => List.ofFn fun k => scheduleEntry s ⟨j, k⟩

private theorem scheduleRows_length {i : JobShopSchedulingInstance} (s : Task i → ℕ) :
    (scheduleRows s).length = i.2.1.length := List.length_ofFn

private theorem scheduleRows_row {i : JobShopSchedulingInstance} (s : Task i → ℕ)
    (j : Fin i.2.1.length) :
    (scheduleRows s)[j.val]'(by rw [scheduleRows_length]; exact j.isLt) =
      List.ofFn fun k => scheduleEntry s ⟨j, k⟩ := by
  simp [scheduleRows]

private theorem good_iff {i : JobShopSchedulingInstance} :
    (∃ cs, Good i cs) ↔ WellFormed i ∧ JobShopSchedulingFeasible i := by
  classical
  constructor
  · rintro ⟨cs, hm, hd, ⟨hlen, hrow⟩, hcross⟩
    let row (j : Fin i.2.1.length) : List Entry := cs[j.val]'(hlen ▸ j.isLt)
    have hr (j : Fin i.2.1.length) : RowGood i.1 i.2.2 (i.2.1.get j) (row j) :=
      hrow j.val j.isLt (hlen ▸ j.isLt)
    let e (t : Task i) : Entry := (row t.1)[t.2.val]'((hr t.1).2.1.1 ▸ t.2.isLt)
    have ht (t : Task i) : TaskCheck i.1 i.2.2
        (i.2.1.get t.1 |>.get t.2) (e t) := (hr t.1).2.1.2 t.2.val t.2.isLt _
    have hsep (t u : Task i) (hne : t ≠ u) : Separate (e t) (e u) := by
      obtain ⟨j, k⟩ := t
      obtain ⟨l, n⟩ := u
      rcases lt_trichotomy j.val l.val with h | h | h
      · exact (List.pairwise_iff_getElem.mp hcross _ _ _ _ h) _ (List.getElem_mem _)
          _ (List.getElem_mem _)
      · have heq : j = l := Fin.ext h
        subst l
        rcases lt_trichotomy k.val n.val with h | h | h
        · exact List.pairwise_iff_getElem.mp (hr j).2.2.2 _ _ _ _ h
        · have heq : k = n := Fin.ext h
          subst n
          exact (hne rfl).elim
        · exact separate_symm (List.pairwise_iff_getElem.mp (hr j).2.2.2 _ _ _ _ h)
      · exact separate_symm ((List.pairwise_iff_getElem.mp hcross _ _ _ _ h)
          _ (List.getElem_mem _) _ (List.getElem_mem _))
    have hh (t : Task i) : taskProcessor i t = (e t).1 ∧
        (e t).2.1 + taskLength i t = (e t).2.2 ∧ (e t).2.2 ≤ i.2.2 :=
      ⟨(ht t).1, (ht t).2.2.2.1, (ht t).2.2.2.2⟩
    have ha (j : Fin i.2.1.length) (k n : Fin (i.2.1.get j).length) (h : n.val = k.val + 1) :
        Adjacent (e ⟨j, k⟩) (e ⟨j, n⟩) := by
      have hp : k.val + 1 < (row j).length := by
        rw [← (hr j).2.1.1, ← h]
        exact n.isLt
      have he := (hr j).2.2.1 k.val hp
      simpa only [e, h] using he
    refine ⟨⟨hm, ?_, ?_, ?_, hd⟩, fun t => (e t).2.1, ?_, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
      exact (hr ⟨k, hk⟩).1
    · intro j hj t hmem
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
      obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hmem
      have h := ht ⟨⟨k, hk⟩, ⟨n, hn⟩⟩
      exact ⟨h.1 ▸ h.2.1, h.1 ▸ h.2.2.1⟩
    · intro j hj
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
      rw [List.isChain_iff_getElem]
      intro n hn
      let j : Fin i.2.1.length := ⟨k, hk⟩
      have hn' : n + 1 < (i.2.1.get j).length := hn
      let a : Fin (i.2.1.get j).length := ⟨n, Nat.lt_of_succ_lt hn'⟩
      let b : Fin (i.2.1.get j).length := ⟨n + 1, hn'⟩
      have he := ha j a b rfl
      intro hp
      change taskProcessor i ⟨j, a⟩ = taskProcessor i ⟨j, b⟩ at hp
      exact he.1 ((hh ⟨j, a⟩).1.symm.trans (hp.trans (hh ⟨j, b⟩).1))
    · intro t u hp hs
      by_contra hne
      have h := hsep t u hne
      rw [Separate, ← (hh t).1, ← (hh u).1] at h
      rcases h with h | h | h <;> simp_all
    · intro t u hp hs
      have hne : u ≠ t := by intro h; subst u; exact (Nat.lt_irrefl _) hs
      have h := hsep u t hne
      rw [Separate, ← (hh u).1, ← (hh t).1] at h
      rw [(hh u).2.1]
      rcases h with h | h | h
      · exact (h hp.symm).elim
      · exact h.2
      · exact (Nat.not_lt_of_ge hs.le h.1).elim
    · intro j k n h
      rw [(hh ⟨j, k⟩).2.1]
      exact (ha j k n h).2
    · intro j k _
      rw [(hh ⟨j, k⟩).2.1]
      exact (hh ⟨j, k⟩).2.2
  · rintro ⟨⟨hm, hnonempty, hproc, hchain, hd⟩, s, hinj, hmach, hprec, hlast⟩
    have hsep (t u : Task i) (hne : t ≠ u) : Separate (scheduleEntry s t) (scheduleEntry s u) := by
      unfold Separate scheduleEntry
      by_cases hp : taskProcessor i t = taskProcessor i u
      · rcases lt_trichotomy (s t) (s u) with h | h | h
        · exact Or.inr (Or.inl ⟨h, hmach u t hp.symm h⟩)
        · exact (hne (hinj t u hp h)).elim
        · exact Or.inr (Or.inr ⟨h, hmach t u hp h⟩)
      · exact Or.inl hp
    refine ⟨scheduleRows s, hm, hd, ⟨(scheduleRows_length s).symm, ?_⟩, ?_⟩
    · intro j hj hj'
      rw [scheduleRows_row s ⟨j, hj⟩]
      refine ⟨hnonempty _ (List.getElem_mem hj), ⟨by simp, ?_⟩, ?_, ?_⟩
      · intro k hk hk'
        simp only [List.getElem_ofFn]
        have hp := hproc _ (List.getElem_mem hj) _ (List.getElem_mem hk)
        exact ⟨rfl, hp.1, hp.2, rfl, start_finish_le hprec hlast ⟨⟨j, hj⟩, ⟨k, hk⟩⟩⟩
      · intro k hk
        simp only [List.length_ofFn] at hk
        simp only [List.getElem_ofFn, Adjacent, scheduleEntry]
        exact ⟨List.isChain_iff_getElem.mp (hchain _ (List.getElem_mem hj)) k hk,
          hprec ⟨j, hj⟩ ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl⟩
      · rw [List.pairwise_iff_getElem]
        intro k n hk hn hkn
        simp only [List.length_ofFn] at hk hn
        simp only [List.getElem_ofFn]
        exact hsep _ _ (fun h => (Nat.ne_of_lt hkn) (congrArg (fun t : Task i => t.2.val) h))
    · rw [List.pairwise_iff_getElem]
      intro j l hj hl hjl
      have hj' : j < i.2.1.length := by simpa only [scheduleRows_length] using hj
      have hl' : l < i.2.1.length := by simpa only [scheduleRows_length] using hl
      rw [scheduleRows_row s ⟨j, hj'⟩, scheduleRows_row s ⟨l, hl'⟩]
      intro a ha b hb
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨n, rfl⟩ := List.mem_ofFn.mp hb
      exact hsep _ _ (fun h => (Nat.ne_of_lt hjl) (congrArg (fun t : Task i => t.1.val) h))

private theorem nat_size_decode {x : List Bool} {n : ℕ} (h : bitDecode x = some n) :
    n.size ≤ x.length + 1 := by
  simpa only [normalizeNat_eq_encode_decode, natField h, BinaryNatEncoding.length_encodeNat]
    using length_normalizeNat_le x

private theorem framedLength_le {α : Type} [BitstringEncoding α]
    (as : List α) (n : ℕ) (h : ∀ a ∈ as, (delimit (bitEncode a)).length ≤ n) :
    (bitEncode as).length ≤ as.length * n := by
  induction as with
  | nil => simp; rfl
  | cons a as ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ _
    simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem cert_bound {x : List Bool} {i : JobShopSchedulingInstance}
    {cs : Certificate} (hx : bitDecode x = some i) (hg : Good i cs) :
    (bitEncode cs).length ≤ x.length * (2 * (x.length * (10 * x.length + 5)) + 1) := by
  obtain ⟨p, r, ex, hm, hr⟩ := decoded_pair_parts
    (show bitDecode x = some (i.1, i.2) from hx)
  obtain ⟨j, d, er, hj, hd⟩ := decoded_pair_parts
    (show bitDecode r = some (i.2.1, i.2.2) from hr)
  have hl : p.length + 1 ≤ x.length ∧ j.length ≤ x.length ∧
      d.length + 1 ≤ x.length := by
    rw [ex, er]
    simp only [List.length_append, length_delimit]
    omega
  have hms := (nat_size_decode hm).trans hl.1
  have hds := (nat_size_decode hd).trans hl.2.2
  have hcs : cs.length ≤ x.length := hg.2.2.1.1 ▸ (decoded_list_length_le hj).trans hl.2.1
  refine (framedLength_le cs _ (fun row hrow => ?_)).trans (Nat.mul_le_mul_right _ hcs)
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hrow
  have hk' : k < i.2.1.length := hg.2.2.1.1.symm ▸ hk
  have hrg := hg.2.2.1.2 k hk' hk
  have hrl : cs[k].length ≤ x.length := by
    have hh := sum_le_of_decode (fun row : List (ℕ × ℕ) => row.length)
      (fun _ _ h => decoded_list_length_le h) hj
    have hmem := List.mem_map_of_mem (f := List.length) (List.getElem_mem hk')
    rw [← hrg.2.1.1]
    exact (List.le_sum_of_mem hmem).trans (hh.trans hl.2.1)
  have hentries : ∀ e ∈ cs[k], (delimit (bitEncode e)).length ≤ 10 * x.length + 5 := by
    intro e he
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp he
    have hn' : n < i.2.1[k].length := hrg.2.1.1.symm ▸ hn
    have ht := hrg.2.1.2 n hn' hn
    have hp := (Nat.size_le_size ht.2.2.1).trans hms
    have hf := (Nat.size_le_size ht.2.2.2.2).trans hds
    have hs := (Nat.size_le_size (show cs[k][n].2.1 ≤ cs[k][n].2.2 by
      have hh := ht.2.2.2.1
      omega)).trans hf
    change (delimit (delimit (bitEncode cs[k][n].1) ++ bitEncode cs[k][n].2)).length ≤ _
    rw [length_delimit, List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hlen := (framedLength_le cs[k] _ hentries).trans (Nat.mul_le_mul_right _ hrl)
  rw [length_delimit]
  omega

private theorem verifier_correct (x : List Bool) :
    jobShopSchedulingDec x ↔ ∃ w : List Bool,
      w.length ≤ x.length * (2 * (x.length * (10 * x.length + 5)) + 1) ∧ verify (x, w) := by
  classical
  cases hx : bitDecode (α := JobShopSchedulingInstance) x with
  | none => simp [jobShopSchedulingDec, verify, verifyRaw, hx]
  | some i =>
    simp only [jobShopSchedulingDec, hx, decide_eq_true_eq, ← good_iff]
    constructor
    · rintro ⟨cs, hcs⟩
      have hw := bitDecode_bitEncode cs
      exact ⟨bitEncode cs, cert_bound hx hcs, (verify_spec hx hw).2 hcs⟩
    · rintro ⟨w, -, hw⟩
      cases hc : bitDecode (α := Certificate) w with
      | none => simp [verify, verifyRaw, hc] at hw
      | some cs => exact ⟨cs, (verify_spec hx hc).1 hw⟩

end Helpers

/-- **JOB-SHOP SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem jobShopScheduling_mem_NP :
    jobShopSchedulingDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X * (Polynomial.C 2 * (Polynomial.X *
    (Polynomial.C 10 * Polynomial.X + Polynomial.C 5)) + Polynomial.C 1),
    verify, polyVerify, fun x => ?_⟩
  simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    using verifier_correct x

end MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
