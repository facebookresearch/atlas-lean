/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorFixedAllocationMaxLatenessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.SSVerifierSum
import Mathlib.Data.List.OfFn
import Mathlib.Order.Fin.Basic

/-!
# Two-processor fixed-allocation maximum lateness belongs to NP

`twoProcessorFixedAllocationMaxLateness_mem_NP` uses one row per task. Increasing labels
distinguish repeated tasks. The remaining fields give the start, finish, and the two sides
of the lateness inequality. A second pass compares each row with every row.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationMaxLateness

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity PolynomialEncoding FrameLoop FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Job := ℕ × List ℕ × ℕ
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev Instance := TwoProcessorFixedAllocationMaxLatenessInstance

local notation "F" => firstFrame
local notation "A" => afterFrame

private theorem natVal {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
    decodeNat x = n := Option.some.inj h

private theorem valEnc (n : ℕ) : decodeNat (bitEncode n) = n :=
  natVal (bitDecode_bitEncode n)

-- Select both summands in the binary subset-sum verifier.
private theorem polyAdd {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have h := (StreamScan.polyPair (polyPack (hc.comp hn)
    (polyPack (ha.comp hn) ((hb.comp hn).comp StreamScan.polyDelimit)))
    (polyConst [true, true])).comp Karp.isPolyTime_ssCheck
  convert h using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode, decide_eq_true_eq]
  simpa [Karp.encodeSS, Karp.SSVerify.pick] using
    (Karp.SSVerify.ssCheck_encode [decodeNat (a s), decodeNat (b s)] (decodeNat (c s))
      [true, true]).symm

private def has (k xs : Bits) := anyF (fun a b => decide (decodeNat a = decodeNat b)) k xs

private theorem has_spec {xs : Bits} {l : List ℕ} (h : bitDecode xs = some l) (k : Bits) :
    has k xs = true ↔ decodeNat k ∈ l := by
  unfold has
  rw [anyF_decode (Q := fun n => decide (decodeNat k = n)) h
    (fun b n hb => by rw [natVal hb])]
  simp

private def valid (xs : Bits) :=
  (frameCountEq (bitEncode 1) xs && (has [] xs || has (bitEncode 1) xs)) ||
  (frameCountEq (bitEncode 2) xs && has [] xs && has (bitEncode 1) xs)

private theorem valid_spec {xs : Bits} {l : List ℕ} (h : bitDecode xs = some l) :
    valid xs = true ↔ l ≠ [] ∧ l.Nodup ∧ ∀ k ∈ l, k < 2 := by
  simp only [valid, Bool.or_eq_true, Bool.and_eq_true, frameCountEq_decode h,
    decide_eq_true_eq, has_spec h, valEnc, show decodeNat [] = 0 from rfl]
  match l with
  | [] => simp
  | [a] => simp; omega
  | [a, b] => simp; omega
  | a :: b :: c :: t =>
    simp only [List.length_cons, List.nodup_cons, List.mem_cons]
    grind

private def overlap (xs ys : Bits) := anyF (fun u k => has k u) ys xs

private theorem overlap_spec {xs ys : Bits} {l m : List ℕ}
    (h : bitDecode xs = some l) (g : bitDecode ys = some m) :
    overlap xs ys = true ↔ ∃ k ∈ l, k ∈ m := by
  unfold overlap
  rw [anyF_decode (Q := fun n => decide (n ∈ m)) h (fun b n hb => by
    apply Bool.eq_iff_iff.mpr
    rw [has_spec g, natVal hb, decide_eq_true_eq])]
  simp

private def localCheck (y t r : Bits) :=
  let s := F (A r)
  let e := F (A (A r))
  let u := F (A (A (A r)))
  let v := A (A (A (A r)))
  decide (decodeNat [] < decodeNat (F t)) && valid (F (A t)) &&
    decide (decodeNat [] < decodeNat (F r)) &&
    decide (decodeNat s + decodeNat (F t) = decodeNat e) &&
    decide (decodeNat e + decodeNat (A y) = decodeNat u) &&
    decide (decodeNat (A (A t)) + decodeNat (F y) = decodeNat v) &&
    !decide (decodeNat v < decodeNat u)

private def good (y : ℕ × ℕ) (t : Job) (r : Row) : Prop :=
  (0 < t.1 ∧ t.2.1 ≠ [] ∧ t.2.1.Nodup ∧ ∀ k ∈ t.2.1, k < 2) ∧
  0 < r.1 ∧ r.2.1 + t.1 = r.2.2.1 ∧ r.2.2.1 + y.2 = r.2.2.2.1 ∧
  t.2.2 + y.1 = r.2.2.2.2 ∧ r.2.2.2.1 ≤ r.2.2.2.2

private def pairCheck (p t r : Bits) :=
  let a := F p
  let b := A p
  decide (decodeNat (F b) = decodeNat (F r)) ||
    !(overlap (F (A a)) (F (A t))) ||
    !decide (decodeNat (F (A r)) < decodeNat (F (A (A b)))) ||
    !decide (decodeNat (F (A b)) < decodeNat (F (A (A r))))

private def apart (a : Job) (b : Row) (t : Job) (r : Row) : Prop :=
  b.1 ≠ r.1 → (∃ k ∈ a.2.1, k ∈ t.2.1) →
    b.2.2.1 ≤ r.2.1 ∨ r.2.2.1 ≤ b.2.1

private theorem local_spec {y t r : Bits} {z : ℕ × ℕ} {a : Job} {b : Row}
    (hy : bitDecode y = some z) (ht : bitDecode t = some a) (hr : bitDecode r = some b) :
    localCheck y t r = true ↔ good z a b := by
  obtain ⟨hp, hm⟩ := decode_pair_fields hy
  obtain ⟨hd, ht'⟩ := decode_pair_fields ht
  obtain ⟨hl, hf⟩ := decode_pair_fields ht'
  obtain ⟨hi, hr'⟩ := decode_pair_fields hr
  obtain ⟨hs, hr''⟩ := decode_pair_fields hr'
  obtain ⟨he, hr'''⟩ := decode_pair_fields hr''
  obtain ⟨hu, hv⟩ := decode_pair_fields hr'''
  simp only [localCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, valid_spec hl, natVal hd, natVal hp, natVal hm, natVal hf,
    natVal hi, natVal hs, natVal he, natVal hu, natVal hv, show decodeNat [] = 0 from rfl,
    not_lt, good, and_assoc]

private theorem pair_spec {x w t r : Bits} {a c : Job} {b d : Row}
    (hx : bitDecode x = some a) (hw : bitDecode w = some b)
    (ht : bitDecode t = some c) (hr : bitDecode r = some d) :
    pairCheck (delimit x ++ w) t r = true ↔ apart a b c d := by
  have hl := (decode_pair_fields (decode_pair_fields hx).2).1
  have hm := (decode_pair_fields (decode_pair_fields ht).2).1
  obtain ⟨hi, hw'⟩ := decode_pair_fields hw
  obtain ⟨hs, hw''⟩ := decode_pair_fields hw'
  obtain ⟨hj, hr'⟩ := decode_pair_fields hr
  obtain ⟨hu, hr''⟩ := decode_pair_fields hr'
  have neg (b : Bool) : b = false ↔ ¬b = true := by cases b <;> decide
  simp only [pairCheck, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
    Bool.not_eq_true', neg, decide_eq_true_eq, overlap_spec hl hm,
    natVal hi, natVal hj, natVal hs, natVal hu, natVal (decode_pair_fields hw'').1,
    natVal (decode_pair_fields hr'').1, not_lt, apart]
  grind

private theorem lockstep {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x w c : Bits} {l : List α} {m : List β} {P : Bits → Bits → Bits → Bool}
    (hx : bitDecode x = some l) (hw : bitDecode w = some m) (Q : α → β → Prop)
    (hs : ∀ t r a b, bitDecode t = some a → bitDecode r = some b →
      (P c t r = true ↔ Q a b)) :
    all2 P c x w = true ↔ ∃ h : l.length = m.length,
      ∀ j : Fin l.length, Q (l.get j) (m.get (j.cast h)) := by
  classical
  rw [all2_decode (Q := fun a b => decide (Q a b)) hx hw (fun t r a b ht hr =>
    Bool.eq_iff_iff.mpr ((hs t r a b ht hr).trans decide_eq_true_iff.symm))]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h, hall⟩
    refine ⟨h, fun j => ?_⟩
    have hj : j.val < (l.zip m).length := by simp [← h]
    simpa [List.getElem_zip] using hall _ (List.getElem_mem hj)
  · rintro ⟨h, hall⟩
    refine ⟨h, fun p hp => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hj' : j < l.length := by simpa [← h] using hj
    simpa [List.getElem_zip] using hall ⟨j, hj'⟩

private def dummy : Row := (0, 0, 0, 0, 0)

private def increasing (w : Bits) :=
  all2 (fun _ a b => decide (decodeNat (F b) = decodeNat []) ||
    decide (decodeNat (F a) < decodeNat (F b))) []
    (delimit (bitEncode dummy) ++ w) (w ++ bitEncode [dummy])

private theorem appendDummy {w : Bits} {l : List Row} (hw : bitDecode w = some l) :
    bitDecode (w ++ bitEncode [dummy]) = some (l ++ [dummy]) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some l at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  rw [blocks_decode_sound hb]
  clear hw hb
  induction bs generalizing l with
  | nil =>
    change some [] = some l at hm
    cases hm
    exact bitDecode_bitEncode _
  | cons b bs ih =>
    rw [List.mapM_cons] at hm
    obtain ⟨a, ha, hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨as, has, he⟩ := Option.bind_eq_some_iff.mp hm
    cases he
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, decode_list_delimit,
      ha, Option.bind_some, ih has, Option.map_some, List.cons_append]

private theorem increasing_spec {w : Bits} {l : List Row} (hw : bitDecode w = some l) :
    increasing w = true ↔ ∀ j : Fin l.length, (l.get j).1 = 0 ∨
      ((dummy :: l)[j.val]'(by simp)).1 < (l.get j).1 := by
  have h : bitDecode (delimit (bitEncode dummy) ++ w) = some (dummy :: l) := by
    rw [decode_list_delimit, bitDecode_bitEncode, hw]
    rfl
  unfold increasing
  rw [lockstep h (appendDummy hw) (fun a b => b.1 = 0 ∨ a.1 < b.1) (by
    intro t r a b ht hr
    simp only [Bool.or_eq_true, decide_eq_true_eq, natVal (decode_pair_fields ht).1,
      natVal (decode_pair_fields hr).1, show decodeNat [] = 0 from rfl])]
  constructor
  · rintro ⟨_, hs⟩ j
    simpa [List.getElem_append_left j.isLt] using hs ⟨j.val, by simp⟩
  · intro hs
    refine ⟨by simp, fun j => ?_⟩
    by_cases hj : j.val < l.length
    · simpa [List.getElem_append_left hj] using hs ⟨j.val, hj⟩
    · left
      have he : j.val = l.length := by have := j.isLt; simp at this; omega
      change ((l ++ [dummy])[j.val]'(by simp [he])).1 = 0
      rw [List.getElem_append_right (le_of_not_gt hj)]
      simp [he, dummy]

private def check (x w : Bits) :=
  !frameCountEq [] (F x) && increasing w && all2 localCheck (A x) (F x) w &&
    all2 (fun p t r => all2 pairCheck (delimit t ++ r) (F p) (A p))
      (delimit (F x) ++ w) (F x) w

private def verify (p : Bits × Bits) :=
  (bitDecode (α := Instance) p.1).isSome &&
    (bitDecode (α := List Row) p.2).isSome && check p.1 p.2

private theorem check_spec {x w : Bits} {i : Instance} {l : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some l) :
    check x w = true ↔ i.1 ≠ [] ∧ increasing w = true ∧
      ∃ h : i.1.length = l.length,
        (∀ j : Fin i.1.length, good i.2 (i.1.get j) (l.get (j.cast h))) ∧
        ∀ j k : Fin i.1.length, apart (i.1.get j) (l.get (j.cast h))
          (i.1.get k) (l.get (k.cast h)) := by
  obtain ⟨ht, hy⟩ := decode_pair_fields hx
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', frameCountEq_decode ht,
    show decodeNat [] = 0 from rfl, decide_eq_false_iff_not, List.length_eq_zero_iff,
    and_assoc]
  rw [lockstep ht hw (good i.2) (fun _ _ _ _ => local_spec hy)]
  rw [lockstep ht hw (fun a b => ∃ h : i.1.length = l.length,
    ∀ k : Fin i.1.length, apart a b (i.1.get k) (l.get (k.cast h))) (by
      intro t r a b ha hb
      simp only [firstFrame_delimit, afterFrame_delimit]
      exact lockstep ht hw (apart a b) (fun _ _ _ _ => pair_spec ha hb))]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨h, hg⟩, _, hp⟩
    exact ⟨h, hg, fun j => (hp j).choose_spec⟩
  · rintro ⟨h, hg, hp⟩
    exact ⟨⟨h, hg⟩, h, fun j => ⟨h, hp j⟩⟩

private theorem polyHas {k xs : Bits → Bits} (hk : IsPolyTime k) (hx : IsPolyTime xs) :
    IsPolyTime fun s => has (k s) (xs s) :=
  polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
    (polyNatEq polyFirstFrame polyAfterFrame) hk hx

private theorem polyValid {xs : Bits → Bits} (hx : IsPolyTime xs) :
    IsPolyTime fun s => valid (xs s) := by
  have h₁ := polyConst (bitEncode (1 : ℕ))
  have h₂ := polyConst (bitEncode (2 : ℕ))
  have hz := polyHas (polyConst []) hx
  have ho := polyHas h₁ hx
  exact combine Bool.or (combine Bool.and (polyFrameCountEq h₁ hx) (combine Bool.or hz ho))
    (combine Bool.and (combine Bool.and (polyFrameCountEq h₂ hx) hz) ho)

private theorem polyLocal :
    IsPolyTime fun s => localCheck (F s) (F (A s)) (A (A s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have t := a.comp f
  have r := a.comp a
  have s := (r.comp a).comp f
  have e := ((r.comp a).comp a).comp f
  have q := ((r.comp a).comp a).comp a
  have u := q.comp f
  have v := q.comp a
  have h := combine Bool.and (polyNatLt (polyConst []) (t.comp f))
    (polyValid ((t.comp a).comp f))
  have hi := combine Bool.and h (polyNatLt (polyConst []) (r.comp f))
  have he := combine Bool.and hi (polyAdd s (t.comp f) e)
  have hu := combine Bool.and he (polyAdd e (f.comp a) u)
  have hv := combine Bool.and hu (polyAdd ((t.comp a).comp a) (f.comp f) v)
  exact combine Bool.and hv (polyNotB (polyNatLt v u))

private theorem polyPairCheck :
    IsPolyTime fun s => pairCheck (F s) (F (A s)) (A (A s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have t := a.comp f
  have b := f.comp a
  have r := a.comp a
  have hov := polyAnyF (P := fun u k => has k u) (polyHas a f)
    ((t.comp a).comp f) (((f.comp f).comp a).comp f)
  have h := combine Bool.or (polyNatEq (b.comp f) (r.comp f)) (polyNotB hov)
  have h' := combine Bool.or h
    (polyNotB (polyNatLt ((r.comp a).comp f) (((b.comp a).comp a).comp f)))
  exact combine Bool.or h'
    (polyNotB (polyNatLt ((b.comp a).comp f) (((r.comp a).comp a).comp f)))

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (x s) (w s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have ht := hx.comp f
  have hr : IsPolyTime fun s => all2 pairCheck (delimit (F (A s)) ++ A (A s))
      (F (F s)) (A (F s)) :=
    polyAll2 polyPairCheck (polyPack (a.comp f) (a.comp a)) (f.comp f) (f.comp a)
  have hp := polyAll2 (P := fun p t r => all2 pairCheck (delimit t ++ r) (F p) (A p))
    hr (polyPack ht hw) ht hw
  have hi : IsPolyTime fun s => increasing (w s) :=
    polyAll2 (P := fun _ u v => decide (decodeNat (F v) = decodeNat []) ||
      decide (decodeNat (F u) < decodeNat (F v)))
      (combine Bool.or (polyNatEq ((a.comp a).comp f) (polyConst []))
        (polyNatLt ((a.comp f).comp f) ((a.comp a).comp f))) (polyConst [])
      (polyPack (polyConst (bitEncode dummy)) hw)
      (StreamScan.polyAppend hw (polyConst (bitEncode [dummy])))
  have hn := polyNotB (polyFrameCountEq (polyConst []) ht)
  exact combine Bool.and (combine Bool.and (combine Bool.and hn hi)
    (polyAll2 polyLocal (hx.comp a) ht hw)) hp

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have n := polyDecodable_nat
  have p := polyDecodable_prod n n
  have inst : PolyDecodable Instance := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod n (polyDecodable_prod (polyDecodable_list n) n))) p
  have rows : PolyDecodable (List Row) := polyDecodable_list
    (polyDecodable_prod n (polyDecodable_prod n (polyDecodable_prod n p)))
  have h := combine Bool.and (combine Bool.and (inst _ hx) (rows _ hw)) (polyCheck hx hw)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

private theorem strictLabels {n : ℕ} (g : Fin n → ℕ)
    (h : ∀ j (hj : j + 1 < n), g ⟨j, by omega⟩ < g ⟨j + 1, hj⟩) : StrictMono g := by
  cases n with
  | zero => intro j; exact Fin.elim0 j
  | succ n => exact Fin.strictMono_iff_lt_succ.mpr fun j => h j.val (by omega)

private theorem sound {x w : Bits} {i : Instance} {l : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some l) (hc : check x w) :
    WellFormed i ∧ TwoProcessorFixedAllocationMaxLatenessFeasible i := by
  obtain ⟨hn, hi, h, hg, hp⟩ := (check_spec hx hw).mp hc
  have hi' := (increasing_spec hw).mp hi
  let r (j : Fin i.1.length) := l.get (j.cast h)
  have mono : StrictMono (fun j => (r j).1) := by
    apply strictLabels
    intro j hj
    let k : Fin i.1.length := ⟨j + 1, hj⟩
    have ht := hi' (k.cast h)
    rcases ht with ht | ht
    · exact False.elim ((Nat.ne_of_gt (hg k).2.1) ht)
    · exact ht
  refine ⟨⟨hn, ?_⟩, fun j => (r j).2.1, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ht
    exact (hg j).1
  · intro j k hj hk
    unfold r
    rw [(hg j).2.2.1, (hg k).2.2.1]
    exact hp j k (mono.injective.ne hj) hk
  · intro j
    obtain ⟨_, _, he, hu, hv, hle⟩ := hg j
    unfold r
    rw [he, hu, hv]
    exact hle

private def entry (i : Instance) (s : Fin i.1.length → ℕ) (j : Fin i.1.length) : Row :=
  let e := s j + (i.1.get j).1
  (j.val + 1, s j, e, e + i.2.2, (i.1.get j).2.2 + i.2.1)

private theorem complete {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hf : WellFormed i) (s : Fin i.1.length → ℕ)
    (hs : ∀ j k, j ≠ k → (∃ p ∈ (i.1.get j).2.1, p ∈ (i.1.get k).2.1) →
      s j + (i.1.get j).1 ≤ s k ∨ s k + (i.1.get k).1 ≤ s j)
    (hd : ∀ j, s j + (i.1.get j).1 + i.2.2 ≤ (i.1.get j).2.2 + i.2.1) :
    check x (bitEncode (List.ofFn (entry i s))) := by
  rw [check_spec hx (bitDecode_bitEncode _)]
  refine ⟨hf.1, ?_, (List.length_ofFn).symm, ?_, ?_⟩
  · rw [increasing_spec (bitDecode_bitEncode _)]
    rintro ⟨j, hj⟩
    right
    cases j <;> simp [entry, dummy]
  · intro j
    simpa [good, entry] using And.intro (hf.2 _ (List.get_mem i.1 j)) (hd j)
  · intro j k
    simp only [apart, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast, entry]
    intro hne
    exact hs j k (fun he => hne (by simp [he]))

private theorem sizeVal {x : Bits} {n : ℕ} (hx : bitDecode x = some n) :
    n.size ≤ x.length + 1 := by
  rw [← natVal hx, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact length_normalizeNat_le x

private theorem dueSize (x : Bits) (a : Job) (hx : bitDecode x = some a) :
    a.2.2.size ≤ x.length := by
  obtain ⟨p, r, rfl, _, hr⟩ := decoded_pair_parts hx
  obtain ⟨q, d, rfl, _, hd⟩ := decoded_pair_parts hr
  apply (sizeVal hd).trans
  simp only [List.length_append, length_delimit]
  omega

private theorem pairLength {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (p : α × β) :
    (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length := by
  change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
  rw [List.length_append, length_delimit]

private theorem rowsLength (l : List Row) (n : ℕ)
    (h : ∀ r ∈ l, (bitEncode r).length ≤ n) :
    (bitEncode l).length ≤ l.length * (2 * n + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons r l ih =>
    have hr := h r (by simp)
    have hl := ih fun a ha => h a (by simp [ha])
    change (delimit (bitEncode r) ++ bitEncode l).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul l.length]
    omega

private theorem short {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (s : Fin i.1.length → ℕ)
    (hd : ∀ j, s j + (i.1.get j).1 + i.2.2 ≤ (i.1.get j).2.2 + i.2.1) :
    (bitEncode (List.ofFn (entry i s))).length ≤ x.length * (2 * (9 * (x.length + 2) + 4) + 1) := by
  have hn := decoded_fst_list_length_le hx
  apply le_trans (rowsLength _ (9 * (x.length + 2) + 4) ?_)
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul_right _ hn
  intro r hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  have bound : ((i.1.get j).2.2 + i.2.1).size ≤ x.length + 2 := by
    obtain ⟨t, y, rfl, ht, hy⟩ := decoded_pair_parts hx
    obtain ⟨p, m, rfl, hp, _⟩ := decoded_pair_parts hy
    have hs := sum_le_of_decode (fun a : Job => a.2.2.size) dueSize ht
    have hdue := (List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun a : Job => a.2.2.size) (List.get_mem i.1 j))).trans hs
    have hplus := sizeVal hp
    simp only [List.length_append, length_delimit]
    let N := 2 * t.length + 1 + (2 * p.length + 1 + m.length)
    apply Nat.size_le.mpr
    rw [pow_succ]
    have h₁ := Nat.size_le.mp (hdue.trans (show t.length ≤ N + 1 by
      dsimp [N]; omega))
    have h₂ := Nat.size_le.mp (hplus.trans (show p.length + 1 ≤ N + 1 by
      dsimp [N]; omega))
    rw [Nat.mul_two]
    exact Nat.add_lt_add h₁ h₂
  have hi : (j.val + 1).size ≤ x.length := Nat.size_le.mpr
    ((show j.val + 1 ≤ x.length by omega).trans_lt Nat.lt_two_pow_self)
  have hu := (Nat.size_le_size (hd j)).trans bound
  have he := (Nat.size_le_size (Nat.le_add_right _ i.2.2)).trans hu
  have hs := (Nat.size_le_size (Nat.le_add_right _ (i.1.get j).1)).trans he
  simp only [entry, pairLength, BinaryNatEncoding.length_bitEncode]
  omega

end Helpers

open MetaMathlibExt.BitstringEncoding

/-- **TWO-PROCESSOR MULTIPROCESSOR-TASK SCHEDULING TO MINIMIZE MAXIMUM LATENESS (`P2|fixᵢ|L_max`)
belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem twoProcessorFixedAllocationMaxLateness_mem_NP :
    twoProcessorFixedAllocationMaxLatenessDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 2 * (Polynomial.C 9 *
    (Polynomial.X + Polynomial.C 2) + Polynomial.C 4) + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [twoProcessorFixedAllocationMaxLatenessDec, hx, verify]
  | some i =>
    simp only [twoProcessorFixedAllocationMaxLatenessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hf, s, hs, hd⟩
      refine ⟨bitEncode (List.ofFn (entry i s)), ?_, ?_⟩
      · simpa using short hx s hd
      · simpa [verify, hx] using complete hx hf s hs hd
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some l => exact sound hx hw (by simpa [verify, hx, hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationMaxLateness
