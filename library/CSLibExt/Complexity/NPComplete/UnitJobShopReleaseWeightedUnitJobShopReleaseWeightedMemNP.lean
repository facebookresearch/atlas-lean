/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitJobShopReleaseWeightedDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Forall2
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Two-machine unit-time job shop with release dates belongs to NP

This module proves `unitJobShopReleaseWeighted_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitJobShopReleaseWeighted

section Helpers

open BitstringEncoding ComplexityTheory Computability JobShopScheduling
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat encodeNat_eq_cons)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (fun b : Bits => b) := by
  let step (_ : Unit) (x : Bool) : Unit × Bits := ((), [x])
  have h (b : Bits) : scan step (fun _ => []) () b = b := by
    induction b with
    | nil => rfl
    | cons x b ih => simp [scan, step, ih]
  rw [← funext h]
  exact polyScan _ _ _

private theorem polyBit {f : Bits → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun b => [f b]) :=
  hf.comp isPolyTime_singleton

private def pack3 (a b c : Bits) : Bits := delimit a ++ (delimit b ++ c)

private def pack4 (a b c d : Bits) : Bits := delimit a ++ pack3 b c d

private def fld (n : ℕ) (s : Bits) : Bits := firstFrame (afterFrame^[n] s)

private def suffix (n : ℕ) (s : Bits) : Bits := afterFrame^[n] s

private theorem polySuffix (n : ℕ) : IsPolyTime (suffix n) := by
  induction n with
  | zero => exact polyId
  | succ n ih =>
    change IsPolyTime (afterFrame^[n + 1])
    rw [Function.iterate_succ]
    exact polyAfterFrame.comp ih

private theorem polyFld (n : ℕ) : IsPolyTime (fld n) :=
  (polySuffix n).comp polyFirstFrame

private theorem bitsVal_split (a : Bits) :
    bitsVal a = (a.headD false).toNat + 2 * bitsVal a.tail := by
  cases a with
  | nil => rfl
  | cons b a => cases b <;> simp [bitsVal, Nat.add_comm]

private theorem normalized_value (a : Bits) : bitsVal (normalizeNat a) = decodeNat a := by
  rw [normalizeNat_eq_encode_decode, bitsVal_encodeNat]

-- Read one digit of each normalized operand, carrying the overflow to the next column.
private def addStep (s : Bits) : Bits :=
  let a := fld 0 s
  let b := fld 1 s
  let c := fld 2 s
  let flags := suffix 3 s
  let d := (a.headD false).toNat + (b.headD false).toNat + (flags.headD false).toNat
  pack4 a.tail b.tail c.tail
    [decide (2 ≤ d), flags.tail.headD false && decide (d % 2 = (c.headD false).toNat)]

private theorem polyAddStep : IsPolyTime addStep := by
  have ha := polyHead (polyFld 0)
  have hb := polyHead (polyFld 1)
  have hc := polyHead (polyFld 2)
  have hcarry := polyHead (polySuffix 3)
  have hok := polyHead ((polySuffix 3).comp polyTail)
  have h₂ := combine (fun a b => a && b) ha hb
  have h₁ := combine (fun a b => a || b) ha hb
  have hnext := polyIteB hcarry h₁ h₂
  have hdigit := combine (fun a b => a != b) (combine (fun a b => a != b) ha hb) hcarry
  have heq := combine Bool.and hok (combine (fun a b => a == b) hdigit hc)
  have hp := polyPack ((polyFld 0).comp polyTail)
    (polyPack ((polyFld 1).comp polyTail)
      (polyPack ((polyFld 2).comp polyTail) (polyAppend (polyBit hnext) (polyBit heq))))
  convert hp using 2 with s
  simp only [addStep, pack4, pack3, Function.comp_apply, List.singleton_append]
  generalize (fld 0 s).headD false = a, (fld 1 s).headD false = b,
    (fld 2 s).headD false = c, (suffix 3 s).headD false = carry
  cases a <;> cases b <;> cases c <;> cases carry <;> rfl

private theorem addStep_length (s : Bits) : (addStep s).length ≤ s.length + 8 := by
  have h₀ := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  simp only [addStep, pack4, pack3, fld, Function.iterate_zero_apply,
    Function.iterate_succ_apply, List.length_append, length_delimit, List.length_tail,
    List.length_cons, List.length_nil]
  omega

private theorem addStep_run (k : ℕ) (a b c : Bits) (carry ok : Bool)
    (ha : a.length ≤ k) (hb : b.length ≤ k) (hc : c.length ≤ k) :
    ((suffix 3 (addStep^[k] (pack4 a b c [carry, ok]))).tail.headD false &&
      !(suffix 3 (addStep^[k] (pack4 a b c [carry, ok]))).headD false) =
        (ok && decide (bitsVal a + bitsVal b + carry.toNat = bitsVal c)) := by
  induction k generalizing a b c carry ok with
  | zero =>
    have ea : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    have eb : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ec : c = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst a b c
    cases carry <;> cases ok <;> decide
  | succ k ih =>
    let d := (a.headD false).toNat + (b.headD false).toNat + carry.toNat
    have step : addStep (pack4 a b c [carry, ok]) =
        pack4 a.tail b.tail c.tail
          [decide (2 ≤ d), ok && decide (d % 2 = (c.headD false).toNat)] := by
      simp [addStep, pack4, pack3, fld, suffix, Function.iterate_succ_apply, d]
    rw [Function.iterate_succ_apply, step, ih _ _ _ _ _ (by simp; omega) (by simp; omega)
      (by simp; omega), bitsVal_split a, bitsVal_split b, bitsVal_split c]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hd : d < 4 := by
      have h₁ := Bool.toNat_le (a.headD false)
      have h₂ := Bool.toNat_le (b.headD false)
      have h₃ := Bool.toNat_le carry
      omega
    have he : (decide (2 ≤ d)).toNat = d / 2 := by
      by_cases h : 2 ≤ d <;> simp [h] <;> omega
    have hc' : (c.headD false).toNat ≤ 1 := Bool.toNat_le _
    rw [he]
    constructor
    · rintro ⟨⟨h, hm⟩, hs⟩
      exact ⟨h, by omega⟩
    · rintro ⟨h, hs⟩
      exact ⟨⟨h, by omega⟩, by omega⟩

private def addState (s : Bits) : Bits :=
  let t := pack4 (normalizeNat (fld 0 s)) (normalizeNat (fld 1 s))
    (normalizeNat (suffix 2 s)) [false, true]
  suffix 3 (addStep^[(bitEncode t).length + 1] t)

private theorem polyAddState : IsPolyTime addState := by
  have hi := polyPack ((polyFld 0).comp isPolyTime_normalizeNat)
    (polyPack ((polyFld 1).comp isPolyTime_normalizeNat)
      (polyPack ((polySuffix 2).comp isPolyTime_normalizeNat) (polyConst [false, true])))
  have hloop := IsPolyTime.iterate polyAddStep 24 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := addStep_length t
    omega)
  exact (hi.comp hloop).comp (polySuffix 3)

private def addOK (a b c : Bits) : Bool :=
  decide (decodeNat a + decodeNat b = decodeNat c)

private theorem polyAddOK {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) : IsPolyTime (fun s => addOK (a s) (b s) (c s)) := by
  have he (s : Bits) :
      ((addState s).tail.headD false && !(addState s).headD false) =
        addOK (fld 0 s) (fld 1 s) (suffix 2 s) := by
    unfold addState
    rw [addStep_run]
    · simp [addOK, normalized_value]
    all_goals
      rw [length_bitEncode_bits]
      simp only [pack4, pack3, List.length_append, length_delimit, List.length_cons,
        List.length_nil]
      omega
  have hp := combine Bool.and (polyHead (polyAddState.comp polyTail))
    (polyNotB (polyHead polyAddState))
  have hp' := (polyPack ha (polyPack hb hc)).comp hp
  convert hp' using 2 with s
  change _ = ((addState (pack3 (a s) (b s) (c s))).tail.headD false &&
    !(addState (pack3 (a s) (b s) (c s))).headD false)
  rw [he]
  simp [pack3, fld, suffix, Function.iterate_succ_apply]

private theorem nat_of_decode {s : Bits} {n : ℕ} (h : bitDecode s = some n) :
    decodeNat s = n := Option.some.inj h

private theorem decoder_fields {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {s : Bits} {a : α} {b : β} (h : bitDecode s = some (a, b)) :
    bitDecode (fld 0 s) = some a ∧ bitDecode (suffix 1 s) = some b :=
  decode_pair_fields h

private theorem list_blocks {α : Type} [BitstringEncoding α] {s : Bits} {xs : List α}
    (h : bitDecode s = some xs) :
    ∃ bs, undelimitBlocks s = some bs ∧ List.Forall₂ (fun b x => bitDecode b = some x) bs xs := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some xs at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem allF_correct {α : Type} [BitstringEncoding α]
    {P : Bits → Bits → Bool} {Q : α → Prop} {c s : Bits} {xs : List α}
    (h : bitDecode s = some xs)
    (hq : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c s = true ↔ ∀ a ∈ xs, Q a := by
  classical
  rw [allF_decode h (Q := fun a => decide (Q a))]
  · simp [List.all_eq_true]
  · intro b a hb
    exact Bool.eq_iff_iff.mpr (by simpa using hq b a hb)

private theorem all2_correct {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} {Q : α → β → Prop} {c s t : Bits}
    {xs : List α} {ys : List β} (hs : bitDecode s = some xs) (ht : bitDecode t = some ys)
    (hq : ∀ a b x y, bitDecode a = some x → bitDecode b = some y → (P c a b = true ↔ Q x y)) :
    all2 P c s t = true ↔ List.Forall₂ Q xs ys := by
  classical
  rw [all2_decode hs ht (Q := fun x y => decide (Q x y))]
  · clear hs ht hq
    induction xs generalizing ys with
    | nil => cases ys <;> simp
    | cons x xs ih =>
      cases ys with
      | nil => simp
      | cons y ys =>
        simp only [List.length_cons, Nat.succ_inj, List.zip_cons_cons, List.all_cons,
          Bool.and_eq_true, decide_eq_true_eq, List.forall₂_cons] at *
        rw [← ih]
        tauto
  · intro a b x y ha hb
    exact Bool.eq_iff_iff.mpr (by simpa using hq a b x y ha hb)

private def through {α : Type} (P : Option α → Option α → Prop) (prev : Option α) :
    List α → Prop
  | [] => P prev none
  | x :: xs => P prev (some x) ∧ through P (some x) xs

-- The empty payload marks the two ends of a list of pairs.
private def adjacent (P : Bits → Bits → Bits → Bool) (c s : Bits) : Bool :=
  all2 P c (delimit [] ++ s) (s ++ delimit [])

private theorem polyAdjacent {P : Bits → Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (fld 0 s) (fld 1 s) (suffix 2 s))
    {c s : Bits → Bits} (hc : IsPolyTime c) (hs : IsPolyTime s) :
    IsPolyTime fun x => adjacent P (c x) (s x) :=
  polyAll2 hP hc (polyAppend (polyConst (delimit [])) hs)
    (polyAppend hs (polyConst (delimit [])))

private def decodeOptional {α : Type} [BitstringEncoding α] (a : Bits) : Option α → Prop
  | none => a = []
  | some x => bitDecode a = some x

private theorem adjacent_correct {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bits → Bool}
    {Q : Option α → Option α → Prop} {c s : Bits} {xs : List α}
    (h : bitDecode s = some xs)
    (hq : ∀ a b u v,
      (decodeOptional a u) →
      (decodeOptional b v) →
      (P c a b = true ↔ Q u v)) :
    adjacent P c s = true ↔ through Q none xs := by
  obtain ⟨bs, hb, hbs⟩ := list_blocks h
  rw [blocks_decode_sound hb]
  have he (l : List Bits) : (l.map delimit).flatten ++ delimit [] =
      ((l ++ [[]]).map delimit).flatten := by simp
  rw [adjacent, show delimit [] ++ (bs.map delimit).flatten =
    ((([] : Bits) :: bs).map delimit).flatten from rfl, he, all2_frames]
  have hl : (([] : Bits) :: bs).length = (bs ++ [[]]).length := by simp
  simp only [hl, decide_true, Bool.true_and]
  clear h hb hl
  have aux (a : Bits) (u : Option α)
      (ha : decodeOptional a u) :
      (((a :: bs).zip (bs ++ [[]])).all fun p => P c p.1 p.2) = true ↔ through Q u xs := by
    induction hbs generalizing a u with
    | nil => simpa [through] using hq a [] u none ha rfl
    | @cons b x bs xs hbx _ ih =>
      simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, through]
      rw [hq a b u (some x) ha hbx, ih b (some x) hbx]
  exact aux [] none rfl

private abbrev DigitRow := ℕ × ℕ

private def pairValue (s : Bits) : DigitRow := (decodeNat (fld 0 s), decodeNat (suffix 1 s))

private theorem pairValue_decode {s : Bits} {p : DigitRow} (h : bitDecode s = some p) :
    pairValue s = p := by
  obtain ⟨a, b⟩ := p
  obtain ⟨ha, hb⟩ := decoder_fields h
  exact Prod.ext (nat_of_decode ha) (nat_of_decode hb)

private theorem pair_nonempty {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {s : Bits} {a : α × β} (h : bitDecode s = some a) : s ≠ [] := by
  rintro rfl
  cases h

private def shift (a : Bits) : Bits :=
  if a.isEmpty then [] else false :: a

private theorem polyShift {a : Bits → Bits} (ha : IsPolyTime a) :
    IsPolyTime fun s => shift (a s) :=
  polyIte (ha.comp polyIsEmpty) (polyConst []) (polyAppend (polyConst [false]) ha)

private theorem decode_shift (a : Bits) :
    decodeNat (shift (normalizeNat a)) = 2 * decodeNat a := by
  rw [normalizeNat_eq_encode_decode]
  generalize decodeNat a = n
  by_cases h : n = 0
  · subst n
    rfl
  · have hh : 2 * n ≠ 0 := by omega
    have he := encodeNat_eq_cons hh
    have hn := encodeNat_eq_cons h
    rw [show shift (encodeNat n) = false :: encodeNat n by simp [shift, hn],
      ← decode_encodeNat (2 * n)]
    congr 1
    conv_rhs => rw [he]
    simp

private theorem lowBit (a : Bits) :
    ((normalizeNat a).headD false).toNat = decodeNat a % 2 := by
  rw [normalizeNat_eq_encode_decode]
  generalize decodeNat a = n
  by_cases h : n = 0
  · subst n
    rfl
  · rw [encodeNat_eq_cons h]
    rcases Nat.mod_two_eq_zero_or_one n with hh | hh <;> simp [hh]

private theorem dropBit (a : Bits) :
    decodeNat (normalizeNat a).tail = decodeNat a / 2 := by
  rw [normalizeNat_eq_encode_decode]
  generalize decodeNat a = n
  by_cases h : n = 0
  · subst n
    rfl
  · rw [encodeNat_eq_cons h]
    exact decode_encodeNat _

private def natEq (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)
private def natLt (a b : Bits) : Bool := decide (decodeNat a < decodeNat b)
private def zero (a : Bits) : Bool := natEq a []
private def le (a b : Bits) : Bool := !natLt b a
private def succOK (a b : Bits) : Bool := addOK a [true] b

private theorem polyZero {a : Bits → Bits} (ha : IsPolyTime a) :
    IsPolyTime fun s => zero (a s) :=
  polyNatEq ha (polyConst [])

private theorem polyLe {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => le (a s) (b s) :=
  polyNotB (polyNatLt hb ha)

private theorem polySuccOK {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => succOK (a s) (b s) :=
  polyAddOK ha (polyConst [true]) hb

private def mulLink (c a b : Bits) : Bool :=
  let w := suffix 2 c
  let k := fld 0 a
  let p := suffix 1 a
  let q := suffix 1 b
  if a.isEmpty then
    !b.isEmpty && natEq (fld 0 c) (fld 0 b) && natEq (fld 1 c) q
  else if b.isEmpty then zero k && zero p
  else
    natEq (normalizeNat k).tail (fld 0 b) &&
      addOK (shift (normalizeNat q)) (if (normalizeNat k).headD false then w else []) p

private theorem polyMulLink :
    IsPolyTime fun s => mulLink (fld 0 s) (fld 1 s) (suffix 2 s) := by
  have hc := polyFld 0
  have ha := polyFld 1
  have hb := polySuffix 2
  have hw := hc.comp (polySuffix 2)
  have hk := ha.comp (polyFld 0)
  have hp := ha.comp (polySuffix 1)
  have hq := hb.comp (polySuffix 1)
  have hkn := hk.comp isPolyTime_normalizeNat
  have hn := hq.comp isPolyTime_normalizeNat
  exact polyIteB (ha.comp polyIsEmpty)
    (combine Bool.and (combine Bool.and (polyNotB (hb.comp polyIsEmpty))
      (polyNatEq (hc.comp (polyFld 0)) (hb.comp (polyFld 0))))
      (polyNatEq (hc.comp (polyFld 1)) hq))
    (polyIteB (hb.comp polyIsEmpty) (combine Bool.and (polyZero hk) (polyZero hp))
      (combine Bool.and (polyNatEq (hkn.comp polyTail) (hb.comp (polyFld 0)))
        (polyAddOK (polyShift hn) (polyIte (polyHead hkn) hw (polyConst [])) hp)))

private def mulRel (n p w : ℕ) : Option DigitRow → Option DigitRow → Prop
  | none, none => False
  | none, some (k, q) => n = k ∧ p = q
  | some (k, q), none => k = 0 ∧ q = 0
  | some (k, q), some (k', q') => k / 2 = k' ∧ 2 * q' + (k % 2) * w = q

private theorem mulLink_correct {c a b : Bits} {n p w : ℕ}
    (hn : decodeNat (fld 0 c) = n) (hp : decodeNat (fld 1 c) = p)
    (hw : decodeNat (suffix 2 c) = w) (u v : Option DigitRow)
    (hu : decodeOptional a u)
    (hv : decodeOptional b v) :
    mulLink c a b = true ↔ mulRel n p w u v := by
  cases u with
  | none =>
    subst a
    cases v with
    | none => subst b; simp [mulLink, mulRel]
    | some y =>
      obtain ⟨k, q⟩ := y
      have e := pairValue_decode hv
      have h₁ := congrArg Prod.fst e
      have h₂ := congrArg Prod.snd e
      simp [mulLink, mulRel, natEq, hn, hp, pair_nonempty hv,
        show decodeNat (fld 0 b) = k from h₁, show decodeNat (suffix 1 b) = q from h₂]
  | some x =>
    obtain ⟨k, q⟩ := x
    obtain ⟨hk, hq⟩ := decoder_fields hu
    have ha := pair_nonempty hu
    cases v with
    | none =>
      subst b
      simp [mulLink, mulRel, List.isEmpty_iff, ha, zero, natEq, nat_of_decode hk, nat_of_decode hq,
        show decodeNat ([] : Bits) = 0 from rfl]
    | some y =>
      obtain ⟨k', q'⟩ := y
      obtain ⟨hk', hq'⟩ := decoder_fields hv
      have hb := pair_nonempty hv
      simp only [mulLink, mulRel, List.isEmpty_iff, ha, hb, ↓reduceIte, Bool.and_eq_true,
        natEq, decide_eq_true_eq, addOK, dropBit, decode_shift, nat_of_decode hk,
        nat_of_decode hq, nat_of_decode hk', nat_of_decode hq']
      have hl := lowBit (fld 0 a)
      rw [nat_of_decode hk] at hl
      generalize (normalizeNat (fld 0 a)).headD false = bit at hl ⊢
      cases bit
      · have hzero : k % 2 = 0 := hl.symm
        simp [hzero, show decodeNat ([] : Bits) = 0 from rfl]
      · have hone : k % 2 = 1 := hl.symm
        simp [hone, hw]

private theorem mulRel_sound (n p w : ℕ) (tr : List DigitRow)
    (h : through (mulRel n p w) none tr) : p = w * n := by
  have step (a : DigitRow) (l : List DigitRow)
      (ht : through (mulRel n p w) (some a) l) : a.2 = w * a.1 := by
    induction l generalizing a with
    | nil =>
      obtain ⟨ha, hb⟩ := ht
      simp [ha, hb]
    | cons b l ih =>
      obtain ⟨⟨hk, hp⟩, ht⟩ := ht
      calc
        a.2 = 2 * b.2 + a.1 % 2 * w := hp.symm
        _ = w * a.1 := by
          rw [ih b ht, ← hk]
          have he := Nat.mod_add_div a.1 2
          calc
            2 * (w * (a.1 / 2)) + a.1 % 2 * w = w * (a.1 % 2 + 2 * (a.1 / 2)) := by
              simp [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm, Nat.add_comm]
            _ = w * a.1 := by rw [he]
  cases tr with
  | nil => exact False.elim h
  | cons a tr =>
    obtain ⟨⟨hn, hp⟩, ht⟩ := h
    rw [hn, hp]
    exact step a tr ht

private def trace (w k : ℕ) : List DigitRow :=
  (k, w * k) :: if h : k = 0 then [] else trace w (k / 2)
termination_by k
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private theorem trace_link (n p w k : ℕ) :
    through (mulRel n p w) (some (k, w * k)) (trace w (k / 2)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k / 2 = 0
    · rw [trace, dite_eq_left hk]
      refine ⟨⟨rfl, ?_⟩, by simp [through, mulRel, hk]⟩
      have he : k % 2 = k := by omega
      simp [hk, he, Nat.mul_comm]
    · rw [trace, dite_eq_right hk]
      refine ⟨⟨rfl, ?_⟩, ih (k / 2) (Nat.div_lt_self (by omega) (by decide))⟩
      calc
        2 * (w * (k / 2)) + k % 2 * w = w * (k % 2 + 2 * (k / 2)) := by
          simp [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm, Nat.add_comm]
        _ = w * k := by rw [Nat.mod_add_div]

private theorem trace_correct (w k : ℕ) :
    through (mulRel k (w * k) w) none (trace w k) := by
  rw [trace]
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  split
  · rename_i h
    simp [through, mulRel, h]
  · exact trace_link _ _ _ _

private abbrev JobRow := ℕ × ℕ × ℕ × ℕ × List DigitRow × List DigitRow

private abbrev jobId (r : JobRow) : ℕ := r.1
private abbrev completion (r : JobRow) : ℕ := r.2.1
private abbrev cost (r : JobRow) : ℕ := r.2.2.1
private abbrev total (r : JobRow) : ℕ := r.2.2.2.1
private abbrev timings (r : JobRow) : List DigitRow := r.2.2.2.2.1
private abbrev productTrace (r : JobRow) : List DigitRow := r.2.2.2.2.2

private theorem row_fields {r : JobRow} {s : Bits} (h : bitDecode s = some r) :
    decodeNat (fld 0 s) = jobId r ∧ decodeNat (fld 1 s) = completion r ∧
    decodeNat (fld 2 s) = cost r ∧ decodeNat (fld 3 s) = total r ∧
    bitDecode (fld 4 s) = some (timings r) ∧ bitDecode (suffix 5 s) = some (productTrace r) := by
  obtain ⟨j, C, p, acc, ts, tr⟩ := r
  obtain ⟨hj, h⟩ := decoder_fields h
  obtain ⟨hC, h⟩ := decoder_fields h
  obtain ⟨hp, h⟩ := decoder_fields h
  obtain ⟨ha, h⟩ := decoder_fields h
  obtain ⟨ht, hr⟩ := decoder_fields h
  exact ⟨nat_of_decode hj, nat_of_decode hC, nat_of_decode hp, nat_of_decode ha, ht, hr⟩

private def taskMatch (_ a b : Bits) : Bool :=
  natEq (fld 0 a) [true] &&
    (natEq (fld 0 b) [true] || natEq (fld 0 b) [false, true]) &&
    natEq (suffix 1 a) (fld 0 b)

private theorem polyTaskMatch :
    IsPolyTime fun s => taskMatch (fld 0 s) (fld 1 s) (suffix 2 s) := by
  have ha := polyFld 1
  have hb := polySuffix 2
  have hm := hb.comp (polyFld 0)
  exact combine Bool.and
    (combine Bool.and (polyNatEq (ha.comp (polyFld 0)) (polyConst [true]))
      (combine Bool.or (polyNatEq hm (polyConst [true]))
        (polyNatEq hm (polyConst [false, true]))))
    (polyNatEq (ha.comp (polySuffix 1)) hm)

private def taskLink (C a b : Bits) : Bool :=
  if a.isEmpty then !b.isEmpty else
  if b.isEmpty then succOK (suffix 1 a) C else
  !natEq (fld 0 a) (fld 0 b) && natLt (suffix 1 a) (suffix 1 b)

private theorem polyTaskLink :
    IsPolyTime fun s => taskLink (fld 0 s) (fld 1 s) (suffix 2 s) := by
  have ha := polyFld 1
  have hb := polySuffix 2
  exact polyIteB (ha.comp polyIsEmpty) (polyNotB (hb.comp polyIsEmpty))
    (polyIteB (hb.comp polyIsEmpty) (polySuccOK (ha.comp (polySuffix 1)) (polyFld 0))
      (combine Bool.and (polyNotB (polyNatEq (ha.comp (polyFld 0)) (hb.comp (polyFld 0))))
        (polyNatLt (ha.comp (polySuffix 1)) (hb.comp (polySuffix 1)))))

private def taskRel (C : ℕ) : Option DigitRow → Option DigitRow → Prop
  | none, none => False
  | none, some _ => True
  | some t, none => t.2 + 1 = C
  | some t, some t' => t.1 ≠ t'.1 ∧ t.2 < t'.2

private theorem taskLink_correct {C a b : Bits} (u v : Option DigitRow)
    (hu : decodeOptional a u)
    (hv : decodeOptional b v) :
    taskLink C a b = true ↔ taskRel (decodeNat C) u v := by
  cases u with
  | none =>
    subst a
    cases v with
    | none => subst b; simp [taskLink, taskRel]
    | some y => simp [taskLink, taskRel, pair_nonempty hv]
  | some x =>
    obtain ⟨k, q⟩ := x
    obtain ⟨hk, hq⟩ := decoder_fields hu
    have ha := pair_nonempty hu
    cases v with
    | none =>
      subst b
      simp [taskLink, taskRel, List.isEmpty_iff, ha, succOK, addOK, nat_of_decode hq,
        show decodeNat [true] = 1 from rfl]
    | some y =>
      obtain ⟨k', q'⟩ := y
      obtain ⟨hk', hq'⟩ := decoder_fields hv
      simp [taskLink, taskRel, List.isEmpty_iff, ha, pair_nonempty hv, natEq, natLt,
        nat_of_decode hk, nat_of_decode hq, nat_of_decode hk', nat_of_decode hq']

private def jobCheck (_ tasks row : Bits) : Bool :=
  all2 taskMatch [] tasks (fld 4 row) && adjacent taskLink (fld 1 row) (fld 4 row)

private theorem polyJobCheck :
    IsPolyTime fun s => jobCheck (fld 0 s) (fld 1 s) (suffix 2 s) :=
  combine Bool.and (polyAll2 polyTaskMatch (polyConst []) (polyFld 1)
    ((polySuffix 2).comp (polyFld 4)))
    (polyAdjacent polyTaskLink ((polySuffix 2).comp (polyFld 1)) ((polySuffix 2).comp (polyFld 4)))

private def taskMatches (a b : DigitRow) : Prop :=
  a.1 = 1 ∧ (b.1 = 1 ∨ b.1 = 2) ∧ a.2 = b.1

private def jobRel (tasks : List DigitRow) (row : JobRow) : Prop :=
  List.Forall₂ taskMatches tasks (timings row) ∧
    through (taskRel (completion row)) none (timings row)

private theorem jobCheck_correct {c tasks row : Bits} {ts : List DigitRow} {r : JobRow}
    (ht : bitDecode tasks = some ts) (hr : bitDecode row = some r) :
    jobCheck c tasks row = true ↔ jobRel ts r := by
  obtain ⟨_, hC, _, _, hs, _⟩ := row_fields hr
  simp only [jobCheck, jobRel, Bool.and_eq_true]
  rw [all2_correct (Q := taskMatches) ht hs, adjacent_correct (Q := taskRel (completion r)) hs]
  · intro a b u v hu hv
    simpa only [hC] using taskLink_correct (C := fld 1 row) (a := a) (b := b) u v hu hv
  · intro a b u v hu hv
    obtain ⟨a₁, a₂⟩ := u
    obtain ⟨b₁, b₂⟩ := v
    obtain ⟨ha₁, ha₂⟩ := decoder_fields hu
    obtain ⟨hb₁, _⟩ := decoder_fields hv
    simp [taskMatch, taskMatches, natEq, nat_of_decode ha₁, nat_of_decode ha₂, nat_of_decode hb₁,
      show decodeNat [true] = 1 from rfl, show decodeNat [false, true] = 2 from rfl, and_assoc]

private theorem head_pair {s : Bits} {xs : List DigitRow} (h : bitDecode s = some xs) :
    pairValue (fld 0 s) = xs.headD (0, 0) := by
  obtain ⟨bs, hb, hr⟩ := list_blocks h
  rw [blocks_decode_sound hb]
  cases hr with
  | nil => rfl
  | cons hba _ => simpa [fld] using pairValue_decode hba

private def releaseCheck (_ rw row : Bits) : Bool :=
  le (fld 0 rw) (suffix 1 (fld 0 (fld 4 row))) &&
    adjacent mulLink (pack3 (fld 1 row) (fld 2 row) (suffix 1 rw)) (suffix 5 row)

private theorem polyReleaseCheck :
    IsPolyTime fun s => releaseCheck (fld 0 s) (fld 1 s) (suffix 2 s) := by
  have hr := polyFld 1
  have hs := polySuffix 2
  exact combine Bool.and (polyLe (hr.comp (polyFld 0))
    (((hs.comp (polyFld 4)).comp (polyFld 0)).comp (polySuffix 1)))
    (polyAdjacent polyMulLink
      (polyPack (hs.comp (polyFld 1)) (polyPack (hs.comp (polyFld 2)) (hr.comp (polySuffix 1))))
      (hs.comp (polySuffix 5)))

private def releaseRel (rw : DigitRow) (r : JobRow) : Prop :=
  rw.1 ≤ ((timings r).headD (0, 0)).2 ∧
    through (mulRel (completion r) (cost r) rw.2) none (productTrace r)

private theorem releaseCheck_correct {c rw row : Bits} {v : DigitRow} {r : JobRow}
    (hv : bitDecode rw = some v) (hr : bitDecode row = some r) :
    releaseCheck c rw row = true ↔ releaseRel v r := by
  obtain ⟨d, w⟩ := v
  obtain ⟨hd, hw⟩ := decoder_fields hv
  obtain ⟨_, hC, hp, _, hs, ht⟩ := row_fields hr
  have he := congrArg Prod.snd (head_pair hs)
  simp only [releaseCheck, releaseRel, Bool.and_eq_true]
  rw [adjacent_correct (Q := mulRel (completion r) (cost r) w) ht]
  · change (le (fld 0 rw) (suffix 1 (fld 0 (fld 4 row))) = true ∧ _) ↔ _
    change decodeNat (suffix 1 (fld 0 (fld 4 row))) = _ at he
    simp [le, natLt, nat_of_decode hd, he]
  · intro a b u v hu hv
    refine mulLink_correct (a := a) (b := b) ?_ ?_ ?_ u v hu hv
    · simpa [pack3, fld] using hC
    · simpa [pack3, fld, Function.iterate_succ_apply] using hp
    · simpa [pack3, suffix, Function.iterate_succ_apply] using nat_of_decode hw

private def rowLink (bound a b : Bits) : Bool :=
  if a.isEmpty then b.isEmpty || natEq (fld 2 b) (fld 3 b)
  else if b.isEmpty then le (fld 3 a) bound
  else natLt (fld 0 a) (fld 0 b) && addOK (fld 3 a) (fld 2 b) (fld 3 b)

private theorem polyRowLink :
    IsPolyTime fun s => rowLink (fld 0 s) (fld 1 s) (suffix 2 s) := by
  have ha := polyFld 1
  have hb := polySuffix 2
  exact polyIteB (ha.comp polyIsEmpty)
    (combine Bool.or (hb.comp polyIsEmpty) (polyNatEq (hb.comp (polyFld 2)) (hb.comp (polyFld 3))))
    (polyIteB (hb.comp polyIsEmpty) (polyLe (ha.comp (polyFld 3)) (polyFld 0))
      (combine Bool.and (polyNatLt (ha.comp (polyFld 0)) (hb.comp (polyFld 0)))
        (polyAddOK (ha.comp (polyFld 3)) (hb.comp (polyFld 2)) (hb.comp (polyFld 3)))))

private def rowRel (K : ℕ) : Option JobRow → Option JobRow → Prop
  | none, none => True
  | none, some b => cost b = total b
  | some a, none => total a ≤ K
  | some a, some b => jobId a < jobId b ∧ total a + cost b = total b

private theorem rowLink_correct {K a b : Bits} (u v : Option JobRow)
    (hu : decodeOptional a u)
    (hv : decodeOptional b v) :
    rowLink K a b = true ↔ rowRel (decodeNat K) u v := by
  cases u with
  | none =>
    subst a
    cases v with
    | none => subst b; simp [rowLink, rowRel]
    | some y =>
      obtain ⟨_, _, hp, ht, _, _⟩ := row_fields hv
      simp [rowLink, rowRel, List.isEmpty_iff, pair_nonempty hv, natEq, hp, ht]
  | some x =>
    obtain ⟨hi, _, _, ht, _, _⟩ := row_fields hu
    have ha := pair_nonempty hu
    cases v with
    | none =>
      subst b
      simp [rowLink, rowRel, List.isEmpty_iff, ha, le, natLt, ht]
    | some y =>
      obtain ⟨hi', _, hp', ht', _, _⟩ := row_fields hv
      simp [rowLink, rowRel, List.isEmpty_iff, ha, pair_nonempty hv, natLt, addOK,
        hi, hi', ht, hp', ht']

private def separate (a b : Bits) : Bool :=
  !(natEq (fld 0 a) (fld 0 b) && natEq (suffix 1 a) (suffix 1 b))

private theorem polySeparate :
    IsPolyTime fun s => separate (fld 0 s) (suffix 1 s) := by
  have ha := polyFld 0
  have hb := polySuffix 1
  exact polyNotB (combine Bool.and (polyNatEq (ha.comp (polyFld 0)) (hb.comp (polyFld 0)))
    (polyNatEq (ha.comp (polySuffix 1)) (hb.comp (polySuffix 1))))

private theorem separate_correct {a b : Bits} {u v : DigitRow}
    (hu : bitDecode a = some u) (hv : bitDecode b = some v) :
    separate a b = true ↔ u ≠ v := by
  obtain ⟨p, t⟩ := u
  obtain ⟨p', t'⟩ := v
  obtain ⟨ha₁, ha₂⟩ := decoder_fields hu
  obtain ⟨hb₁, hb₂⟩ := decoder_fields hv
  simp [separate, natEq, nat_of_decode ha₁, nat_of_decode ha₂, nat_of_decode hb₁,
    nat_of_decode hb₂, imp_iff_not_or]

private def separateFrom (ts b : Bits) : Bool :=
  allF separate b ts

private theorem polySeparateFrom :
    IsPolyTime fun s => separateFrom (fld 0 s) (suffix 1 s) :=
  polyAllF polySeparate (polySuffix 1) (polyFld 0)

private def rowsSeparate (a b : Bits) : Bool :=
  natEq (fld 0 a) (fld 0 b) || allF separateFrom (fld 4 a) (fld 4 b)

private theorem polyRowsSeparate :
    IsPolyTime fun s => rowsSeparate (fld 0 s) (suffix 1 s) := by
  have ha := polyFld 0
  have hb := polySuffix 1
  exact combine Bool.or (polyNatEq (ha.comp (polyFld 0)) (hb.comp (polyFld 0)))
    (polyAllF polySeparateFrom (ha.comp (polyFld 4)) (hb.comp (polyFld 4)))

private def rowsRel (a b : JobRow) : Prop :=
  jobId a = jobId b ∨ ∀ v ∈ timings b, ∀ u ∈ timings a, v ≠ u

private theorem rowsSeparate_correct {a b : Bits} {u v : JobRow}
    (hu : bitDecode a = some u) (hv : bitDecode b = some v) :
    rowsSeparate a b = true ↔ rowsRel u v := by
  obtain ⟨hi, _, _, _, ht, _⟩ := row_fields hu
  obtain ⟨hi', _, _, _, ht', _⟩ := row_fields hv
  simp only [rowsSeparate, rowsRel, Bool.or_eq_true, natEq, decide_eq_true_eq, hi, hi']
  rw [allF_correct ht']
  intro r x hr
  exact allF_correct ht (fun _ _ ha => separate_correct hr ha)

private def check (x w : Bits) : Bool :=
  (bitDecode (α := UnitJobShopReleaseWeightedInstance) x).isSome &&
    (bitDecode (α := List JobRow) w).isSome &&
    natEq (fld 0 (fld 0 x)) [false, true] &&
    all2 jobCheck [] (fld 1 (fld 0 x)) w &&
    all2 releaseCheck [] (suffix 1 x) w &&
    adjacent rowLink (suffix 2 (fld 0 x)) w &&
    allF (fun c r => allF rowsSeparate r c) w w

private theorem polyCheckRaw :
    IsPolyTime fun s => check (fld 0 s) (suffix 1 s) := by
  have hDigit := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hRows := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod (polyDecodable_list hDigit) (polyDecodable_list hDigit))))))
  have hInst := polyDecodable_prod
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list hDigit)) polyDecodable_nat))
    (polyDecodable_list hDigit)
  have hx := polyFld 0
  have hw := polySuffix 1
  have hparent := hx.comp (polyFld 0)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (hInst _ hx) (hRows _ hw))
      (polyNatEq (hparent.comp (polyFld 0)) (polyConst [false, true])))
      (polyAll2 polyJobCheck (polyConst []) (hparent.comp (polyFld 1)) hw))
      (polyAll2 polyReleaseCheck (polyConst []) (hx.comp (polySuffix 1)) hw))
      (polyAdjacent polyRowLink (hparent.comp (polySuffix 2)) hw))
      (polyAllF (P := fun c r => allF rowsSeparate r c)
        (polyAllF polyRowsSeparate (polySuffix 1) (polyFld 0)) hw hw)

private theorem polyCheck : IsPolyTime (fun s : Bits × Bits => check s.1 s.2) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have h := (polyPack ((polyFld 0).comp hu) ((polySuffix 1).comp hu)).comp polyCheckRaw
  apply polyEncoded (polyBit h)
  rintro ⟨x, w⟩
  change [_] = [check x w]
  let s := delimit (bitEncode x) ++ bitEncode w
  change [check (firstFrame (delimit (unframeBits (firstFrame s)) ++
    unframeBits (afterFrame s))) (afterFrame (delimit (unframeBits (firstFrame s)) ++
    unframeBits (afterFrame s)))] = [check x w]
  simp only [s, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

private def certificate (i : UnitJobShopReleaseWeightedInstance) (rs : List JobRow) : Prop :=
  i.1.1 = 2 ∧ List.Forall₂ jobRel i.1.2.1 rs ∧ List.Forall₂ releaseRel i.2 rs ∧
    through (rowRel i.1.2.2) none rs ∧ ∀ u ∈ rs, ∀ v ∈ rs, rowsRel u v

private theorem check_correct {x w : Bits} {i : UnitJobShopReleaseWeightedInstance}
    {rs : List JobRow} (hi : bitDecode x = some i) (hr : bitDecode w = some rs) :
    check x w = true ↔ certificate i rs := by
  obtain ⟨⟨m, jobs, K⟩, rw⟩ := i
  obtain ⟨hp, hrel⟩ := decoder_fields hi
  obtain ⟨hm, hp⟩ := decoder_fields hp
  obtain ⟨hj, hK⟩ := decoder_fields hp
  simp only [check, hi, hr, Option.isSome_some, Bool.true_and, Bool.and_eq_true, certificate,
    natEq, decide_eq_true_eq, nat_of_decode hm]
  change (((m = 2 ∧ all2 jobCheck [] (fld 1 (fld 0 x)) w = true) ∧
    all2 releaseCheck [] (suffix 1 x) w = true) ∧ adjacent rowLink (suffix 2 (fld 0 x)) w = true) ∧
    allF (fun c r => allF rowsSeparate r c) w w = true ↔ _
  change bitDecode (fld 1 (fld 0 x)) = some jobs at hj
  change bitDecode (suffix 2 (fld 0 x)) = some K at hK
  have hsep : allF (fun c r => allF rowsSeparate r c) w w = true ↔
      ∀ u ∈ rs, ∀ v ∈ rs, rowsRel u v := by
    refine allF_correct (s := w) (c := w) hr ?_
    intro a u ha
    exact allF_correct (P := rowsSeparate) (s := w) (c := a) hr
      (fun _ _ hb => rowsSeparate_correct ha hb)
  rw [all2_correct hj hr (fun _ _ _ _ => jobCheck_correct),
    all2_correct hrel hr (fun _ _ _ _ => releaseCheck_correct),
    adjacent_correct (Q := rowRel K) hr (fun a b u v hu hv => by
      simpa only [nat_of_decode hK] using
        rowLink_correct (K := suffix 2 (fld 0 x)) (a := a) (b := b) u v hu hv),
    hsep]
  simp only [and_assoc]

private theorem aligned {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (j : Fin xs.length) :
    R (xs.get j) (ys.get ⟨j, h.length_eq ▸ j.isLt⟩) := by
  induction h with
  | nil => exact Fin.elim0 j
  | cons hr _ ih =>
    cases j using Fin.cases with
    | zero => exact hr
    | succ j => exact ih j

private theorem aligned_ofFn {α β : Type} {R : α → β → Prop} (xs : List α)
    (f : Fin xs.length → β) (h : ∀ j, R (xs.get j) (f j)) : List.Forall₂ R xs (List.ofFn f) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.ofFn_succ]
    exact .cons (h 0) (ih (f ∘ Fin.succ) fun j => h j.succ)

private theorem with_last {α : Type} (P : Option α → Option α → Prop)
    (a : α) (xs : List α) :
    through P (some a) xs ↔
      (a :: xs).IsChain (fun x y => P (some x) (some y)) ∧
        P (some ((a :: xs).getLast (List.cons_ne_nil _ _))) none := by
  induction xs generalizing a with
  | nil => simp [through]
  | cons b xs ih => simp [through, ih, List.isChain_cons_cons, and_assoc]

private theorem endpoints {α : Type} {P : Option α → Option α → Prop} {xs : List α}
    (hn : xs ≠ []) :
    through P none xs ↔ P none (some (xs.head hn)) ∧
      xs.IsChain (fun x y => P (some x) (some y)) ∧ P (some (xs.getLast hn)) none := by
  cases xs with
  | nil => exact (hn rfl).elim
  | cons a xs => simp only [through, with_last, List.head_cons]

private theorem timings_nonempty {tasks : List DigitRow} {r : JobRow} (h : jobRel tasks r) :
    timings r ≠ [] := by
  intro he
  have h' := h.2
  rw [he] at h'
  exact h'

private theorem total_bound (K : ℕ) (rs : List JobRow) (h : through (rowRel K) none rs) :
    (rs.map cost).sum ≤ K := by
  have step (r : JobRow) (rs : List JobRow) (h : through (rowRel K) (some r) rs) :
      total r + (rs.map cost).sum ≤ K := by
    induction rs generalizing r with
    | nil => simpa [through, rowRel] using h
    | cons s rs ih =>
      obtain ⟨⟨_, he⟩, hs⟩ := h
      simpa [← he, Nat.add_assoc] using ih s hs
  cases rs with
  | nil => simp
  | cons r rs =>
    obtain ⟨he, hr⟩ := h
    change cost r = total r at he
    rw [List.map_cons, List.sum_cons, he]
    exact step r rs hr

private theorem jobId_chain {rs : List JobRow} {K : ℕ} (h : through (rowRel K) none rs) :
    rs.IsChain (fun a b => jobId a < jobId b) := by
  by_cases hn : rs = []
  · simp [hn]
  · exact ((endpoints hn).mp h).2.1.imp fun _ _ hab => hab.1

private theorem strictMono_fin {n : ℕ} (f : Fin n → ℕ)
    (h : ∀ j k : Fin n, k.val = j.val + 1 → f j < f k) : StrictMono f := by
  cases n with
  | zero => intro j; exact Fin.elim0 j
  | succ n => exact Fin.strictMono_iff_lt_succ.mpr fun _ => h _ _ rfl

private theorem rowId_strict {rs : List JobRow} {K : ℕ} (h : through (rowRel K) none rs) :
    StrictMono (fun j : Fin rs.length => jobId (rs.get j)) := by
  apply strictMono_fin
  intro j k he
  have hk : j.val + 1 < rs.length := he ▸ k.isLt
  simpa only [List.get_eq_getElem, he] using (jobId_chain h).getElem (i := j.val) hk

private theorem length_one {i : UnitJobShopReleaseWeightedInstance} (h : WellFormed i)
    (t : Task i.1) : taskLength i.1 t = 1 :=
  (h.2.2.1 _ (List.get_mem _ _) _ (List.get_mem _ _)).1

private theorem certificate_sound {i : UnitJobShopReleaseWeightedInstance} {rs : List JobRow}
    (h : certificate i rs) : WellFormed i ∧ UnitJobShopReleaseWeightedFeasible i := by
  obtain ⟨hm, hjobs, hrel, htotal, hsep⟩ := h
  let r (j : Fin i.1.2.1.length) : JobRow := rs.get ⟨j, hjobs.length_eq ▸ j.isLt⟩
  have hj (j : Fin i.1.2.1.length) : jobRel (i.1.2.1.get j) (r j) := aligned hjobs j
  have hlen : i.2.length = i.1.2.1.length := hrel.length_eq.trans hjobs.length_eq.symm
  have hr (j : Fin i.1.2.1.length) : releaseRel (i.2.getD j (0, 0)) (r j) := by
    have hj' : j.val < i.2.length := hlen.symm ▸ j.isLt
    simpa [r, List.getD_eq_getElem, hj'] using aligned hrel ⟨j, hj'⟩
  let certTask (t : Task i.1) :=
    (timings (r t.1)).get ⟨t.2, (hj t.1).1.length_eq ▸ t.2.isLt⟩
  have ht (t : Task i.1) : taskMatches ((i.1.2.1.get t.1).get t.2) (certTask t) :=
    aligned (hj t.1).1 t.2
  have hchain (j : Fin i.1.2.1.length) :=
    ((endpoints (timings_nonempty (hj j))).mp (hj j).2).2.1
  have hin (j : Fin i.1.2.1.length) : i.1.2.1.get j ≠ [] := by
    have hne := timings_nonempty (hj j)
    have hlength := (hj j).1.length_eq
    exact List.length_pos_iff_ne_nil.mp (hlength.symm ▸ List.length_pos_iff_ne_nil.mpr hne)
  have hstep (j : Fin i.1.2.1.length) (k k' : Fin (i.1.2.1.get j).length)
      (he : k'.val = k.val + 1) :
      (certTask ⟨j, k⟩).1 ≠ (certTask ⟨j, k'⟩).1 ∧
        (certTask ⟨j, k⟩).2 < (certTask ⟨j, k'⟩).2 := by
    have hk' : k.val + 1 < (i.1.2.1.get j).length := he ▸ k'.isLt
    have hbound : k.val + 1 < (timings (r j)).length := (hj j).1.length_eq ▸ hk'
    have hh := (hchain j).getElem (i := k.val) hbound
    simpa [taskRel, certTask, he] using hh
  have hwf : WellFormed i := by
    refine ⟨hm, ?_, ?_, ?_, hlen⟩
    · intro ts hts
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hts
      exact hin j
    · intro ts hts t htt
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hts
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp htt
      obtain ⟨hl, hp, he⟩ := ht ⟨j, k⟩
      change ((i.1.2.1.get j).get k).2 = (certTask ⟨j, k⟩).1 at he
      change (certTask ⟨j, k⟩).1 = 1 ∨ (certTask ⟨j, k⟩).1 = 2 at hp
      exact ⟨hl, by rcases hp with hp | hp <;> omega, by rcases hp with hp | hp <;> omega⟩
    · intro ts hts
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hts
      rw [List.isChain_iff_getElem]
      intro k hk
      have h := (hstep j ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl).1
      simpa [← (ht ⟨j, ⟨k, by omega⟩⟩).2.2, ← (ht ⟨j, ⟨k + 1, hk⟩⟩).2.2] using h
  refine ⟨hwf, fun t => (certTask t).2, ?_, ?_, ?_, ?_, fun j => completion (r j), ?_, ?_⟩
  · intro t t' hp hs
    have hp' : (certTask t).1 = (certTask t').1 :=
      (ht t).2.2.symm.trans (hp.trans (ht t').2.2)
    have heq : certTask t = certTask t' := Prod.ext hp' hs
    obtain ⟨j, k⟩ := t
    obtain ⟨j', k'⟩ := t'
    by_cases he : j = j'
    · subst j'
      have hmono : StrictMono (fun k : Fin (i.1.2.1.get j).length => (certTask ⟨j, k⟩).2) :=
        strictMono_fin _ (fun k k' h => (hstep j k k' h).2)
      have hk := hmono.injective hs
      cases hk
      rfl
    · have hd : jobId (r j) ≠ jobId (r j') :=
        fun hh => he (Fin.ext (congrArg (fun k : Fin rs.length => k.val)
          ((rowId_strict htotal).injective hh)))
      have hdis := hsep (r j) (List.get_mem _ _) (r j') (List.get_mem _ _)
      exact ((hdis.resolve_left hd) _ (List.get_mem _ _) _ (List.get_mem _ _) heq.symm).elim
  · intro _ t' _ hs
    rw [length_one hwf t']
    omega
  · intro j k k' he
    rw [length_one hwf]
    exact (hstep j k k' he).2
  · intro j k hk
    have h₀ := (hr j).1
    rcases hts : timings (r j) with _ | ⟨t, ts⟩
    · exact (timings_nonempty (hj j) hts).elim
    · simpa [certTask, List.get_eq_getElem, hk, hts] using h₀
  · intro j k hk
    rw [length_one hwf]
    have hh := ((endpoints (timings_nonempty (hj j))).mp (hj j).2).2.2
    change ((timings (r j)).getLast _).2 + 1 = completion (r j) at hh
    have hn := (hj j).1.length_eq
    rw [List.getLast_eq_getElem] at hh
    have he : k.val = (timings (r j)).length - 1 := by omega
    change completion (r j) = ((timings (r j)).get _).2 + 1
    simpa only [List.get_eq_getElem, he] using hh.symm
  · have hsum := total_bound _ _ htotal
    have he : rs = List.ofFn r := by
      apply List.ext_getElem
      · simp [hjobs.length_eq]
      · intro n hn hnr
        simp [r]
    rw [he, List.map_ofFn, List.sum_ofFn] at hsum
    have hcost (j : Fin i.1.2.1.length) :
        cost (r j) = (i.2.getD j (0, 0)).2 * completion (r j) := mulRel_sound _ _ _ _ (hr j).2
    simpa only [Function.comp_apply, hcost] using hsum

private def lastTask {i : UnitJobShopReleaseWeightedInstance} (h : WellFormed i)
    (j : Fin i.1.2.1.length) : Fin (i.1.2.1.get j).length :=
  ⟨(i.1.2.1.get j).length - 1, by
    have hn := h.2.1 _ (List.get_mem _ j)
    have hl := List.length_pos_iff_ne_nil.mpr hn
    omega⟩

private theorem val_lastTask {i : UnitJobShopReleaseWeightedInstance} (h : WellFormed i)
    (j : Fin i.1.2.1.length) : (lastTask h j).val + 1 = (i.1.2.1.get j).length := by
  have := (lastTask h j).isLt
  change (i.1.2.1.get j).length - 1 + 1 = _
  omega

private theorem decoded_nat_size {x : Bits} {a : ℕ} (h : bitDecode x = some a) :
    a.size ≤ x.length + 1 := by
  have hn := Cslib.Complexity.FramedCNF.length_normalizeNat_le x
  rwa [normalizeNat_eq_encode_decode, nat_of_decode h, BinaryNatEncoding.length_encodeNat] at hn

private theorem instance_sizes {x : Bits} {i : UnitJobShopReleaseWeightedInstance}
    (hi : bitDecode x = some i) :
    i.1.2.1.length ≤ x.length ∧ Fintype.card (Task i.1) ≤ x.length ∧
    i.1.2.2.size ≤ x.length + 1 ∧
    ∀ r ∈ i.2, r.1.size ≤ x.length + 1 := by
  obtain ⟨⟨m, jobs, K⟩, rs⟩ := i
  obtain ⟨hp, hrs⟩ := decoder_fields hi
  obtain ⟨_, hp⟩ := decoder_fields hp
  obtain ⟨hjobs, hK⟩ := decoder_fields hp
  have hp₀ := length_frames x
  have hp₁ := length_frames (fld 0 x)
  have hp₂ := length_frames (suffix 1 (fld 0 x))
  change bitDecode (fld 1 (fld 0 x)) = some jobs at hjobs
  change bitDecode (suffix 2 (fld 0 x)) = some K at hK
  have hl := decoded_list_length_le hjobs
  have hs := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le) hjobs
  have hK' := decoded_nat_size hK
  change 2 * (fld 0 x).length + (suffix 1 x).length ≤ x.length at hp₀
  change 2 * (fld 0 (fld 0 x)).length + (suffix 1 (fld 0 x)).length ≤ (fld 0 x).length at hp₁
  change 2 * (fld 1 (fld 0 x)).length + (suffix 2 (fld 0 x)).length ≤
    (suffix 1 (fld 0 x)).length at hp₂
  change jobs.length ≤ x.length ∧ Fintype.card (Task (m, jobs, K)) ≤ x.length ∧
    K.size ≤ x.length + 1 ∧ _
  refine ⟨by omega, ?_, by omega, ?_⟩
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have he : jobs.map List.length =
        List.ofFn (fun j : Fin jobs.length => (jobs.get j).length) := by
      simp
    rw [he, List.sum_ofFn] at hs
    exact hs.trans (by omega)
  · intro r hr
    obtain ⟨bs, hbs, hs⟩ := list_blocks hrs
    have hl : (bs.map delimit).flatten.length ≤ x.length := by
      rw [← blocks_decode_sound hbs]
      omega
    clear hbs hrs hi
    have aux : r.1.size ≤ (bs.map delimit).flatten.length := by
      clear hl
      induction hs with
      | nil => simp at hr
      | @cons bits u bs rs hbu _ ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
        rcases List.mem_cons.mp hr with rfl | hmem
        · obtain ⟨d, w⟩ := r
          obtain ⟨_, _, he, ha, _⟩ := decoded_pair_parts hbu
          have hsz := decoded_nat_size ha
          rw [he, List.length_append, length_delimit]
          exact hsz.trans (by omega)
        · have := ih hmem
          omega
    exact aux.trans (hl.trans (Nat.le_succ _))

-- Above the largest release date and the objective bound, retain the order of
-- distinct occupied times by replacing each time with its rank in that suffix.
private theorem compress {i : UnitJobShopReleaseWeightedInstance} (h : WellFormed i)
    (hf : UnitJobShopReleaseWeightedFeasible i) (B : ℕ) (hK : i.1.2.2 ≤ B)
    (hB : ∀ j : Fin i.1.2.1.length, (i.2.getD j (0, 0)).1 ≤ B) :
    ∃ τ : Task i.1 → ℕ, (∀ t, τ t ≤ B + Fintype.card (Task i.1)) ∧
      (∀ t t', taskProcessor i.1 t = taskProcessor i.1 t' → τ t = τ t' → t = t') ∧
      (∀ j (k k' : Fin (i.1.2.1.get j).length), k'.val = k.val + 1 → τ ⟨j, k⟩ < τ ⟨j, k'⟩) ∧
      (∀ j (k : Fin (i.1.2.1.get j).length), k.val = 0 → (i.2.getD j (0, 0)).1 ≤ τ ⟨j, k⟩) ∧
      ∑ j : Fin i.1.2.1.length, (i.2.getD j (0, 0)).2 * (τ ⟨j, lastTask h j⟩ + 1) ≤ i.1.2.2 := by
  classical
  obtain ⟨σ, hsep, _, hstep, hrel, C, hC, hsum⟩ := hf
  let times := Finset.univ.image σ
  let past (u : ℕ) := times.filter fun v => B ≤ v ∧ v < u
  let f (u : ℕ) := min u B + (past u).card
  have fixed (u : ℕ) (hu : u ≤ B) : f u = u := by
    have he : past u = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hh := (Finset.mem_filter.mp hv).2
      omega
    simp [f, he, min_eq_left hu]
  have mono (t t' : Task i.1) (htt : σ t < σ t') : f (σ t) < f (σ t') := by
    by_cases ht : σ t < B
    · have hmin : σ t < min (σ t') B := lt_min htt ht
      rw [fixed _ ht.le]
      exact hmin.trans_le (Nat.le_add_right _ _)
    · have hsub : past (σ t) ⊂ past (σ t') := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨?_, ?_⟩
        · intro v hv
          obtain ⟨hm, hb, hh⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hm, hb, hh.trans htt⟩
        · intro he
          have hmem : σ t ∈ past (σ t') :=
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩,
              Nat.le_of_not_gt ht, htt⟩
          rw [← he] at hmem
          exact (Nat.lt_irrefl _ (Finset.mem_filter.mp hmem).2.2)
      have hl := Finset.card_lt_card hsub
      exact Nat.add_lt_add_of_le_of_lt (min_le_min_right _ htt.le) hl
  let τ (t : Task i.1) := f (σ t)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hc : (past (σ t)).card ≤ Fintype.card (Task i.1) :=
      (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq Finset.card_univ)
    change min (σ t) B + (past (σ t)).card ≤ _
    exact Nat.add_le_add (min_le_right _ _) hc
  · intro t t' hp he
    apply hsep _ _ hp
    rcases lt_trichotomy (σ t) (σ t') with hlt | hh | hgt
    · exact ((mono _ _ hlt).ne he).elim
    · exact hh
    · exact ((mono _ _ hgt).ne he.symm).elim
  · intro j k k' he
    have hh := hstep j k k' he
    rw [length_one h] at hh
    exact mono _ _ hh
  · intro j k hk
    exact (le_min (hrel j k hk) (hB j)).trans (Nat.le_add_right _ _)
  · convert hsum using 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hw : (i.2.getD j (0, 0)).2 = 0
    · rw [hw, Nat.zero_mul, Nat.zero_mul]
    · have hcost : (i.2.getD j (0, 0)).2 * C j ≤ i.1.2.2 :=
        (Finset.single_le_sum (f := fun j : Fin i.1.2.1.length => (i.2.getD j (0, 0)).2 * C j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum
      have hc : C j ≤ B :=
        (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hw)).trans (hcost.trans hK)
      have he := hC j (lastTask h j) (val_lastTask h j)
      rw [length_one h] at he
      change _ * (f (σ ⟨j, lastTask h j⟩) + 1) = _
      rw [fixed _ (by omega), ← he]

private def nthCost {n : ℕ} (f : Fin n → ℕ) (j : ℕ) : ℕ :=
  if h : j < n then f ⟨j, h⟩ else 0

private def certRows {i : UnitJobShopReleaseWeightedInstance} (h : WellFormed i)
    (τ : Task i.1 → ℕ) : List JobRow :=
  let C (j : Fin i.1.2.1.length) := τ ⟨j, lastTask h j⟩ + 1
  let w (j : Fin i.1.2.1.length) := (i.2.getD j (0, 0)).2
  List.ofFn fun j => (j.val, C j, w j * C j,
    ∑ k ∈ Finset.range (j.val + 1), nthCost (fun j => w j * C j) k,
    List.ofFn fun k : Fin (i.1.2.1.get j).length => (taskProcessor i.1 ⟨j, k⟩, τ ⟨j, k⟩),
    trace (w j) (C j))

private theorem certRows_correct {i : UnitJobShopReleaseWeightedInstance} (h : WellFormed i)
    (τ : Task i.1 → ℕ)
    (hsep : ∀ t t', taskProcessor i.1 t = taskProcessor i.1 t' → τ t = τ t' → t = t')
    (hstep : ∀ j (k k' : Fin (i.1.2.1.get j).length), k'.val = k.val + 1 → τ ⟨j, k⟩ < τ ⟨j, k'⟩)
    (hrel : ∀ j (k : Fin (i.1.2.1.get j).length), k.val = 0 → (i.2.getD j (0, 0)).1 ≤ τ ⟨j, k⟩)
    (hcost : ∑ j : Fin i.1.2.1.length, (i.2.getD j (0, 0)).2 * (τ ⟨j, lastTask h j⟩ + 1) ≤
      i.1.2.2) :
    certificate i (certRows h τ) := by
  let n := i.1.2.1.length
  let C (j : Fin n) := τ ⟨j, lastTask h j⟩ + 1
  let w (j : Fin n) := (i.2.getD j (0, 0)).2
  let f (j : Fin n) := w j * C j
  let ts (j : Fin n) := List.ofFn fun k : Fin (i.1.2.1.get j).length =>
    (taskProcessor i.1 ⟨j, k⟩, τ ⟨j, k⟩)
  let r (j : Fin n) : JobRow := (j.val, C j, f j,
    ∑ k ∈ Finset.range (j.val + 1), nthCost f k, ts j, trace (w j) (C j))
  change certificate i (List.ofFn r)
  have ht (j : Fin n) : ts j ≠ [] := by
    have hh := (lastTask h j).isLt
    simpa [ts, ← List.length_pos_iff_ne_nil] using (by omega : 0 < (i.1.2.1.get j).length)
  have hre (j : Fin n) (hj : j.val < i.2.length) : i.2[j.val] = i.2.getD j (0, 0) :=
    (List.getD_eq_getElem _ _ hj).symm
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  · apply aligned_ofFn
    intro j
    refine ⟨aligned_ofFn _ _ (fun k => ?_), ?_⟩
    · obtain ⟨hl, hp, hp'⟩ := h.2.2.1 _ (List.get_mem _ j) _ (List.get_mem _ k)
      change 1 ≤ ((i.1.2.1.get j).get k).2 at hp
      change ((i.1.2.1.get j).get k).2 ≤ 2 at hp'
      exact ⟨hl, by
        change ((i.1.2.1.get j).get k).2 = 1 ∨ ((i.1.2.1.get j).get k).2 = 2
        omega, rfl⟩
    · change through (taskRel (C j)) none (ts j)
      rw [endpoints (ht j)]
      refine ⟨trivial, ?_, ?_⟩
      · rw [List.isChain_iff_getElem]
        intro k hk
        have hk' : k + 1 < (i.1.2.1.get j).length := by simpa [ts] using hk
        have hc := (h.2.2.2.1 _ (List.get_mem _ j)).getElem (i := k) hk'
        have hs := hstep j ⟨k, by omega⟩ ⟨k + 1, hk'⟩ rfl
        simpa [ts, taskRel, taskProcessor, List.get_eq_getElem] using And.intro hc hs
      · change ((ts j).getLast _).2 + 1 = C j
        rw [List.getLast_eq_getElem]
        simp [ts, C, lastTask]
  · apply List.forall₂_of_length_eq_of_get
    · simpa using h.2.2.2.2
    · intro j hj hj'
      let jf : Fin n := ⟨j, by simpa using hj'⟩
      change releaseRel i.2[j] ((List.ofFn r)[j])
      rw [List.getElem_ofFn, hre jf hj]
      change _ ≤ ((ts jf).headD (0, 0)).2 ∧ _
      refine ⟨?_, trace_correct (w jf) (C jf)⟩
      have hk : 0 < (i.1.2.1.get jf).length := Nat.zero_lt_of_lt (lastTask h jf).isLt
      have hh : (ts jf).headD (0, 0) = (ts jf)[0]'(by simpa [ts] using hk) := by
        rw [List.headD_eq_head?_getD, List.head?_eq_getElem?]
        rw [List.getElem?_eq_getElem (by simpa [ts] using hk)]
        rfl
      rw [hh]
      simpa only [ts, List.getElem_ofFn] using hrel jf ⟨0, hk⟩ rfl
  · by_cases hn : n = 0
    · have he : List.ofFn r = [] := List.eq_nil_of_length_eq_zero (by simpa using hn)
      rw [he]
      trivial
    · have hne : List.ofFn r ≠ [] := by
        apply List.length_pos_iff_ne_nil.mp
        simpa only [List.length_ofFn] using Nat.pos_of_ne_zero hn
      rw [endpoints hne]
      have hhead : (List.ofFn r).head hne = r ⟨0, Nat.pos_of_ne_zero hn⟩ := by
        rw [List.head_eq_getElem, List.getElem_ofFn]
      refine ⟨?_, ?_, ?_⟩
      · rw [hhead]
        simp [r, rowRel, nthCost, Nat.pos_of_ne_zero hn]
      · rw [List.isChain_iff_getElem]
        intro j hj
        have hfin : j + 1 < n := by simpa using hj
        simp only [List.getElem_ofFn, r, rowRel]
        refine ⟨Nat.lt_succ_self _, ?_⟩
        change (∑ k ∈ Finset.range (j + 1), nthCost f k) + f ⟨j + 1, hfin⟩ =
          ∑ k ∈ Finset.range (j + 1 + 1), nthCost f k
        rw [Finset.sum_range_succ (nthCost f) (j + 1)]
        simp only [nthCost, dite_eq_left hfin]
      · rw [List.getLast_eq_getElem, List.getElem_ofFn]
        change (∑ k ∈ Finset.range (((List.ofFn r).length - 1) + 1), nthCost f k) ≤ _
        have he : ((List.ofFn r).length - 1) + 1 = n := by
          rw [List.length_ofFn]
          omega
        rw [he, ← Fin.sum_univ_eq_sum_range]
        simpa [nthCost, f, w, C] using hcost
  · intro a ha b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hb
    by_cases he : j = j'
    · subst j'
      exact Or.inl rfl
    · refine Or.inr (fun v hv u hu huv => ?_)
      change v ∈ ts j' at hv
      change u ∈ ts j at hu
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hu
      obtain ⟨k', rfl⟩ := List.mem_ofFn.mp hv
      exact he (congrArg Sigma.fst (hsep ⟨j, k⟩ ⟨j', k'⟩
        (congrArg Prod.fst huv.symm) (congrArg Prod.snd huv.symm)))

private theorem trace_bounds (w k : ℕ) :
    (trace w k).length ≤ k.size + 1 ∧ ∀ q ∈ trace w k, q.1 ≤ k ∧ q.2 ≤ w * k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [trace]
    split
    · rename_i hk
      subst k
      simp
    · rename_i hk
      have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide : 1 < 2)
      obtain ⟨hl, hb⟩ := ih _ hlt
      have hs := congrArg List.length (encodeNat_eq_cons hk)
      simp only [BinaryNatEncoding.length_encodeNat, List.length_cons] at hs
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨h₁, h₂⟩ := hb q hq
        exact ⟨h₁.trans hlt.le, h₂.trans (Nat.mul_le_mul_left _ hlt.le)⟩

private theorem encode_pair_length {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem encode_list_length {α : Type} [BitstringEncoding α] (xs : List α) (D : ℕ)
    (h : ∀ x ∈ xs, (bitEncode x).length ≤ D) :
    (bitEncode xs).length ≤ xs.length * (2 * D + 1) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self)
    have hb := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    change (delimit (bitEncode a) ++ bitEncode xs).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private def rowSize (m : ℕ) : ℕ := 8 * m + 5 + 3 * ((m + 1) * (2 * (3 * m + 1) + 1))

private theorem encode_row_bound (m : ℕ) (r : JobRow)
    (hj : (jobId r).size ≤ m) (hC : (completion r).size ≤ m)
    (hc : (cost r).size ≤ m) (ht : (total r).size ≤ m)
    (hTs : (timings r).length ≤ m + 1)
    (hTr : (productTrace r).length ≤ m + 1)
    (hT : ∀ q ∈ timings r, q.1.size ≤ m ∧ q.2.size ≤ m)
    (hR : ∀ q ∈ productTrace r, q.1.size ≤ m ∧ q.2.size ≤ m) :
    (bitEncode r).length ≤ rowSize m := by
  have bound (l : List DigitRow) (hl : l.length ≤ m + 1)
      (hs : ∀ q ∈ l, q.1.size ≤ m ∧ q.2.size ≤ m) :
      (bitEncode l).length ≤ (m + 1) * (2 * (3 * m + 1) + 1) := by
    refine (encode_list_length l (3 * m + 1) (fun q hq => ?_)).trans (Nat.mul_le_mul_right _ hl)
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    obtain ⟨ha, hb⟩ := hs q hq
    omega
  have ha := bound _ hTs hT
  have hb := bound _ hTr hR
  obtain ⟨j, C, c, t, ts, tr⟩ := r
  simp only [jobId, completion, cost, total, timings, productTrace] at hj hC hc ht ha hb
  simp only [encode_pair_length, BinaryNatEncoding.length_bitEncode, rowSize]
  omega

private noncomputable def witnessPolynomial : Polynomial ℕ :=
  let n : Polynomial ℕ := Polynomial.X
  let m := n + 3
  n * (2 * (8 * m + 5 + 3 * ((m + 1) * (2 * (3 * m + 1) + 1))) + 1)

private theorem witnessPolynomial_eval (n : ℕ) :
    witnessPolynomial.eval n = n * (2 * rowSize (n + 3) + 1) := by
  simp [witnessPolynomial, rowSize, Polynomial.eval_add, Polynomial.eval_mul]

private theorem bounded_certificate {x : Bits} {i : UnitJobShopReleaseWeightedInstance}
    (hi : bitDecode x = some i) (h : WellFormed i) (hf : UnitJobShopReleaseWeightedFeasible i) :
    ∃ rs, (bitEncode (α := List JobRow) rs).length ≤ witnessPolynomial.eval x.length ∧
      certificate i rs := by
  obtain ⟨hJobs, hTasks, hK, hRelease⟩ := instance_sizes hi
  let n := x.length
  let m := n + 3
  let B : ℕ := 2 ^ (n + 1)
  have hK' : i.1.2.2 < B := Nat.size_le.mp hK
  have rBound (j : Fin i.1.2.1.length) : (i.2.getD j (0, 0)).1 ≤ B := by
    have hj : j.val < i.2.length := h.2.2.2.2.symm ▸ j.isLt
    rw [List.getD_eq_getElem _ _ hj]
    exact (Nat.size_le.mp (hRelease _ (List.getElem_mem hj))).le
  obtain ⟨τ, hb, hsep, hstep, hrel, hsum⟩ := compress h hf B hK'.le rBound
  refine ⟨certRows h τ, ?_, certRows_correct h τ hsep hstep hrel hsum⟩
  rw [witnessPolynomial_eval]
  refine (encode_list_length _ (rowSize m) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [certRows] using hJobs))
  change ∀ r ∈ certRows h τ, (bitEncode r).length ≤ rowSize m
  intro r hr
  unfold certRows at hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  let C (j : Fin i.1.2.1.length) := τ ⟨j, lastTask h j⟩ + 1
  let f (j : Fin i.1.2.1.length) := (i.2.getD j (0, 0)).2 * C j
  let times := List.ofFn fun k : Fin (i.1.2.1.get j).length =>
    (taskProcessor i.1 ⟨j, k⟩, τ ⟨j, k⟩)
  have mall (a : ℕ) (ha : a ≤ B + n + 1) : a.size ≤ m := by
    apply Nat.size_le.mpr
    have hn : n + 1 < B := Nat.lt_two_pow_self
    change a < 2 ^ (n + 3)
    rw [show n + 3 = (n + 1) + 2 by omega, pow_add]
    change a < B * 4
    omega
  have hC : (C j).size ≤ m :=
    mall _ (Nat.add_le_add_right ((hb _).trans (Nat.add_le_add_left hTasks _)) _)
  have hTot : (∑ k ∈ Finset.range (j.val + 1), nthCost f k) ≤ i.1.2.2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_of_lt j.isLt)) (fun _ _ _ => Nat.zero_le _)) ?_
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [nthCost, f, C] using hsum
  have hc : f j ≤ i.1.2.2 :=
    (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum
  have ht : times.length ≤ m + 1 := by
    have hj : (i.1.2.1.get j).length ≤ Fintype.card (Task i.1) := by
      rw [← Fintype.card_fin (n := (i.1.2.1.get j).length)]
      exact Fintype.card_le_of_injective (fun k => (⟨j, k⟩ : Task i.1))
        (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
    simp only [times, List.length_ofFn]
    omega
  have htr := trace_bounds (i.2.getD j (0, 0)).2 (C j)
  refine encode_row_bound m _
    (mall _ (by
      change j.val ≤ _
      have := j.isLt
      omega))
    hC (mall _ (by change f j ≤ _; omega)) (mall _ (hTot.trans (by omega))) ht
    (htr.1.trans (Nat.add_le_add_right hC 1)) ?_ ?_
  · intro q hq
    change q ∈ times at hq
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq
    have hcl := (h.2.2.1 _ (List.get_mem _ j) _ (List.get_mem _ k)).2.2
    have hB : n + 1 < B := Nat.lt_two_pow_self
    refine ⟨mall _ (hcl.trans (by omega)), mall _ ?_⟩
    exact (hb ⟨j, k⟩).trans ((Nat.add_le_add_left hTasks B).trans (Nat.le_succ _))
  · intro q hq
    obtain ⟨h₁, h₂⟩ := htr.2 q hq
    change q.2 ≤ f j at h₂
    exact ⟨(Nat.size_le_size h₁).trans hC, mall _ (by omega)⟩

private theorem membership : unitJobShopReleaseWeightedDec ∈ Cslib.Complexity.NP := by
  refine ⟨witnessPolynomial, (fun p => check p.1 p.2), polyCheck, ?_⟩
  intro x
  change unitJobShopReleaseWeightedDec x = true ↔
    ∃ w : Bits, w.length ≤ witnessPolynomial.eval x.length ∧ check x w = true
  unfold unitJobShopReleaseWeightedDec
  cases hx : bitDecode (α := UnitJobShopReleaseWeightedInstance) x with
  | none => simp [check, hx]
  | some i =>
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, hl, hc⟩ := bounded_certificate hx hw hf
      exact ⟨bitEncode rs, hl, (check_correct hx (bitDecode_bitEncode rs)).mpr hc⟩
    · rintro ⟨w, _, hw⟩
      cases hw' : bitDecode (α := List JobRow) w with
      | none => simp [check, hw'] at hw
      | some rs => exact certificate_sound ((check_correct hx hw').mp hw)

end Helpers

/-- **J2|p_ij=1;r_j|Σw_jC_j belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem unitJobShopReleaseWeighted_mem_NP :
    unitJobShopReleaseWeightedDec ∈ Cslib.Complexity.NP
    := by
  exact membership

end MetaMathlibExt.Complexity.NPComplete.UnitJobShopReleaseWeighted
