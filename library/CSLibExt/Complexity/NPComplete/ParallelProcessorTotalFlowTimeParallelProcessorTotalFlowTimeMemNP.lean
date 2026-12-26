/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ParallelProcessorTotalFlowTimeDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# Parallel processor total flow time belongs to NP

* `parallelProcessorTotalFlowTime_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ParallelProcessorTotalFlowTime

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.SatVerifier (Sym)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode
  length_normalizeNat_le)
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open TotalCompletionTimeWithReleaseTimes (taskLength releaseTime)

private abbrev Bits := List Bool

-- Start time, processor, completion time, flow time, and remaining total flow time.
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

private abbrev Row.start (a : Row) := a.1
private abbrev Row.proc (a : Row) := a.2.1
private abbrev Row.finish (a : Row) := a.2.2.1
private abbrev Row.flow (a : Row) := a.2.2.2.1
private abbrev Row.total (a : Row) := a.2.2.2.2

private def sentinel : Row := (0, 0, 0, 0, 0)

private def skip : ℕ → Bits → Bits
  | 0 => id
  | n + 1 => afterFrame ∘ skip n

private def fieldAt (n : ℕ) : Bits → Bits := firstFrame ∘ skip n

private theorem polySkip (n : ℕ) : IsPolyTime (skip n) := by
  induction n with
  | zero => exact ⟨Turing.idComputableInPolyTime bitEncode⟩
  | succ n ih => exact ih.comp polyAfterFrame

private theorem polyAt (n : ℕ) : IsPolyTime (fieldAt n) :=
  (polySkip n).comp polyFirstFrame

private theorem natDecoded {s : Bits} {n : ℕ} (h : bitDecode s = some n) :
    decodeNat s = n := Option.some.inj h

private theorem natSize_le {s : Bits} {n : ℕ} (h : bitDecode s = some n) :
    n.size ≤ s.length + 1 := by
  simpa [normalizeNat_eq_encode_decode, natDecoded h] using length_normalizeNat_le s

private theorem rowFields {b : Bits} {a : Row} (h : bitDecode b = some a) :
    decodeNat (fieldAt 0 b) = a.start ∧ decodeNat (fieldAt 1 b) = a.proc ∧
    decodeNat (fieldAt 2 b) = a.finish ∧ decodeNat (fieldAt 3 b) = a.flow ∧
    decodeNat (skip 4 b) = a.total := by
  obtain ⟨h₀, h⟩ := decode_pair_fields h
  obtain ⟨h₁, h⟩ := decode_pair_fields h
  obtain ⟨h₂, h⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h
  exact ⟨natDecoded h₀, natDecoded h₁, natDecoded h₂, natDecoded h₃, natDecoded h₄⟩

-- Selecting both entries in the subset sum verifier checks one binary addition.
private def addCheck (a b c : Bits) : Bool :=
  SSVerify.ssCheck
    (delimit (normalizeNat c) ++ delimit (normalizeNat a) ++ delimit (normalizeNat b))
    [true, true]

private theorem addCheck_eq (a b c : Bits) :
    addCheck a b c = decide (decodeNat a + decodeNat b = decodeNat c) := by
  apply Bool.eq_iff_iff.mpr
  have he : delimit (normalizeNat c) ++ delimit (normalizeNat a) ++ delimit (normalizeNat b) =
      encodeSS [decodeNat a, decodeNat b] (decodeNat c) := by
    simp [normalizeNat_eq_encode_decode, encodeSS, List.append_assoc]
  rw [addCheck, he, SSVerify.ssCheck_encode]
  simp [SSVerify.pick]

private abbrev sumMachine : Cslib.Complexity.Host.Comp where
  K := SSVerify.K
  Γ := fun _ => Sym
  finΓ := fun _ => inferInstance
  L := SSVerify.Lab
  prog := SSVerify.prog
  ks := [.X, .W, .T, .A, .B, .P, .Q]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

private theorem polySumCheck :
    IsPolyTime (fun q : Bits × Bits => SSVerify.ssCheck q.1 q.2) := by
  refine Cslib.Complexity.Host.isPolyTime_verifier (c := sumMachine) (cX := .X) (cW := .W)
    (gX := Sym.bit) (gW := Sym.bit) (start := SSVerify.start)
    (yes := .yes) (no := .no) SSVerify.ssCheck (Polynomial.C 16 * (Polynomial.X + 1) ^ 3)
    (by decide) (by decide) rfl rfl ?_
  intro x w
  obtain ⟨v, S, h⟩ := SSVerify.run x w false
    (Function.update (Function.update (fun _ => []) .X (x.map Sym.bit)) .W (w.map Sym.bit))
    (by simp) (by simp) (fun k hX hW => by simp [hX, hW])
  exact ⟨v, S, h.mono (le_of_eq (by simp))⟩

private theorem polyAddCheck {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) : IsPolyTime (fun s => addCheck (a s) (b s) (c s)) := by
  have frame {f : Bits → Bits} (hf : IsPolyTime f) :
      IsPolyTime (fun s => delimit (normalizeNat (f s))) :=
    (hf.comp isPolyTime_normalizeNat).comp polyDelimit
  exact (polyPair (polyAppend (polyAppend (frame hc) (frame ha)) (frame hb))
    (polyConst [true, true])).comp polySumCheck

private theorem polyNatLe {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => decide (decodeNat (a s) ≤ decodeNat (b s))) := by
  convert polyNotB (polyNatLt hb ha) using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp

private def localCheck (m job row : Bits) : Bool :=
  let l := firstFrame job
  let r := afterFrame job
  let s := fieldAt 0 row
  let p := fieldAt 1 row
  let e := fieldAt 2 row
  let f := fieldAt 3 row
  decide (0 < decodeNat l) && decide (0 < decodeNat r) &&
    decide (decodeNat p < decodeNat m) && decide (decodeNat r ≤ decodeNat s) &&
    addCheck s l e && addCheck r f e

private theorem polyLocalCheck :
    IsPolyTime (fun s => localCheck (firstFrame s) (fieldAt 1 s) (skip 2 s)) := by
  have hl := (polyAt 1).comp polyFirstFrame
  have hr := (polyAt 1).comp polyAfterFrame
  have hs := (polySkip 2).comp (polyAt 0)
  have hp := (polySkip 2).comp (polyAt 1)
  have he := (polySkip 2).comp (polyAt 2)
  have hf := (polySkip 2).comp (polyAt 3)
  have hz := polyConst ([] : Bits)
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and
        (IsPolyTime.combine Bool.and
          (IsPolyTime.combine Bool.and (polyNatLt hz hl) (polyNatLt hz hr))
          (polyNatLt hp polyFirstFrame))
        (polyNatLe hr hs))
      (polyAddCheck hs hl he))
    (polyAddCheck hr hf he)

private def pairCheck (a b : Bits) : Bool :=
  decide (decodeNat (skip 4 a) = decodeNat (skip 4 b)) ||
    !decide (decodeNat (fieldAt 1 a) = decodeNat (fieldAt 1 b)) ||
    decide (decodeNat (fieldAt 2 a) ≤ decodeNat (fieldAt 0 b)) ||
    decide (decodeNat (fieldAt 2 b) ≤ decodeNat (fieldAt 0 a))

private theorem polyPairCheck :
    IsPolyTime (fun s => pairCheck (firstFrame s) (afterFrame s)) :=
  IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.or
      (IsPolyTime.combine Bool.or
        (polyNatEq (polyFirstFrame.comp (polySkip 4)) (polyAfterFrame.comp (polySkip 4)))
        (polyNotB (polyNatEq (polyFirstFrame.comp (polyAt 1)) (polyAfterFrame.comp (polyAt 1)))))
      (polyNatLe (polyFirstFrame.comp (polyAt 2)) (polyAfterFrame.comp (polyAt 0))))
    (polyNatLe (polyAfterFrame.comp (polyAt 2)) (polyFirstFrame.comp (polyAt 0)))

private def stepCheck (_ a b : Bits) : Bool :=
  decide (decodeNat (fieldAt 3 a) = 0) ||
    addCheck (fieldAt 3 a) (skip 4 b) (skip 4 a)

private theorem polyStepCheck :
    IsPolyTime (fun s => stepCheck (firstFrame s) (fieldAt 1 s) (skip 2 s)) :=
  IsPolyTime.combine Bool.or
    (polyNatEq ((polyAt 1).comp (polyAt 3)) (polyConst []))
    (polyAddCheck ((polyAt 1).comp (polyAt 3)) ((polySkip 2).comp (polySkip 4))
      ((polyAt 1).comp (polySkip 4)))

private def sentinelFrame : Bits := bitEncode [sentinel]

private def check (x w : Bits) : Bool :=
  let jobs := firstFrame x
  let m := fieldAt 1 x
  let k := skip 2 x
  (bitDecode (α := ParallelProcessorTotalFlowTimeInstance) x).isSome &&
    (bitDecode (α := List Row) w).isSome &&
    decide (0 < decodeNat m) && decide (0 < decodeNat k) &&
    all2 localCheck m jobs w &&
    all2 stepCheck [] (sentinelFrame ++ w) (w ++ sentinelFrame) &&
    (decide (decodeNat (skip 4 (firstFrame w)) ≤ decodeNat k) &&
      allF (fun rows row => allF pairCheck row rows) w w)

private theorem polyCheckRaw : IsPolyTime (fun s => check (firstFrame s) (afterFrame s)) := by
  have hn := polyDecodable_nat
  have hj := polyDecodable_prod hn hn
  have hi := polyDecodable_prod (polyDecodable_list hj) hj
  have hw := polyDecodable_list
    (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hj)))
  have hm := polyFirstFrame.comp (polyAt 1)
  have hk := polyFirstFrame.comp (polySkip 2)
  have hz := polyConst ([] : Bits)
  have hlocal := polyAll2 (P := localCheck) polyLocalCheck hm
    (polyFirstFrame.comp polyFirstFrame) polyAfterFrame
  have hstep := polyAll2 (P := stepCheck) polyStepCheck hz
    (polyAppend (polyConst sentinelFrame) polyAfterFrame)
    (polyAppend polyAfterFrame (polyConst sentinelFrame))
  have hbound := polyNatLe ((polyAfterFrame.comp polyFirstFrame).comp (polySkip 4)) hk
  have hpairs := polyAllF (P := fun rows row => allF pairCheck row rows)
    (polyAllF (P := pairCheck) polyPairCheck polyAfterFrame polyFirstFrame)
    polyAfterFrame polyAfterFrame
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and
        (IsPolyTime.combine Bool.and
          (IsPolyTime.combine Bool.and
            (IsPolyTime.combine Bool.and (hi _ polyFirstFrame) (hw _ polyAfterFrame))
            (polyNatLt hz hm))
          (polyNatLt hz hk))
        hlocal)
      hstep)
    (IsPolyTime.combine Bool.and hbound hpairs)

private theorem polyVerifier : IsPolyTime (fun q : Bits × Bits => check q.1 q.2) := by
  have hUnframe : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  let f := fun s => check (unframeBits (firstFrame s)) (unframeBits (afterFrame s))
  have hf : IsPolyTime f := by
    have h := (polyPack (polyFirstFrame.comp hUnframe) (polyAfterFrame.comp hUnframe)).comp
      polyCheckRaw
    simpa [f, Function.comp_def] using h
  refine polyFromRaw hf ?_
  rintro ⟨x, w⟩
  change check (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
    (unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = check x w
  simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode]


private def localOK (m : ℕ) (job : ℕ × ℕ) (a : Row) : Prop :=
  0 < job.1 ∧ 0 < job.2 ∧ a.proc < m ∧ job.2 ≤ a.start ∧
    a.start + job.1 = a.finish ∧ job.2 + a.flow = a.finish

private instance (m : ℕ) (job : ℕ × ℕ) (a : Row) : Decidable (localOK m job a) := by
  unfold localOK
  infer_instance

private theorem localCheck_spec {m : Bits} {job row : Bits} {j : ℕ × ℕ} {a : Row}
    (hj : bitDecode job = some j) (ha : bitDecode row = some a) :
    localCheck m job row = decide (localOK (decodeNat m) j a) := by
  obtain ⟨hl, hr⟩ := decode_pair_fields hj
  obtain ⟨hs, hp, he, hf, _⟩ := rowFields ha
  apply Bool.eq_iff_iff.mpr
  simp [localCheck, localOK, natDecoded hl, natDecoded hr, hs, hp, he, hf, addCheck_eq, and_assoc]

private def pairOK (a b : Row) : Prop :=
  a.total = b.total ∨ a.proc ≠ b.proc ∨ a.finish ≤ b.start ∨ b.finish ≤ a.start

private instance (a b : Row) : Decidable (pairOK a b) := by
  unfold pairOK
  infer_instance

private theorem pairCheck_spec {a b : Bits} {ra rb : Row}
    (ha : bitDecode a = some ra) (hb : bitDecode b = some rb) :
    pairCheck a b = decide (pairOK ra rb) := by
  obtain ⟨as, ap, ae, _, atot⟩ := rowFields ha
  obtain ⟨bs, bp, be, _, btot⟩ := rowFields hb
  apply Bool.eq_iff_iff.mpr
  simp [pairCheck, pairOK, as, ap, ae, atot, bs, bp, be, btot, or_assoc]

private def stepOK (a b : Row) : Prop :=
  a.flow = 0 ∨ a.flow + b.total = a.total

private instance (a b : Row) : Decidable (stepOK a b) := by
  unfold stepOK
  infer_instance

private theorem stepCheck_spec (c : Bits) {a b : Bits} {ra rb : Row}
    (ha : bitDecode a = some ra) (hb : bitDecode b = some rb) :
    stepCheck c a b = decide (stepOK ra rb) := by
  obtain ⟨_, _, _, af, atot⟩ := rowFields ha
  obtain ⟨_, _, _, _, btot⟩ := rowFields hb
  apply Bool.eq_iff_iff.mpr
  simp [stepCheck, stepOK, af, atot, btot, addCheck_eq]

private theorem decodeList_parts {α : Type} [BitstringEncoding α] {x : Bits} {as : List α}
    (h : bitDecode x = some as) :
    (x = [] ∧ as = []) ∨ ∃ p r a tail, x = delimit p ++ r ∧ as = a :: tail ∧
      bitDecode p = some a ∧ bitDecode r = some tail := by
  cases x with
  | nil =>
    have he : ([] : List α) = as := Option.some.inj h
    exact Or.inl ⟨rfl, he.symm⟩
  | cons b x =>
    cases hu : undelimit (b :: x) with
    | none => rw [decode_list_none_of_undelimit_none (by simp) hu] at h; cases h
    | some pr =>
      obtain ⟨p, r⟩ := pr
      have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
      rw [he, decode_list_delimit] at h
      cases hp : bitDecode (α := α) p with
      | none => simp [hp] at h
      | some a =>
        cases hr : bitDecode (α := List α) r with
        | none => simp [hp, hr] at h
        | some tail =>
          have ha : a :: tail = as := by simpa [hp, hr] using h
          exact Or.inr ⟨p, r, a, tail, he, ha.symm, hp, hr⟩

private theorem decodeAppend {α : Type} [BitstringEncoding α] {x y : Bits}
    {a b : List α} (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (x ++ y) = some (a ++ b) := by
  induction a generalizing x with
  | nil =>
    rcases decodeList_parts hx with ⟨rfl, _⟩ | ⟨_, _, _, _, _, h, _, _⟩
    · simpa using hy
    · cases h
  | cons v a ih =>
    rcases decodeList_parts hx with ⟨_, h⟩ | ⟨p, r, v', a', rfl, h, hp, hr⟩
    · cases h
    · cases h
      rw [List.append_assoc, decode_list_delimit, hp, ih hr]
      rfl

private def headTotal (w : List Row) : ℕ := (w.headD sentinel).total

private theorem headTotal_decode {w : Bits} {rows : List Row}
    (h : bitDecode w = some rows) : decodeNat (skip 4 (firstFrame w)) = headTotal rows := by
  rcases decodeList_parts h with ⟨rfl, rfl⟩ | ⟨p, r, a, tail, rfl, rfl, hp, _⟩
  · rfl
  · rw [firstFrame_delimit]
    exact (rowFields hp).2.2.2.2

private def steps (a : Row) (rows : List Row) : Bool :=
  ((a :: rows).zip (rows ++ [sentinel])).all fun p => decide (stepOK p.1 p.2)

private theorem steps_cons (a b : Row) (rows : List Row) :
    steps a (b :: rows) = (decide (stepOK a b) && steps b rows) := rfl

private theorem steps_head (rows : List Row) (a : Row) (h : steps a rows = true) :
    stepOK a (rows.headD sentinel) := by
  cases rows with
  | nil => simpa [steps] using h
  | cons b rows =>
    rw [steps_cons, Bool.and_eq_true] at h
    exact of_decide_eq_true h.1

private theorem steps_sound (a : Row) (rows : List Row)
    (h : steps a rows = true) (hpos : ∀ b ∈ rows, 0 < b.flow) :
    headTotal rows = (rows.map Row.flow).sum ∧
    rows.Pairwise (fun b c => c.total < b.total) ∧
    ∀ b ∈ rows, b.total ≤ headTotal rows := by
  induction rows generalizing a with
  | nil => simp [headTotal, sentinel]
  | cons b rows ih =>
    rw [steps_cons, Bool.and_eq_true] at h
    have htail := h.2
    have hb := hpos b (by simp)
    have he : b.flow + headTotal rows = b.total :=
      (steps_head rows b htail).resolve_left (Nat.ne_of_gt hb)
    obtain ⟨hs, hp, hm⟩ := ih b htail (fun c hc => hpos c (List.mem_cons_of_mem _ hc))
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun c hc => ?_, hp⟩, ?_⟩
    · change b.total = ((b :: rows).map Row.flow).sum
      simpa only [List.map_cons, List.sum_cons, ← hs] using he.symm
    · have := hm c hc
      omega
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact le_rfl
      · change c.total ≤ b.total
        have := hm c hc
        omega

private theorem allZip_iff {α β : Type} {a : List α} {b : List β}
    (hlen : a.length = b.length) (P : α → β → Bool) :
    ((a.zip b).all fun p => P p.1 p.2) = true ↔
      ∀ t : Fin a.length, P (a.get t) (b.get (t.cast hlen)) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h t
    have ht : t.val < (a.zip b).length := by simpa [hlen] using (t.isLt : t.val < a.length)
    have hm := h _ (List.getElem_mem (l := a.zip b) ht)
    simpa [List.getElem_zip, List.get_eq_getElem] using hm
  · intro h p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hp
    have ha : t < a.length := by simpa [hlen] using ht
    simpa [List.getElem_zip, List.get_eq_getElem] using h ⟨t, ha⟩

private def verified (i : ParallelProcessorTotalFlowTimeInstance) (rows : List Row) : Prop :=
  0 < i.2.1 ∧ 0 < i.2.2 ∧
    (∃ hlen : i.1.length = rows.length,
      ∀ t : Fin i.1.length, localOK i.2.1 (i.1.get t) (rows.get (t.cast hlen))) ∧
    steps sentinel rows = true ∧ headTotal rows ≤ i.2.2 ∧
    (∀ a ∈ rows, ∀ b ∈ rows, pairOK a b)

private theorem check_spec {x w : Bits} {i : ParallelProcessorTotalFlowTimeInstance}
    {rows : List Row} (hi : bitDecode x = some i) (hw : bitDecode w = some rows) :
    check x w = true ↔ verified i rows := by
  obtain ⟨hj, hmk⟩ := decode_pair_fields (show bitDecode x = some (i.1, i.2) from hi)
  obtain ⟨hm, hk⟩ := decode_pair_fields (show bitDecode (afterFrame x) =
    some (i.2.1, i.2.2) from hmk)
  have hlocal := all2_decode (c := fieldAt 1 x) hj hw
    (fun _ _ _ _ hj' hw' => localCheck_spec hj' hw')
  have hs : bitDecode sentinelFrame = some [sentinel] := bitDecode_bitEncode _
  have hsteps := all2_decode (P := stepCheck) (c := [])
    (decodeAppend hs hw) (decodeAppend hw hs)
    (fun _ _ _ _ ha hb => stepCheck_spec [] ha hb)
  have hpairs := allF_decode (P := fun rs a => allF pairCheck a rs) (c := w) hw
    (fun _ _ ha => allF_decode (P := pairCheck) hw (fun _ _ hb => pairCheck_spec ha hb))
  rw [check]
  dsimp only
  rw [hi, hw, hlocal, hsteps, hpairs, headTotal_decode hw]
  have hm' : decodeNat (fieldAt 1 x) = i.2.1 := natDecoded hm
  have hk' : decodeNat (skip 2 x) = i.2.2 := natDecoded hk
  rw [hm', hk']
  simp only [Option.isSome_some, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
    List.singleton_append, List.length_cons, List.length_append, List.length_nil, true_and,
    List.all_eq_true]
  have hstep : (∀ p ∈ ((sentinel :: rows).zip (rows ++ [sentinel])), stepOK p.1 p.2) ↔
      steps sentinel rows = true := by simp [steps, List.all_eq_true]
  rw [hstep]
  have hloc : (i.1.length = rows.length ∧
      ∀ p ∈ i.1.zip rows, localOK i.2.1 p.1 p.2) ↔
      (∃ hlen : i.1.length = rows.length,
        ∀ t : Fin i.1.length, localOK i.2.1 (i.1.get t) (rows.get (t.cast hlen))) := by
    constructor
    · rintro ⟨hlen, h⟩
      have hz : ((i.1.zip rows).all fun p => decide (localOK i.2.1 p.1 p.2)) = true := by
        simpa [List.all_eq_true] using h
      have hz' := (allZip_iff hlen (fun a b => decide (localOK i.2.1 a b))).mp hz
      exact ⟨hlen, fun t => of_decide_eq_true (hz' t)⟩
    · rintro ⟨hlen, h⟩
      have hz := (allZip_iff hlen (fun a b => decide (localOK i.2.1 a b))).mpr
        (fun t => decide_eq_true (h t))
      exact ⟨hlen, by simpa [List.all_eq_true] using hz⟩
  rw [hloc]
  simp only [verified, and_assoc]

private theorem feasible_of_verified {i : ParallelProcessorTotalFlowTimeInstance}
    {rows : List Row} (h : verified i rows) :
    WellFormed i ∧ ParallelProcessorTotalFlowTimeFeasible i := by
  obtain ⟨hm, hk, ⟨hlen, hlocal⟩, hsteps, hbound, hpairs⟩ := h
  let row (t : Fin i.1.length) : Row := rows.get (t.cast hlen)
  have hl (t : Fin i.1.length) : localOK i.2.1 (i.1.get t) (row t) := hlocal t
  have hmem (t : Fin i.1.length) : row t ∈ rows := List.get_mem _ _
  have hex (a : Row) (ha : a ∈ rows) : ∃ t, row t = a := by
    obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨t, hlen ▸ ht⟩, he⟩
  have hpos (a : Row) (ha : a ∈ rows) : 0 < a.flow := by
    obtain ⟨t, rfl⟩ := hex a ha
    obtain ⟨hl, _, _, hr, he, hf⟩ := hl t
    omega
  obtain ⟨hsum, hord, _⟩ := steps_sound sentinel rows hsteps hpos
  have hdistinct {t u : Fin i.1.length} (hne : t ≠ u) : (row t).total ≠ (row u).total := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ne_of_gt (List.pairwise_iff_get.mp hord (t.cast hlen) (u.cast hlen) hlt)
    · exact ne_of_lt (List.pairwise_iff_get.mp hord (u.cast hlen) (t.cast hlen) hlt)
  refine ⟨⟨?_, hm, hk⟩, fun t => (row t).start, fun t => ⟨(row t).proc, (hl t).2.2.1⟩,
    ?_, fun t => (hl t).2.2.2.1, ?_⟩
  · intro j hj
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hj
    exact ⟨(hl ⟨t, ht⟩).1, (hl ⟨t, ht⟩).2.1⟩
  · intro t u hne heq
    have hp := hpairs _ (hmem t) _ (hmem u)
    have hproc : (row t).proc = (row u).proc := congrArg Fin.val heq
    have hover := ((hp.resolve_left (hdistinct hne)).resolve_left (not_not_intro hproc))
    simpa only [taskLength, ← (hl t).2.2.2.2.1, ← (hl u).2.2.2.2.1] using hover
  · have hflow (t : Fin i.1.length) :
        (row t).start + taskLength (tasks i) t - releaseTime (tasks i) t = (row t).flow := by
      obtain ⟨_, _, _, _, he, hf⟩ := hl t
      change (row t).start + (i.1.get t).1 - (i.1.get t).2 = _
      omega
    simp only [hflow]
    have hlist : List.ofFn (fun t => (row t).flow) = rows.map Row.flow := by
      apply List.ext_getElem
      · simpa using hlen
      · intro n hn hn'
        simp [row, List.getElem_ofFn, List.get_eq_getElem]
    rw [← List.sum_ofFn, hlist, ← hsum]
    exact hbound


private def core (a : Row) : ℕ × ℕ × ℕ × ℕ :=
  (a.start, a.proc, a.finish, a.flow)

private def annotate : List (ℕ × ℕ × ℕ × ℕ) → List Row
  | [] => []
  | (s, p, e, f) :: as =>
    let tail := annotate as
    (s, p, e, f, f + headTotal tail) :: tail

private theorem annotate_core (as : List (ℕ × ℕ × ℕ × ℕ)) :
    (annotate as).map core = as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨s, p, e, f⟩ := a
    simp [annotate, core, ih]

private theorem steps_annotate (as : List (ℕ × ℕ × ℕ × ℕ)) (prev : Row)
    (hp : stepOK prev ((annotate as).headD sentinel)) : steps prev (annotate as) = true := by
  induction as generalizing prev with
  | nil => simpa [annotate, steps] using hp
  | cons a as ih =>
    obtain ⟨s, p, e, f⟩ := a
    simp only [annotate, List.headD_cons] at hp ⊢
    rw [steps_cons, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hp, ih _ (Or.inr rfl)⟩

private theorem row_length (a : Row) (n : ℕ)
    (hs : a.start.size ≤ n) (hp : a.proc.size ≤ n) (he : a.finish.size ≤ n)
    (hf : a.flow.size ≤ n) (ht : a.total.size ≤ n) :
    (delimit (bitEncode a)).length ≤ 18 * n + 9 := by
  obtain ⟨s, p, e, f, t⟩ := a
  change (delimit (delimit (bitEncode s) ++ (delimit (bitEncode p) ++
    (delimit (bitEncode e) ++ (delimit (bitEncode f) ++ bitEncode t))))).length ≤ _
  simp only [length_delimit, List.length_append, BinaryNatEncoding.length_bitEncode]
  change s.size ≤ n at hs
  change p.size ≤ n at hp
  change e.size ≤ n at he
  change f.size ≤ n at hf
  change t.size ≤ n at ht
  omega

private theorem list_length_bound {α : Type} [BitstringEncoding α] (as : List α) (n : ℕ)
    (h : ∀ a ∈ as, (delimit (bitEncode a)).length ≤ n) :
    (bitEncode as).length ≤ as.length * n := by
  induction as with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ _
    rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [Nat.add_comm (as.length * n) n]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem input_bounds {x : Bits} {i : ParallelProcessorTotalFlowTimeInstance}
    (hi : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.1.size ≤ x.length + 1 ∧ i.2.2.size ≤ x.length + 1 ∧
    ∀ j ∈ i.1, j.2.size ≤ x.length + 1 := by
  obtain ⟨j, mk, he, hj, hmk⟩ := decoded_pair_parts (show bitDecode x = some (i.1, i.2) from hi)
  obtain ⟨m, k, he', hm, hk⟩ :=
    decoded_pair_parts (show bitDecode mk = some (i.2.1, i.2.2) from hmk)
  have hjlen := decoded_list_length_le hj
  have hmlen := natSize_le hm
  have hklen := natSize_le hk
  have h₁ := congrArg List.length he
  have h₂ := congrArg List.length he'
  simp only [List.length_append, length_delimit] at h₁ h₂
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro job hjob
  have hb := sum_le_of_decode (fun j : ℕ × ℕ => j.2.size - 1) (fun b a ha => by
    obtain ⟨p, r, he, _, hr⟩ := decoded_pair_parts
      (show bitDecode b = some (a.1, a.2) from ha)
    have hsize := natSize_le hr
    rw [he, List.length_append]
    omega) hj
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun j : ℕ × ℕ => j.2.size - 1) hjob)
  omega

private theorem certificate {x : Bits} {i : ParallelProcessorTotalFlowTimeInstance}
    (hi : bitDecode x = some i) (hw : WellFormed i)
    (hf : ParallelProcessorTotalFlowTimeFeasible i) :
    ∃ rows : List Row, verified i rows ∧
      (bitEncode rows).length ≤ x.length * (18 * (x.length + 2) + 9) := by
  obtain ⟨σ, proc, hover, hrel, hsum⟩ := hf
  let finish (t : Fin i.1.length) := σ t + taskLength (tasks i) t
  let flow (t : Fin i.1.length) := finish t - releaseTime (tasks i) t
  let as := List.ofFn fun t => (σ t, (proc t).val, finish t, flow t)
  let rows := annotate as
  have hcore : rows.map core = as := annotate_core _
  have hlen : i.1.length = rows.length := by
    simpa only [List.length_map, as, List.length_ofFn] using (congrArg List.length hcore).symm
  let row (t : Fin i.1.length) := rows.get (t.cast hlen)
  have hrow (t : Fin i.1.length) : core (row t) = (σ t, (proc t).val, finish t, flow t) := by
    have ht : t.val < (rows.map core).length := by simp [← hlen]
    have h := congrArg (fun l : List (ℕ × ℕ × ℕ × ℕ) => l[t.val]?) hcore
    have ht' : t.val < as.length := by simp [as]
    have hget := List.getElem?_eq_getElem ht
    have hget' := List.getElem?_eq_getElem ht'
    change (rows.map core)[t.val]? = as[t.val]? at h
    rw [hget, hget', Option.some.injEq] at h
    simpa [as, row, List.get_eq_getElem] using h
  have hex (a : Row) (ha : a ∈ rows) : ∃ t, row t = a := by
    obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨t, hlen ▸ ht⟩, he⟩
  have hs (t : Fin i.1.length) : (row t).start = σ t := congrArg Prod.fst (hrow t)
  have hp (t : Fin i.1.length) : (row t).proc = (proc t).val :=
    congrArg (fun a => a.2.1) (hrow t)
  have he (t : Fin i.1.length) : (row t).finish = finish t :=
    congrArg (fun a => a.2.2.1) (hrow t)
  have hf (t : Fin i.1.length) : (row t).flow = flow t :=
    congrArg (fun a => a.2.2.2) (hrow t)
  have hl (t : Fin i.1.length) : 0 < taskLength (tasks i) t :=
    (hw.1 _ (List.get_mem _ _)).1
  have hpos (a : Row) (ha : a ∈ rows) : 0 < a.flow := by
    obtain ⟨t, rfl⟩ := hex a ha
    rw [hf]
    have h₁ := hrel t
    have h₂ := hl t
    dsimp [flow, finish]
    omega
  have hsteps : steps sentinel rows = true := steps_annotate _ _ (Or.inl rfl)
  obtain ⟨ht, _, htot⟩ := steps_sound sentinel rows hsteps hpos
  have hsum' : (rows.map Row.flow).sum ≤ i.2.2 := by
    have h : rows.map Row.flow = List.ofFn flow := by
      have hm := congrArg (List.map fun a : ℕ × ℕ × ℕ × ℕ => a.2.2.2) hcore
      simpa [List.map_map, core, Function.comp_def, as] using hm
    rw [h, List.sum_ofFn]
    exact hsum
  have hbound : headTotal rows ≤ i.2.2 := ht.trans_le hsum'
  refine ⟨rows, ⟨hw.2.1, hw.2.2, ⟨hlen, ?_⟩, hsteps, hbound, ?_⟩, ?_⟩
  · intro t
    change localOK _ _ (row t)
    have hj := hw.1 _ (List.get_mem i.1 t)
    refine ⟨hj.1, hj.2, by rw [hp]; exact (proc t).isLt, ?_, ?_, ?_⟩
    · simpa only [hs, releaseTime] using hrel t
    · rw [hs, he]
      rfl
    · rw [hf, he]
      have h₁ := hrel t
      change releaseTime (tasks i) t + flow t = finish t
      dsimp [flow, finish]
      omega
  · intro a ha b hb
    obtain ⟨t, rfl⟩ := hex a ha
    obtain ⟨u, rfl⟩ := hex b hb
    by_cases htu : t = u
    · exact Or.inl (htu ▸ rfl)
    · by_cases hpu : proc t = proc u
      · refine Or.inr (Or.inr ?_)
        rw [hs, hs, he, he]
        exact hover t u htu hpu
      · exact Or.inr (Or.inl (by rw [hp, hp]; exact fun h => hpu (Fin.ext h)))
  · obtain ⟨hn, hm, hk, hr⟩ := input_bounds hi
    let n := x.length + 2
    refine (list_length_bound rows (18 * n + 9) ?_).trans (Nat.mul_le_mul_right _ (hlen ▸ hn))
    intro a ha
    obtain ⟨t, rfl⟩ := hex a ha
    have hflow : flow t ≤ i.2.2 := (Finset.single_le_sum (f := flow)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans hsum
    have hfinish : finish t = releaseTime (tasks i) t + flow t := by
      have := hrel t
      dsimp [finish, flow]
      omega
    have hpowK : i.2.2 < 2 ^ (x.length + 1) := Nat.size_le.mp hk
    have hpowR : releaseTime (tasks i) t < 2 ^ (x.length + 1) :=
      Nat.size_le.mp (hr _ (List.get_mem i.1 t))
    have hpowE : finish t < 2 ^ n := by
      rw [hfinish, show n = (x.length + 1) + 1 from rfl, pow_succ]
      omega
    refine row_length _ n ?_ ?_ ?_ ?_ ?_
    · rw [hs]
      apply Nat.size_le.mpr
      exact (Nat.le_add_right _ _).trans_lt hpowE
    · rw [hp]
      exact ((Nat.size_le_size (Nat.le_of_lt (proc t).isLt)).trans hm).trans (by omega)
    · rw [he]
      exact Nat.size_le.mpr hpowE
    · rw [hf]
      exact ((Nat.size_le_size hflow).trans hk).trans (by omega)
    · exact ((Nat.size_le_size ((htot _ ha).trans hbound)).trans hk).trans (by omega)

private theorem membership :
    parallelProcessorTotalFlowTimeDec ∈ NP := by
  refine ⟨Polynomial.X * (Polynomial.C 18 * (Polynomial.X + Polynomial.C 2) +
    Polynomial.C 9), _, polyVerifier, ?_⟩
  intro x
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  cases hi : bitDecode (α := ParallelProcessorTotalFlowTimeInstance) x with
  | none => simp [parallelProcessorTotalFlowTimeDec, check, hi]
  | some i =>
    simp only [parallelProcessorTotalFlowTimeDec, hi, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rows, hv, hb⟩ := certificate hi hw hf
      exact ⟨bitEncode rows, hb, (check_spec hi (bitDecode_bitEncode rows)).mpr hv⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [check, hi, hw] at hv
      | some rows => exact feasible_of_verified ((check_spec hi hw).mp hv)

end Helpers

/-- **PARALLEL PROCESSOR TOTAL FLOW TIME belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem parallelProcessorTotalFlowTime_mem_NP :
    parallelProcessorTotalFlowTimeDec ∈ Cslib.Complexity.NP :=
  membership

end MetaMathlibExt.Complexity.NPComplete.ParallelProcessorTotalFlowTime
