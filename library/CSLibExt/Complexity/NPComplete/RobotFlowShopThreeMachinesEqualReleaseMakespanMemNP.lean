/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn

/-!
# NP membership for the three-machine robot flow shop with release dates

A certificate has one frame per job in input order. Each contains a strictly increasing job
label and the start and end of each of five steps. Checking the endpoints only needs binary
addition tests and comparisons, not a loop over the time horizon. The labels let the all-pairs
check skip a job against itself without confusing duplicate jobs. Its cross-transport test
uses all ordered pairs, including the diagonal. Empty transports occupy no time.

The parser for witness fields is total: it is the extracted numbers that must meet the checks.
For completeness we use the job indices and canonical binary encodings of endpoints, all of
which are at most the makespan bound. The input itself must pass the full instance decoder.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Instance := RobotFlowShopThreeMachinesEqualReleaseMakespanInstance
private abbrev Span := ℕ × ℕ

private structure Visits where
  label : ℕ
  a : Span
  b : Span
  c : Span
  e : Span
  f : Span

private def spanOf (x : Bits) : Span := (decodeNat (firstFrame x), decodeNat (afterFrame x))

private def readVisits (x : Bits) : Visits :=
  let y := afterFrame x
  let z := afterFrame y
  let u := afterFrame z
  let v := afterFrame u
  ⟨decodeNat (firstFrame x), spanOf (firstFrame y), spanOf (firstFrame z),
    spanOf (firstFrame u), spanOf (firstFrame v), spanOf (afterFrame v)⟩

private def encodeVisits (r : Visits) : Bits :=
  delimit (encodeNat r.label) ++ (delimit (bitEncode r.a) ++ (delimit (bitEncode r.b) ++
    (delimit (bitEncode r.c) ++ (delimit (bitEncode r.e) ++ bitEncode r.f))))

private theorem read_encode (r : Visits) : readVisits (encodeVisits r) = r := by
  have h (t : Span) : spanOf (bitEncode t) = t := by
    change spanOf (delimit (encodeNat t.1) ++ encodeNat t.2) = t
    simp [spanOf]
  simp [readVisits, encodeVisits, h]

private def fits (pk : Span) (j : ℕ × ℕ × ℕ) (r : Visits) : Bool :=
  decide (j.2.2 ≤ r.a.1) && decide (r.a.1 + pk.1 = r.a.2) && decide (r.a.2 ≤ r.b.1) &&
    decide (r.b.1 + j.1 = r.b.2) && decide (r.b.2 ≤ r.c.1) &&
    decide (r.c.1 + pk.1 = r.c.2) && decide (r.c.2 ≤ r.e.1) &&
    decide (r.e.1 + j.2.1 = r.e.2) && decide (r.e.2 ≤ r.f.1) &&
    decide (r.f.1 + pk.1 = r.f.2) && decide (r.f.2 ≤ pk.2)

private def apart (u v : Span) : Bool :=
  decide (u.2 ≤ u.1) || decide (v.2 ≤ v.1) || decide (u.2 ≤ v.1) || decide (v.2 ≤ u.1)

private theorem apart_iff (u v : Span) : apart u v = true ↔
    Disjoint (Finset.Ico u.1 u.2) (Finset.Ico v.1 v.2) := by
  simp only [apart, Bool.or_eq_true, decide_eq_true_eq, Finset.disjoint_left, Finset.mem_Ico]
  constructor
  · intro h x hx hy
    omega
  · intro h
    by_contra! hn
    exact h (a := max u.1 v.1) (by omega) (by omega)

private def compatible (r s : Visits) : Bool :=
  apart r.b s.e && (decide (r.label = s.label) ||
    (apart r.a s.a && apart r.b s.b && apart r.c s.c && apart r.e s.e && apart r.f s.f))

private def jobOf (j : Bits) : ℕ × ℕ × ℕ := (decodeNat (firstFrame j), spanOf (afterFrame j))

private def localTest (pk j r : Bits) : Bool :=
  !r.isEmpty && fits (spanOf pk) (jobOf j) (readVisits r)

private def increasing (_ctx r s : Bits) : Bool :=
  r.isEmpty || s.isEmpty || decide ((readVisits r).label < (readVisits s).label)

private def compareRows (r s : Bits) : Bool := compatible (readVisits r) (readVisits s)

private def check (x w : Bits) : Bool :=
  !(firstFrame x).isEmpty && !(firstFrame (afterFrame x)).isEmpty &&
    all2 localTest (afterFrame x) (firstFrame x) w &&
    all2 increasing [] (delimit [] ++ w) (w ++ delimit []) &&
    allF (fun ws r => allF compareRows r ws) w w

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome && check q.1 q.2

/-! ### Polynomial time -/

open Cslib.Complexity.Karp Cslib.Complexity.FramedCNF in
private theorem polyEndpoint {a d b : Bits → Bits} (ha : IsPolyTime a) (hd : IsPolyTime d)
    (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (d s) = decodeNat (b s)) := by
  -- Ask SUBSET-SUM to check exactly the two summands, both selected.
  have canon {u : Bits → Bits} (hu : IsPolyTime u) :
      IsPolyTime fun s => encodeNat (decodeNat (u s)) := by
    simpa only [Function.comp_def, normalizeNat_eq_encode_decode] using
      hu.comp NormalizeMachine.isPolyTime_normalizeNat
  have input : IsPolyTime fun s =>
      encodeSS [decodeNat (a s), decodeNat (d s)] (decodeNat (b s)) := by
    simpa only [encodeSS, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Function.comp_def] using
      polyPack (canon hb) (polyPack (canon ha) ((canon hd).comp polyDelimit))
  convert (polyPair input (polyConst [true, true])).comp isPolyTime_ssCheck using 2 with s
  rw [Bool.eq_iff_iff]
  simp [SSVerify.ssCheck_encode, SSVerify.pick]

private theorem polyLe {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) ≤ decodeNat (b s)) := by
  convert polyNotB (polyNatLt hb ha) using 2 with s
  rw [Bool.eq_iff_iff]
  simp

private theorem polyApart {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => apart (spanOf (u s)) (spanOf (v s)) := by
  have uf := hu.comp polyFirstFrame
  have ua := hu.comp polyAfterFrame
  have vf := hv.comp polyFirstFrame
  have va := hv.comp polyAfterFrame
  exact combine Bool.or (combine Bool.or (combine Bool.or (polyLe ua uf) (polyLe va vf))
    (polyLe ua vf)) (polyLe va uf)

private theorem polyCompare : IsPolyTime fun s => compareRows (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have r := F.comp A
  have s := A.comp A
  have rc := (r.comp A).comp A
  have sc := (s.comp A).comp A
  have re := rc.comp A
  have se := sc.comp A
  exact combine Bool.and (polyApart ((r.comp A).comp F) (se.comp F))
    (combine Bool.or (polyNatEq (F.comp F) (A.comp F))
      (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
        (polyApart (r.comp F) (s.comp F)) (polyApart ((r.comp A).comp F) ((s.comp A).comp F)))
        (polyApart (rc.comp F) (sc.comp F))) (polyApart (re.comp F) (se.comp F)))
        (polyApart (re.comp A) (se.comp A))))

private theorem polyLocal : IsPolyTime fun s => localTest (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have p := F.comp F
  have j := A.comp F
  have r := A.comp A
  have y := r.comp A
  have z := y.comp A
  have u := z.comp A
  have v := u.comp A
  have a := y.comp F
  have b := z.comp F
  have c := u.comp F
  have e := v.comp F
  have f := v.comp A
  have ab := combine Bool.and (combine Bool.and (combine Bool.and
    (polyLe ((j.comp A).comp A) (a.comp F)) (polyEndpoint (a.comp F) p (a.comp A)))
    (polyLe (a.comp A) (b.comp F))) (polyEndpoint (b.comp F) (j.comp F) (b.comp A))
  have abc := combine Bool.and (combine Bool.and ab (polyLe (b.comp A) (c.comp F)))
    (polyEndpoint (c.comp F) p (c.comp A))
  have abce := combine Bool.and (combine Bool.and abc (polyLe (c.comp A) (e.comp F)))
    (polyEndpoint (e.comp F) ((j.comp A).comp F) (e.comp A))
  exact combine Bool.and (polyNotB (r.comp polyIsEmpty)) (combine Bool.and
    (combine Bool.and (combine Bool.and abce (polyLe (e.comp A) (f.comp F)))
      (polyEndpoint (f.comp F) p (f.comp A))) (polyLe (f.comp A) (F.comp A)))

private theorem polyVerify : IsPolyTime verify := by
  have hbits : IsPolyTime unframeBits := polyBlocks _ _ _
  have X := polyFirstFrame.comp hbits
  have W := polyAfterFrame.comp hbits
  have F := polyFirstFrame
  have A := polyAfterFrame
  have E := polyIsEmpty
  have hpk := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable Instance := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat hpk)) hpk
  have inc : IsPolyTime fun s => increasing (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := combine Bool.or
    (combine Bool.or ((A.comp F).comp E) ((A.comp A).comp E))
    (polyNatLt ((A.comp F).comp F) ((A.comp A).comp F))
  have adj := polyAll2 inc (polyConst []) (polyPack (polyConst []) W)
    (polyAppend W (polyConst (delimit [])))
  have pairs := polyAllF (P := fun ws r => allF compareRows r ws)
    (polyAllF polyCompare A F) W W
  have hwf := combine Bool.and (polyNotB ((X.comp F).comp E))
    (polyNotB (((X.comp A).comp F).comp E))
  have h := combine Bool.and (hi _ X) (combine Bool.and (combine Bool.and
    (combine Bool.and hwf (polyAll2 polyLocal (X.comp A) (X.comp F) W)) adj) pairs)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  unfold verify
  have hp : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hp, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, check]

/-! ### Reading the checks by job index -/

private def frames (bs : List Bits) : Bits := (bs.map delimit).flatten

private theorem asRows {n : ℕ} {bs : List Bits} (h : bs.length = n) :
    ∃ r : Fin n → Bits, bs = List.ofFn r := by
  subst n
  exact ⟨bs.get, (List.ofFn_get bs).symm⟩

private theorem spanOf_eq {x : Bits} {s : Span} (h : bitDecode x = some s) : spanOf x = s := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private theorem readInput {x : Bits} {i : Instance} (hx : bitDecode x = some i) :
    ∃ js : Job i → Bits, firstFrame x = frames (List.ofFn js) ∧
      (∀ j, jobOf (js j) = i.1.get j) ∧ spanOf (afterFrame x) = i.2 := by
  obtain ⟨hj, hp⟩ := decode_pair_fields hx
  change (undelimitBlocks (firstFrame x)).bind (List.mapM bitDecode) = some i.1 at hj
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hj
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  obtain ⟨js, rfl⟩ := asRows hf.length_eq
  refine ⟨js, blocks_decode_sound hb, ?_, spanOf_eq hp⟩
  intro j
  have hd := hf.get (i := j.val) (by simp) j.isLt
  rw [List.get_eq_getElem, List.getElem_ofFn] at hd
  obtain ⟨ht, hr⟩ := decode_pair_fields hd
  exact Prod.ext (Option.some.inj ht) (spanOf_eq hr)

private theorem rows_of_check {x w : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hw : check x w = true) : ∃ rs : Job i → Bits, w = frames (List.ofFn rs) := by
  obtain ⟨js, hj, -⟩ := readInput hx
  simp only [check, Bool.and_eq_true] at hw
  have h := hw.1.1.2
  rw [hj, all2, frames, undelimitBlocks_flatten_delimit] at h
  cases hb : undelimitBlocks w with
  | none => simp [hb] at h
  | some bs =>
    simp only [hb, List.length_ofFn, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rs, rfl⟩ := asRows h.1.symm
    exact ⟨rs, blocks_decode_sound hb⟩

private theorem local_iff {n : ℕ} (js rs : Fin n → Bits) (pk : Bits) :
    all2 localTest pk (frames (List.ofFn js)) (frames (List.ofFn rs)) = true ↔
      ∀ j, rs j ≠ [] ∧ fits (spanOf pk) (jobOf (js j)) (readVisits (rs j)) = true := by
  simp only [frames, all2_frames, List.length_ofFn, decide_true, Bool.true_and,
    List.all_eq_true, List.forall_mem_iff_getElem, List.getElem_zip, List.getElem_ofFn,
    localTest, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · intro h j
    exact h j.val (by simp)
  · intro h k hk
    exact h ⟨k, by simpa using hk⟩

private def earlier (r s : Bits) : Prop := (readVisits r).label < (readVisits s).label

private theorem ordered_iff (bs : List Bits) (hne : ∀ r ∈ bs, r ≠ []) :
    all2 increasing [] (delimit [] ++ frames bs) (frames bs ++ delimit []) = true ↔
      bs.Pairwise earlier := by
  have left : delimit [] ++ frames bs = frames ([] :: bs) := rfl
  have right : frames bs ++ delimit [] = frames (bs ++ [[]]) := by simp [frames]
  rw [left, right, frames, frames, all2_frames]
  simp only [List.length_cons, List.length_append, List.length_nil, zero_add, decide_true,
    Bool.true_and, List.all_eq_true, List.forall_mem_iff_getElem, List.getElem_zip]
  constructor
  · intro h
    have : Trans earlier earlier earlier := ⟨fun hab hbc => Nat.lt_trans hab hbc⟩
    apply List.IsChain.pairwise
    rw [List.isChain_iff_getElem]
    intro k hk
    have hs := h (k + 1) (by simp; omega)
    rw [List.getElem_cons_succ, List.getElem_append_left hk] at hs
    simpa [increasing, earlier, hne _ (List.getElem_mem (by omega : k < bs.length)),
      hne _ (List.getElem_mem hk)] using hs
  · intro h k hk
    simp only [List.length_zip, List.length_cons, List.length_append, List.length_nil,
      zero_add, min_self] at hk
    by_cases hb : k < bs.length
    · rw [List.getElem_append_left hb]
      cases k with
      | zero => simp [increasing]
      | succ k =>
        rw [List.getElem_cons_succ]
        have hh := List.isChain_iff_getElem.mp h.isChain k hb
        simp [increasing, show (readVisits bs[k]).label < (readVisits bs[k + 1]).label from hh]
    · rw [List.getElem_append_right (by omega)]
      simp [increasing, show k - bs.length = 0 by omega]

private theorem pairs_iff {n : ℕ} (rs : Fin n → Bits) :
    allF (fun ws r => allF compareRows r ws) (frames (List.ofFn rs))
      (frames (List.ofFn rs)) = true ↔
      ∀ j k, compatible (readVisits (rs j)) (readVisits (rs k)) = true := by
  simp only [allF, frames, undelimitBlocks_flatten_delimit]
  simp [List.mem_ofFn, compareRows]

private theorem wf_iff {x : Bits} {i : Instance} (hx : bitDecode x = some i) :
    (!(firstFrame x).isEmpty && !(firstFrame (afterFrame x)).isEmpty) = true ↔ WellFormed i := by
  obtain ⟨hj, -⟩ := decode_pair_fields hx
  obtain ⟨js, hjs, -, hp⟩ := readInput hx
  have hj0 : firstFrame x = [] ↔ i.1 = [] := by
    constructor
    · intro h
      have := decoded_list_length_le hj
      simpa [h] using this
    · intro h
      have he : List.ofFn js = [] := List.length_eq_zero_iff.mp (by simp [h])
      rw [hjs, he]
      rfl
  have hp0 : firstFrame (afterFrame x) = [] ↔ i.2.1 = 0 := by
    rw [← decodeNat_eq_zero_iff, ← hp]
    rfl
  simp [WellFormed, hj0, hp0, Nat.pos_iff_ne_zero]

private theorem check_iff {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (rs : Job i → Bits) : check x (frames (List.ofFn rs)) = true ↔
      WellFormed i ∧
      (∀ j, rs j ≠ [] ∧ fits i.2 (i.1.get j) (readVisits (rs j)) = true) ∧
      (∀ ⦃j k⦄, j < k → earlier (rs j) (rs k)) ∧
      ∀ j k, compatible (readVisits (rs j)) (readVisits (rs k)) = true := by
  obtain ⟨js, hj, hj', hp⟩ := readInput hx
  rw [check, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, wf_iff hx, hj,
    local_iff, hp, pairs_iff, and_assoc, and_assoc]
  simp only [hj']
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  have hne : ∀ r ∈ List.ofFn rs, r ≠ [] := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact (h j).1
  rw [ordered_iff _ hne, List.pairwise_ofFn]

/-! ### From a passing certificate to a schedule -/

private theorem sound {x w : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hw : check x w = true) :
    WellFormed i ∧ RobotFlowShopThreeMachinesEqualReleaseMakespanFeasible i := by
  obtain ⟨rs, rfl⟩ := rows_of_check hx hw
  obtain ⟨wf, rows, ord, pairs⟩ := (check_iff hx rs).mp hw
  let r (j : Job i) := readVisits (rs j)
  have inj : Function.Injective fun j => (r j).label := by
    intro j k he
    rcases lt_trichotomy j k with h | h | h
    · exact False.elim ((Nat.ne_of_lt (ord h)) he)
    · exact h
    · exact False.elim ((Nat.ne_of_lt (ord h)) he.symm)
  have step (j : Job i) := (rows j).2
  change ∀ j, fits i.2 (i.1.get j) (r j) = true at step
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at step
  have ends (j : Job i) :
      (r j).a.2 = (r j).a.1 + i.2.1 ∧ (r j).b.2 = (r j).b.1 + firstTransport i j ∧
      (r j).c.2 = (r j).c.1 + i.2.1 ∧ (r j).e.2 = (r j).e.1 + secondTransport i j ∧
      (r j).f.2 = (r j).f.1 + i.2.1 := by
    obtain ⟨-, a, -, b, -, c, -, e, -, f, -⟩ := step j
    exact ⟨a.symm, b.symm, c.symm, e.symm, f.symm⟩
  change ∀ j k, compatible (r j) (r k) = true at pairs
  have separate (j k : Job i) (hjk : j ≠ k) := by
    have h := pairs j k
    have hn : (r j).label ≠ (r k).label := fun e => hjk (inj e)
    simp only [compatible, hn, decide_false, Bool.false_or, Bool.and_eq_true, apart_iff,
      and_assoc] at h
    exact h.2
  refine ⟨wf, fun j => (r j).a.1, fun j => (r j).b.1, fun j => (r j).c.1,
    fun j => (r j).e.1, fun j => (r j).f.1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j
    obtain ⟨ha, hb, hc, he, -⟩ := ends j
    rw [← ha, ← hb, ← hc, ← he]
    obtain ⟨-, -, ab, -, bc, -, ce, -, ef, -⟩ := step j
    exact ⟨ab, bc, ce, ef⟩
  · intro j k h
    rw [← (ends j).1, ← (ends k).1]
    exact (separate j k h).1
  · intro j k h
    rw [← (ends j).2.2.1, ← (ends k).2.2.1]
    exact (separate j k h).2.2.1
  · intro j k h
    rw [← (ends j).2.2.2.2, ← (ends k).2.2.2.2]
    exact (separate j k h).2.2.2.2
  · intro j k h
    rw [← (ends j).2.1, ← (ends k).2.1]
    exact (separate j k h).2.1
  · intro j k h
    rw [← (ends j).2.2.2.1, ← (ends k).2.2.2.1]
    exact (separate j k h).2.2.2.1
  · intro j k
    rw [← (ends j).2.1, ← (ends k).2.2.2.1]
    exact (apart_iff _ _).mp (Bool.and_eq_true_iff.mp (pairs j k)).1
  · exact fun j => (step j).1
  · intro j
    rw [← (ends j).2.2.2.2]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, deadline⟩ := step j
    exact deadline

/-! ### Constructing a short certificate -/

private def record (i : Instance) (a b c e f : Job i → ℕ) (j : Job i) : Visits :=
  ⟨j.val, (a j, a j + i.2.1), (b j, b j + firstTransport i j), (c j, c j + i.2.1),
    (e j, e j + secondTransport i j), (f j, f j + i.2.1)⟩

private theorem frame_bound {i : Instance} {a b c e f : Job i → ℕ} {m : ℕ}
    (hn : i.1.length ≤ m) (hk : i.2.2.size ≤ m + 1) (j : Job i)
    (hs : a j + i.2.1 ≤ b j ∧ b j + firstTransport i j ≤ c j ∧
      c j + i.2.1 ≤ e j ∧ e j + secondTransport i j ≤ f j) (hd : f j + i.2.1 ≤ i.2.2) :
    (delimit (encodeVisits (record i a b c e f j))).length ≤ 90 * (m + 1) := by
  have hlabel : j.val.size ≤ m := (Nat.size_le.mpr j.val.lt_two_pow_self).trans
    (j.isLt.le.trans hn)
  have hsizes (u v : ℕ) (h : u + v ≤ i.2.2) :
      (bitEncode (u, u + v)).length ≤ 3 * (m + 1) + 1 := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := (Nat.size_le_size h).trans hk
    have := (Nat.size_le_size (show u ≤ i.2.2 by omega)).trans hk
    dsimp
    omega
  have ha := hsizes (a j) i.2.1 (by omega)
  have hb := hsizes (b j) (firstTransport i j) (by omega)
  have hc := hsizes (c j) i.2.1 (by omega)
  have he := hsizes (e j) (secondTransport i j) (by omega)
  have hf := hsizes (f j) i.2.1 hd
  simp only [record, encodeVisits, List.length_append, length_delimit,
    BinaryNatEncoding.length_encodeNat]
  omega

private theorem total_bound (bs : List Bits) (m : ℕ)
    (h : ∀ r ∈ bs, (delimit r).length ≤ m) : (frames bs).length ≤ bs.length * m := by
  induction bs with
  | nil => simp [frames]
  | cons b bs ih =>
    change (delimit b ++ frames bs).length ≤ _
    rw [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun r hr => h r (by simp [hr])) (h b (by simp))

private theorem complete {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (wf : WellFormed i) (hf : RobotFlowShopThreeMachinesEqualReleaseMakespanFeasible i) :
    ∃ w : Bits, w.length ≤ 90 * (x.length + 1) ^ 2 ∧ check x w = true := by
  obtain ⟨a, b, c, e, f, ⟨hs, ha, hb₃, hf, hb, he, hbe⟩, hr, hd⟩ := hf
  let rs := fun j => encodeVisits (record i a b c e f j)
  refine ⟨frames (List.ofFn rs), ?_, (check_iff hx rs).mpr ⟨wf, ?_, ?_, ?_⟩⟩
  · have hn := decoded_fst_list_length_le hx
    have hk : i.2.2.size ≤ x.length + 1 := by
      obtain ⟨y, z, rfl, -, hz⟩ := decoded_pair_parts hx
      obtain ⟨p, k, rfl, -, hd'⟩ := decoded_pair_parts hz
      have hv : decodeNat k = i.2.2 := Option.some.inj hd'
      rw [← hv, ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      have := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
      simp only [List.length_append]
      omega
    have hrow : ∀ r ∈ List.ofFn rs, (delimit r).length ≤ 90 * (x.length + 1) := by
      intro r h
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      exact frame_bound hn hk j (hs j) (hd j)
    refine (total_bound _ _ hrow).trans ?_
    rw [List.length_ofFn, pow_two, Nat.mul_left_comm 90]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro j
    refine ⟨?_, ?_⟩
    · intro h
      have := congrArg List.length h
      simp [rs, encodeVisits, length_delimit] at this
    · dsimp only [rs]
      rw [read_encode]
      obtain ⟨hab, hbc, hce, hef⟩ := hs j
      simp only [fits, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      exact ⟨hr j, rfl, hab, rfl, hbc, rfl, hce, rfl, hef, rfl, hd j⟩
  · intro j k hjk
    simpa only [earlier, rs, read_encode, record] using (show j.val < k.val from hjk)
  · intro j k
    simp only [rs, read_encode, compatible, record, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, apart_iff, and_assoc]
    refine ⟨hbe j k, ?_⟩
    by_cases h : j = k
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr ⟨ha j k h, hb j k h, hb₃ j k h, he j k h, hf j k h⟩

/-- **ROBOT FLOW SHOP, EQUAL PROCESSING TIMES, MAKESPAN WITH RELEASE DATES
`F3;R1|p_ij=p;t_ik;r_i|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem robotFlowShopThreeMachinesEqualReleaseMakespan_mem_NP :
    robotFlowShopThreeMachinesEqualReleaseMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 90 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [robotFlowShopThreeMachinesEqualReleaseMakespanDec, verify, hx]
  | some i =>
    simp only [robotFlowShopThreeMachinesEqualReleaseMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨wf, hf⟩
      obtain ⟨w, hb, hw⟩ := complete hx wf hf
      exact ⟨w, by simpa using hb, by simp [verify, hx, hw]⟩
    · rintro ⟨w, -, hw⟩
      exact sound hx (Bool.and_eq_true_iff.mp hw).2

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespan
