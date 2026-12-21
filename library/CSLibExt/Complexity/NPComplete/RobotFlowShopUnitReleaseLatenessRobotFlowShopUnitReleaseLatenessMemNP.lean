/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLatenessDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.FinCases

/-!
# F2;R1|p_ij=1;t_i;r_i|L_max belongs to NP

* `robotFlowShopUnitReleaseLateness_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLateness

open RobotFlowShopUnitWeightedTardiness (IsUnitRobotFlowShopSchedule)

section Helpers

open BitstringEncoding Computability ComplexityTheory
open ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan

private abbrev Bits := List Bool
private abbrev Instance := RobotFlowShopUnitReleaseLatenessInstance
private abbrev JobData := ℕ × ℕ × ℕ
private abbrev Bound := ℕ × ℕ

/-- A row records the job index, the first operation's start, the transport's
start and end, and the second operation's start. -/
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

private abbrev rowIndex (s : Row) := s.1
private abbrev firstStart (s : Row) := s.2.1
private abbrev robotStart (s : Row) := s.2.2.1
private abbrev robotEnd (s : Row) := s.2.2.2.1
private abbrev secondStart (s : Row) := s.2.2.2.2

private def jobOk (bound : Bound) (a : JobData) (s : Row) : Bool :=
  decide (a.1 ≤ firstStart s) &&
    (decide (firstStart s + 1 ≤ robotStart s) &&
      (decide (robotStart s + a.2.1 = robotEnd s) &&
        (decide (robotEnd s ≤ secondStart s) &&
          decide (secondStart s + 1 + bound.2 ≤ a.2.2 + bound.1))))

private def pairOk (s t : Row) : Bool :=
  decide (rowIndex s = rowIndex t) ||
    (!decide (firstStart s = firstStart t) &&
      (!decide (secondStart s = secondStart t) &&
        (decide (robotEnd s ≤ robotStart t) || decide (robotEnd t ≤ robotStart s))))

/-- Evaluating the sum uses the target field of the existing PARTITION reduction. -/
private def addBits (a b : Bits) : Bits :=
  firstFrame (Partition.reduceToSubsetSum (delimit a ++ delimit b))

private theorem polyAddBits {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => addBits (a s) (b s) :=
  ((polyPack ha (hb.comp polyDelimit)).comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame

private theorem addBits_eq (a b : Bits) :
    addBits a b = encodeNat (decodeNat a + decodeNat b) := by
  have hd : bitDecode (α := List ℕ) (delimit a ++ delimit b) =
      some [decodeNat a, decodeNat b] := by
    rw [decode_list_nat, show delimit a ++ delimit b = ([a, b].map delimit).flatten by simp,
      undelimitBlocks_flatten_delimit]
    rfl
  simp [addBits, Partition.reduceToSubsetSum, hd, Cslib.Complexity.Karp.encodeSS]

private theorem decode_addBits (a b : Bits) :
    decodeNat (addBits a b) = decodeNat a + decodeNat b := by
  rw [addBits_eq]
  exact Option.some.inj (bitDecode_bitEncode (decodeNat a + decodeNat b))

private theorem decode_one : decodeNat [true] = 1 := rfl

private theorem polyNatLe {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) ≤ decodeNat (b s)) := by
  have he : (fun s => !decide (decodeNat (b s) < decodeNat (a s))) =
      fun s => decide (decodeNat (a s) ≤ decodeNat (b s)) := by
    funext s
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt, decide_eq_true_eq]
  rw [← he]
  exact polyNotB (polyNatLt hb ha)

private abbrev rawIndex := firstFrame
private abbrev rawFirst (s : Bits) := firstFrame (afterFrame s)
private abbrev rawRobot (s : Bits) := firstFrame (afterFrame (afterFrame s))
private abbrev rawEnd (s : Bits) := firstFrame (afterFrame (afterFrame (afterFrame s)))
private abbrev rawSecond (s : Bits) := afterFrame (afterFrame (afterFrame (afterFrame s)))

private def jobOkRaw (bound a s : Bits) : Bool :=
  decide (decodeNat (firstFrame a) ≤ decodeNat (rawFirst s)) &&
    (decide (decodeNat (addBits (rawFirst s) [true]) ≤ decodeNat (rawRobot s)) &&
      (decide (decodeNat (addBits (rawRobot s) (firstFrame (afterFrame a))) =
        decodeNat (rawEnd s)) &&
        (decide (decodeNat (rawEnd s) ≤ decodeNat (rawSecond s)) &&
          decide (decodeNat (addBits (addBits (rawSecond s) [true]) (afterFrame bound)) ≤
            decodeNat (addBits (afterFrame (afterFrame a)) (firstFrame bound))))))

private def pairOkRaw (s t : Bits) : Bool :=
  decide (decodeNat (rawIndex s) = decodeNat (rawIndex t)) ||
    (!decide (decodeNat (rawFirst s) = decodeNat (rawFirst t)) &&
      (!decide (decodeNat (rawSecond s) = decodeNat (rawSecond t)) &&
        (decide (decodeNat (rawEnd s) ≤ decodeNat (rawRobot t)) ||
          decide (decodeNat (rawEnd t) ≤ decodeNat (rawRobot s)))))

private theorem polyJobOkRaw :
    IsPolyTime fun z => jobOkRaw (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) := by
  have hB := polyFirstFrame
  have hA := polyAfterFrame.comp polyFirstFrame
  have hS := polyAfterFrame.comp polyAfterFrame
  have hr := hA.comp polyFirstFrame
  have ht := (hA.comp polyAfterFrame).comp polyFirstFrame
  have hd := (hA.comp polyAfterFrame).comp polyAfterFrame
  have htail := hS.comp polyAfterFrame
  have hfirst := htail.comp polyFirstFrame
  have hrobot := (htail.comp polyAfterFrame).comp polyFirstFrame
  have hend := ((htail.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hsecond := ((htail.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have h₁ := polyConst [true]
  exact combine Bool.and (polyNatLe hr hfirst)
    (combine Bool.and (polyNatLe (polyAddBits hfirst h₁) hrobot)
      (combine Bool.and (polyNatEq (polyAddBits hrobot ht) hend)
        (combine Bool.and (polyNatLe hend hsecond)
          (polyNatLe (polyAddBits (polyAddBits hsecond h₁) (hB.comp polyAfterFrame))
            (polyAddBits hd (hB.comp polyFirstFrame))))))

private theorem polyPairOkRaw :
    IsPolyTime fun z => pairOkRaw (firstFrame z) (afterFrame z) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have h₂ := ha.comp ha
  have h₃ := h₂.comp ha
  have h₄ := h₃.comp ha
  exact combine Bool.or (polyNatEq (hf.comp hf) (ha.comp hf))
    (combine Bool.and (polyNotB (polyNatEq ((hf.comp ha).comp hf) (h₂.comp hf)))
      (combine Bool.and (polyNotB (polyNatEq (hf.comp h₄) (h₄.comp ha)))
        (combine Bool.or (polyNatLe ((hf.comp h₃).comp hf) (h₃.comp hf))
          (polyNatLe (h₄.comp hf) ((hf.comp h₂).comp hf)))))

private def nextIndex (s : Bits) : Bits := addBits (rawIndex s) [true]

private def nextOkRaw (w s : Bits) : Bool :=
  !frameLt (nextIndex s) w ||
    decide (decodeNat (rawIndex (frameAt (nextIndex s) w)) = decodeNat (nextIndex s))

private def firstIndexOk (w : Bits) : Bool :=
  decide (decodeNat (rawIndex (frameAt [] w)) = 0)

private def checkRaw (x w : Bits) : Bool :=
  !(firstFrame x).isEmpty &&
    (all2 jobOkRaw (afterFrame x) (firstFrame x) w &&
      (firstIndexOk w &&
        (allF nextOkRaw w w && allF (fun ws s => allF pairOkRaw s ws) w w)))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome &&
    ((bitDecode (α := List Row) q.2).isSome && checkRaw q.1 q.2)

private theorem polyCheckRaw {X W : Bits → Bits} (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime fun z => checkRaw (X z) (W z) := by
  have hx := hX.comp polyFirstFrame
  have ha := polyAfterFrame
  have hf := polyFirstFrame
  have hnext := polyAddBits (ha.comp hf) (polyConst [true])
  have hNext : IsPolyTime fun z => nextOkRaw (firstFrame z) (afterFrame z) :=
    combine Bool.or (polyNotB (polyFrameLt hnext hf))
      (polyNatEq ((polyFrameAt hnext hf).comp hf) hnext)
  have hz : decodeNat ([] : Bits) = 0 := rfl
  have hFirst : IsPolyTime fun z => firstIndexOk (W z) := by
    simpa only [firstIndexOk, hz, rawIndex, Function.comp_apply] using
      (polyNatEq ((polyFrameAt (polyConst []) hW).comp hf) (polyConst []))
  have hPair : IsPolyTime fun z => allF pairOkRaw (afterFrame z) (firstFrame z) :=
    polyAllF polyPairOkRaw ha hf
  exact combine Bool.and (polyNotB (hx.comp polyIsEmpty))
    (combine Bool.and (polyAll2 polyJobOkRaw (hX.comp ha) hx hW)
      (combine Bool.and hFirst (combine Bool.and (polyAllF hNext hW hW) (polyAllF hPair hW hW))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have h₂ := polyDecodable_prod hn hn
  have h₃ := polyDecodable_prod hn h₂
  have hi : PolyDecodable Instance := polyDecodable_prod (polyDecodable_list h₃) h₂
  have hs : PolyDecodable (List Row) :=
    polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn h₃))
  refine polyFromRaw
    (combine Bool.and (hi _ hx) (combine Bool.and (hs _ hw) (polyCheckRaw hx hw))) ?_
  rintro ⟨x, w⟩
  change verify (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)),
    unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = verify (x, w)
  simp [unframeBits_encode]

private theorem decodedNat {p : Bits} {n : ℕ} (h : bitDecode p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem rowFields {p : Bits} {s : Row} (h : bitDecode p = some s) :
    decodeNat (rawIndex p) = rowIndex s ∧ decodeNat (rawFirst p) = firstStart s ∧
      decodeNat (rawRobot p) = robotStart s ∧ decodeNat (rawEnd p) = robotEnd s ∧
      decodeNat (rawSecond p) = secondStart s := by
  obtain ⟨i, a, b, c, d⟩ := s
  obtain ⟨hi, h⟩ := decode_pair_fields h
  obtain ⟨ha, h⟩ := decode_pair_fields h
  obtain ⟨hb, h⟩ := decode_pair_fields h
  obtain ⟨hc, hd⟩ := decode_pair_fields h
  exact ⟨decodedNat hi, decodedNat ha, decodedNat hb, decodedNat hc, decodedNat hd⟩

private theorem jobOkRaw_eq {y p w : Bits} {bound : Bound} {a : JobData} {s : Row}
    (hy : bitDecode y = some bound) (hp : bitDecode p = some a) (hw : bitDecode w = some s) :
    jobOkRaw y p w = jobOk bound a s := by
  obtain ⟨yp, ym⟩ := bound
  obtain ⟨r, t, d⟩ := a
  obtain ⟨hyp, hym⟩ := decode_pair_fields hy
  obtain ⟨hr, htd⟩ := decode_pair_fields hp
  obtain ⟨ht, hd⟩ := decode_pair_fields htd
  obtain ⟨-, ha, hb, hc, hs⟩ := rowFields hw
  simp only [jobOkRaw, jobOk, decode_addBits, decode_one, ha, hb, hc, hs,
    decodedNat hyp, decodedNat hym, decodedNat hr, decodedNat ht, decodedNat hd]

private theorem pairOkRaw_eq {p q : Bits} {s t : Row} (hp : bitDecode p = some s)
    (hq : bitDecode q = some t) : pairOkRaw p q = pairOk s t := by
  obtain ⟨hi, ha, hb, hc, hd⟩ := rowFields hp
  obtain ⟨hi', ha', hb', hc', hd'⟩ := rowFields hq
  simp only [pairOkRaw, pairOk, hi, ha, hb, hc, hd, hi', ha', hb', hc', hd']

private theorem nextOkRaw_eq {w p : Bits} {ss : List Row} {s : Row}
    (hw : bitDecode w = some ss) (hp : bitDecode p = some s) :
    nextOkRaw w p = true ↔ ∀ h : rowIndex s + 1 < ss.length,
      rowIndex ss[rowIndex s + 1] = rowIndex s + 1 := by
  have hn : decodeNat (nextIndex p) = rowIndex s + 1 := by
    rw [nextIndex, decode_addBits, (rowFields hp).1, decode_one]
  rw [nextOkRaw, frameLt_decode hw]
  by_cases h : decodeNat (nextIndex p) < ss.length
  · have he := (rowFields (frameAt_decode hw h)).1
    simp only [he, h, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq]
    clear he
    revert h
    generalize decodeNat (nextIndex p) = n at hn ⊢
    subst n
    intro h
    exact ⟨fun e _ => e, fun e => e h⟩
  · have h' : ¬ rowIndex s + 1 < ss.length := hn ▸ h
    simp [h, h']

private theorem indexChecks_iff {w : Bits} {ss : List Row} (hw : bitDecode w = some ss)
    (hs : 0 < ss.length) :
    (firstIndexOk w && allF nextOkRaw w w) = true ↔
      ∀ j (hj : j < ss.length), rowIndex ss[j] = j := by
  classical
  have h₀ : decodeNat ([] : Bits) < ss.length := hs
  have hf := (rowFields (frameAt_decode hw h₀)).1
  simp only [firstIndexOk, hf, Bool.and_eq_true, decide_eq_true_eq]
  have he : allF nextOkRaw w w =
      ss.all (fun s => decide (∀ h : rowIndex s + 1 < ss.length,
        rowIndex ss[rowIndex s + 1] = rowIndex s + 1)) := by
    apply allF_decode hw
    intro p s hp
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using nextOkRaw_eq hw hp)
  rw [he]
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hz, hn⟩ j
    induction j with
    | zero => exact fun _ => hz
    | succ j ih =>
      intro hj
      have hj' : j < ss.length := by omega
      have h := hn ss[j] (List.getElem_mem hj')
      simp only [ih hj'] at h
      exact h hj
  · intro h
    refine ⟨h 0 hs, ?_⟩
    intro s hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    rw [h j hj]
    exact h (j + 1)

private theorem firstFrame_empty_iff {p : Bits} {jobs : List JobData}
    (h : bitDecode p = some jobs) : p = [] ↔ jobs = [] := by
  change (undelimitBlocks p).bind (List.mapM bitDecode) = some jobs at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hl := length_eq_of_mapM_eq_some _ hm
  have hlen := length_le_length_flatten_delimit bs
  have he := blocks_decode_sound hb
  constructor
  · intro hp
    have : bs.length = 0 := by rw [← he, hp] at hlen; simp_all
    exact List.length_eq_zero_iff.mp (hl.trans this)
  · intro hj
    have : bs = [] := List.length_eq_zero_iff.mp (hl.symm.trans (by simp [hj]))
    simp [he, this]

private theorem indexedChecks {x w : Bits} {i : Instance} {ss : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some ss) :
    checkRaw x w = true ↔ WellFormed i ∧ ∃ h : i.1.length = ss.length,
      (∀ j (hj : j < i.1.length), jobOk i.2 i.1[j] (getElem ss j (h ▸ hj)) = true) ∧
      (∀ j (hj : j < ss.length), rowIndex ss[j] = j) ∧
      (∀ s ∈ ss, ∀ t ∈ ss, pairOk s t = true) := by
  obtain ⟨jobs, bound⟩ := i
  obtain ⟨hj, hb⟩ := decode_pair_fields hx
  have hlocal := all2_decode (c := afterFrame x) hj hw
    (fun _ _ _ _ hp hs => jobOkRaw_eq hb hp hs)
  have hpairs : allF (fun ws s => allF pairOkRaw s ws) w w =
      ss.all (fun s => ss.all (pairOk s)) :=
    allF_decode hw (fun _ _ hp => allF_decode hw (fun _ _ hq => pairOkRaw_eq hp hq))
  simp only [checkRaw, hlocal, hpairs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, firstFrame_empty_iff hj, WellFormed]
  constructor
  · rintro ⟨hne, ⟨hlen, hlocal⟩, hf, hn, hp⟩
    have hs : 0 < ss.length := by
      rw [← hlen]
      exact List.length_pos_iff.mpr hne
    refine ⟨hne, hlen, ?_, (indexChecks_iff hw hs).mp (Bool.and_eq_true_iff.mpr ⟨hf, hn⟩), hp⟩
    intro j h
    have hzip : j < (jobs.zip ss).length := by simpa [← hlen] using h
    have hm := hlocal _ (List.getElem_mem hzip)
    simpa only [List.getElem_zip] using hm
  · rintro ⟨hne, hlen, hl, hi, hp⟩
    have hs : 0 < ss.length := by
      rw [← hlen]
      exact List.length_pos_iff.mpr hne
    obtain ⟨hf, hn⟩ := Bool.and_eq_true_iff.mp ((indexChecks_iff hw hs).mpr hi)
    refine ⟨hne, ⟨hlen, ?_⟩, hf, hn, hp⟩
    intro p hp'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp'
    have h' : j < jobs.length := by simpa [hlen] using hj
    simpa only [List.getElem_zip] using hl j h'

private theorem schedule_of_check {x w : Bits} {i : Instance} {ss : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some ss)
    (hc : checkRaw x w = true) : WellFormed i ∧ RobotFlowShopUnitReleaseLatenessFeasible i := by
  obtain ⟨hf, hl, hj, hi, hp⟩ := (indexedChecks hx hw).mp hc
  let row (j : Job i) : Row := getElem ss j.val (hl ▸ j.isLt)
  let σ (m : Fin 2) (j : Job i) : ℕ := if m = 0 then firstStart (row j) else secondStart (row j)
  let ρ (j : Job i) : ℕ := robotStart (row j)
  have hjob (j : Job i) := hj j.val j.isLt
  simp only [jobOk, Bool.and_eq_true, decide_eq_true_eq] at hjob
  have hpair (j k : Job i) (hjk : j ≠ k) :
      firstStart (row j) ≠ firstStart (row k) ∧ secondStart (row j) ≠ secondStart (row k) ∧
        (robotEnd (row j) ≤ robotStart (row k) ∨ robotEnd (row k) ≤ robotStart (row j)) := by
    have he : rowIndex (row j) ≠ rowIndex (row k) := by
      rw [show rowIndex (row j) = j.val from hi _ _, show rowIndex (row k) = k.val from hi _ _]
      exact fun h => hjk (Fin.ext h)
    have h := hp (row j) (List.getElem_mem _) (row k) (List.getElem_mem _)
    simpa [pairOk, he] using h
  refine ⟨hf, σ, ρ, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro m
    refine ⟨fun j k e => ?_, fun j k h => ?_⟩
    · by_contra h
      obtain ⟨h₀, h₁, -⟩ := hpair j k h
      fin_cases m <;> simp_all [σ]
    · change σ m k + 1 ≤ σ m j
      omega
  · intro j
    obtain ⟨-, h₁, h₂, h₃, -⟩ := hjob j
    change firstStart (row j) + 1 + transportTime i j ≤ secondStart (row j)
    change robotStart (row j) + transportTime i j = robotEnd (row j) at h₂
    change firstStart (row j) + 1 ≤ robotStart (row j) at h₁
    change robotEnd (row j) ≤ secondStart (row j) at h₃
    omega
  · intro j
    obtain ⟨-, h₁, h₂, h₃, -⟩ := hjob j
    change robotStart (row j) + transportTime i j = robotEnd (row j) at h₂
    exact ⟨h₁, h₂ ▸ h₃⟩
  · intro j k h
    obtain ⟨-, -, hj, -, -⟩ := hjob j
    obtain ⟨-, -, hk, -, -⟩ := hjob k
    change ρ j + transportTime i j = robotEnd (row j) at hj
    change ρ k + transportTime i k = robotEnd (row k) at hk
    simpa only [hj, hk] using (hpair j k h).2.2
  · intro j
    exact (hjob j).1
  · intro j
    exact (hjob j).2.2.2.2

private def scheduleRows (i : Instance) (σ : Fin 2 → Job i → ℕ) (ρ : Job i → ℕ) :
    List Row :=
  List.ofFn fun j => (j.val, σ 0 j, ρ j, ρ j + transportTime i j, σ 1 j)

private theorem check_of_schedule {x : Bits} {i : Instance}
    (hx : bitDecode x = some i) (hf : WellFormed i)
    {σ : Fin 2 → Job i → ℕ} {ρ : Job i → ℕ}
    (hs : IsUnitRobotFlowShopSchedule (transportTime i) σ ρ)
    (hr : ∀ j, releaseDate i j ≤ σ 0 j)
    (hd : ∀ j, σ 1 j + 1 + i.2.2 ≤ dueDate i j + i.2.1) :
    checkRaw x (bitEncode (scheduleRows i σ ρ)) = true := by
  apply (indexedChecks hx (bitDecode_bitEncode (scheduleRows i σ ρ))).mpr
  refine ⟨hf, (List.length_ofFn).symm, ?_, ?_, ?_⟩
  · intro j hj
    simp only [scheduleRows, List.getElem_ofFn, jobOk, firstStart, robotStart, robotEnd,
      secondStart, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hr ⟨j, hj⟩, (hs.2.1 ⟨j, hj⟩).1, rfl, (hs.2.1 ⟨j, hj⟩).2, hd ⟨j, hj⟩⟩
  · intro j hj
    simp [scheduleRows]
  · intro s hs' t ht'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs'
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht'
    simp only [scheduleRows, List.length_ofFn] at hj hk
    simp only [scheduleRows, List.getElem_ofFn]
    simp only [pairOk, rowIndex, firstStart, secondStart, robotEnd, robotStart, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    by_cases h : j = k
    · exact Or.inl h
    · have h' : (⟨j, hj⟩ : Job i) ≠ ⟨k, hk⟩ := fun e => h (congrArg Fin.val e)
      exact Or.inr ⟨fun e => h' ((hs.1.1 0).1 e), fun e => h' ((hs.1.1 1).1 e), hs.2.2 _ _ h'⟩

private theorem decodedSize {p : Bits} {n : ℕ} (h : bitDecode p = some n) :
    n.size ≤ p.length + 1 := by
  rw [← decodedNat h, ← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem sum_due_sizes {p : Bits} {jobs : List JobData} (h : bitDecode p = some jobs) :
    (jobs.map fun a => a.2.2.size).sum ≤ p.length := by
  apply sum_le_of_decode _ _ h
  intro b a ha
  obtain ⟨r, t, d⟩ := a
  obtain ⟨rp, rest, rfl, -, ht⟩ := decoded_pair_parts ha
  obtain ⟨tp, dp, rfl, -, hd⟩ := decoded_pair_parts ht
  have hb := decodedSize hd
  simp only [List.length_append, length_delimit]
  omega

private theorem mem_le_sum {xs : List ℕ} {n : ℕ} (h : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.mem_cons, List.sum_cons] at h ⊢
    rcases h with rfl | h
    · omega
    · have := ih h
      omega

private theorem size_sum_le (a b m : ℕ) (ha : a.size ≤ m) (hb : b.size ≤ m) :
    (a + b).size ≤ m + 1 := by
  apply Nat.size_le.mpr
  have ha' := Nat.size_le.mp ha
  have hb' := Nat.size_le.mp hb
  rw [pow_succ]
  omega

private theorem rowEncodingLength (s : Row) :
    (bitEncode s).length =
      2 * (rowIndex s).size + 2 * (firstStart s).size + 2 * (robotStart s).size +
        2 * (robotEnd s).size + (secondStart s).size + 4 := by
  obtain ⟨j, a, b, c, d⟩ := s
  change (delimit (encodeNat j) ++ (delimit (encodeNat a) ++ (delimit (encodeNat b) ++
    (delimit (encodeNat c) ++ encodeNat d)))).length = _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  dsimp only [rowIndex, firstStart, robotStart, robotEnd, secondStart]
  omega

private theorem rowsEncodingLength (ss : List Row) (m : ℕ)
    (h : ∀ s ∈ ss, (rowIndex s).size ≤ m ∧ (firstStart s).size ≤ m ∧
      (robotStart s).size ≤ m ∧ (robotEnd s).size ≤ m ∧ (secondStart s).size ≤ m) :
    (bitEncode ss).length ≤ ss.length * (18 * m + 9) := by
  induction ss with
  | nil => change 0 ≤ _; exact Nat.zero_le _
  | cons s ss ih =>
    obtain ⟨hi, ha, hb, hc, hd⟩ := h s (by simp)
    have ht := ih (fun t ht => h t (by simp [ht]))
    change (delimit (bitEncode s) ++ bitEncode ss).length ≤ _
    simp only [List.length_append, length_delimit, rowEncodingLength, List.length_cons,
      Nat.add_mul] at *
    omega

private theorem size_le_self (n : ℕ) : n.size ≤ n := by
  apply Nat.size_le.mpr
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private theorem certificateLength {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    {σ : Fin 2 → Job i → ℕ} {ρ : Job i → ℕ}
    (hs : IsUnitRobotFlowShopSchedule (transportTime i) σ ρ)
    (hd : ∀ j, σ 1 j + 1 + i.2.2 ≤ dueDate i j + i.2.1) :
    (bitEncode (scheduleRows i σ ρ)).length ≤ x.length * (18 * (x.length + 2) + 9) := by
  obtain ⟨jobs, y, z⟩ := i
  obtain ⟨p, q, hx', hp, hq⟩ := decoded_pair_parts hx
  obtain ⟨yp, ym, hq', hyp, -⟩ := decoded_pair_parts hq
  have hy := decodedSize hyp
  have hl := decoded_fst_list_length_le hx
  have hsum := sum_due_sizes hp
  have hpx : p.length ≤ x.length := by simp [hx']; omega
  have hyx : y.size ≤ x.length + 1 := by
    simp only [hx', hq', List.length_append, length_delimit]
    omega
  apply (rowsEncodingLength _ (x.length + 2) ?_).trans
  · exact Nat.mul_le_mul_right _ (by simpa [scheduleRows] using hl)
  · intro s h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    have hmem : dueDate (jobs, y, z) j ∈ jobs.map (fun a => a.2.2) :=
      List.mem_map_of_mem (List.getElem_mem j.isLt)
    have hjd : (dueDate (jobs, y, z) j).size ≤ x.length + 1 := by
      have h := mem_le_sum (List.mem_map_of_mem (f := Nat.size) hmem)
      rw [List.map_map] at h
      exact (h.trans (hsum.trans hpx)).trans (by omega)
    have hz := size_sum_le _ _ _ hjd hyx
    have hlate := hd j
    change σ 1 j + 1 + z ≤ dueDate (jobs, y, z) j + y at hlate
    have hc : (σ 1 j).size ≤ x.length + 2 :=
      (Nat.size_le_size (show σ 1 j ≤ dueDate (jobs, y, z) j + y by omega)).trans hz
    obtain ⟨ha, hb⟩ := hs.2.1 j
    have hj : j.val < jobs.length := j.isLt
    exact ⟨(size_le_self j.val).trans (by omega),
      (Nat.size_le_size (show σ 0 j ≤ σ 1 j by omega)).trans hc,
      (Nat.size_le_size (show ρ j ≤ σ 1 j by omega)).trans hc,
      (Nat.size_le_size hb).trans hc, hc⟩

end Helpers

/-- **F2;R1|p_ij=1;t_i;r_i|L_max belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem robotFlowShopUnitReleaseLateness_mem_NP :
    robotFlowShopUnitReleaseLatenessDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.X * (18 * (Polynomial.X + 2) + 9), verify, polyVerify, fun x => ?_⟩
  cases hx : BitstringEncoding.bitDecode (α := Instance) x with
  | none => simp [robotFlowShopUnitReleaseLatenessDec, hx, verify]
  | some i =>
    simp only [robotFlowShopUnitReleaseLatenessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hf, σ, ρ, hs, hr, hd⟩
      refine ⟨BitstringEncoding.bitEncode (scheduleRows i σ ρ), ?_, ?_⟩
      · simpa using certificateLength hx hs hd
      · simpa [verify, hx] using check_of_schedule hx hf hs hr hd
    · rintro ⟨w, -, hw⟩
      cases h : BitstringEncoding.bitDecode (α := List Row) w with
      | none => simp [verify, hx, h] at hw
      | some ss => exact schedule_of_check hx h (by simpa [verify, hx, h] using hw)

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLateness
