/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobsDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# The single-robot unit flow shop with weighted late jobs belongs to NP

`robotFlowShopUnitWeightedLateJobs_mem_NP` uses a certificate of bounded start times,
transport end times, and the sum of the weights of the late jobs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobs

open RobotFlowShopUnitWeightedTardiness

section Helpers

open BitstringEncoding Computability ComplexityTheory
open ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)
open Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev InstanceData := RobotFlowShopUnitWeightedTardinessInstance
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev Certificate := List Row × List ℕ × ℕ

/-- Count occupied slots strictly before a time. -/
private def compressedTime (occupied : Finset ℕ) (s : ℕ) : ℕ :=
  (occupied.filter (· < s)).card

private theorem compressedTime_le (occupied : Finset ℕ) (s : ℕ) :
    compressedTime occupied s ≤ s := by
  simpa [compressedTime] using Finset.card_le_card
    (show occupied.filter (· < s) ⊆ Finset.range s by
      intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)

private theorem compressedTime_separates {occupied : Finset ℕ} {s d u : ℕ}
    (hslots : Finset.Ico s (s + d) ⊆ occupied) (h : s + d ≤ u) :
    compressedTime occupied s + d ≤ compressedTime occupied u := by
  let early := occupied.filter (· < s)
  let slots := Finset.Ico s (s + d)
  have hd : Disjoint early slots := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk hl
    exact (Nat.not_lt_of_ge (Finset.mem_Ico.mp hl).1) (Finset.mem_filter.mp hk).2
  have hsub : early ∪ slots ⊆ occupied.filter (· < u) := by
    intro k hk
    rcases Finset.mem_union.mp hk with hk | hk
    · obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hmem, by omega⟩
    · exact Finset.mem_filter.mpr
        ⟨hslots hk, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 h⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, Nat.card_Ico, Nat.add_sub_cancel_left] at hc
  exact hc

private theorem boundedSchedule {i : InstanceData}
    (hf : RobotFlowShopUnitWeightedLateJobsFeasible i) :
    ∃ σ : Fin 2 → Job i → ℕ, ∃ ρ : Job i → ℕ,
      IsUnitRobotFlowShopSchedule (transportTime i) σ ρ ∧
      (∑ j ∈ Finset.univ.filter (fun j => dueDate i j < σ 1 j + 1), weight i j) ≤ i.2 ∧
      (∀ m j, σ m j ≤ ∑ k, (transportTime i k + 2)) ∧
      (∀ j, ρ j ≤ ∑ k, (transportTime i k + 2)) := by
  obtain ⟨σ, ρ, hs, hcost⟩ := hf
  obtain ⟨⟨hmachines, _⟩, hprecedence, hrobot⟩ := hs
  let slots (j : Job i) :=
    (Finset.Ico (σ 0 j) (σ 0 j + 1) ∪ Finset.Ico (σ 1 j) (σ 1 j + 1)) ∪
      Finset.Ico (ρ j) (ρ j + transportTime i j)
  let occupied := Finset.univ.biUnion slots
  let time := compressedTime occupied
  have hcard : occupied.card ≤ ∑ j, (transportTime i j + 2) := by
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro j _
    dsimp only [slots]
    have h := Finset.card_union_le
      (Finset.Ico (σ 0 j) (σ 0 j + 1) ∪ Finset.Ico (σ 1 j) (σ 1 j + 1))
      (Finset.Ico (ρ j) (ρ j + transportTime i j))
    have h' := Finset.card_union_le
      (Finset.Ico (σ 0 j) (σ 0 j + 1)) (Finset.Ico (σ 1 j) (σ 1 j + 1))
    simp only [Nat.card_Ico, Nat.add_sub_cancel_left] at h h'
    omega
  have hmachineSlots (m : Fin 2) (j : Job i) :
      Finset.Ico (σ m j) (σ m j + 1) ⊆ occupied := by
    intro k hk
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
    have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hk)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hk)
  have hrobotSlots (j : Job i) :
      Finset.Ico (ρ j) (ρ j + transportTime i j) ⊆ occupied := by
    intro k hk
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_right _ hk⟩
  have hfirst (j : Job i) : time (σ 0 j) + 1 ≤ time (ρ j) :=
    compressedTime_separates (hmachineSlots 0 j) (hprecedence j).1
  have hsecond (j : Job i) : time (ρ j) + transportTime i j ≤ time (σ 1 j) :=
    compressedTime_separates (hrobotSlots j) (hprecedence j).2
  have htime (s : ℕ) : time s ≤ ∑ j, (transportTime i j + 2) :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hcard
  refine ⟨fun m j => time (σ m j), fun j => time (ρ j), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_,
    fun m j => htime (σ m j), fun j => htime (ρ j)⟩
  · intro m
    refine ⟨?_, fun j k h => ?_⟩
    swap
    · change time (σ m k) < time (σ m j) at h
      exact Nat.succ_le_of_lt h
    intro j k he
    apply (hmachines m).1
    rcases lt_trichotomy (σ m j) (σ m k) with h | h | h
    · have := compressedTime_separates (hmachineSlots m j) (by omega : σ m j + 1 ≤ σ m k)
      change time (σ m j) = time (σ m k) at he
      change time (σ m j) + 1 ≤ time (σ m k) at this
      omega
    · exact h
    · have := compressedTime_separates (hmachineSlots m k) (by omega : σ m k + 1 ≤ σ m j)
      change time (σ m j) = time (σ m k) at he
      change time (σ m k) + 1 ≤ time (σ m j) at this
      omega
  · intro j
    dsimp only
    have := hfirst j
    have := hsecond j
    omega
  · exact fun j => ⟨hfirst j, hsecond j⟩
  · intro j k hjk
    exact (hrobot j k hjk).imp (compressedTime_separates (hrobotSlots j))
      (compressedTime_separates (hrobotSlots k))
  · refine le_trans (Finset.sum_le_sum_of_subset ?_) hcost
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have := compressedTime_le occupied (σ 1 j)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change dueDate i j < time (σ 1 j) + 1 at hj'
      change time (σ 1 j) ≤ σ 1 j at this
      omega⟩

/-- Encode a list of summands and a target for the subset-sum verifier, selecting every summand. -/
private def sumTest (xs target : List Bool) : Bool :=
  SSVerify.ssCheck (delimit (normalizeNat target) ++ xs) (marks [true] xs)

private theorem polySumTest {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun s => sumTest (f s) (g s) := by
  exact (polyPair
    (polyPack (hg.comp isPolyTime_normalizeNat) hf)
    (hf.comp (polyBlocks [] (fun _ => []) (fun _ => [true])))).comp isPolyTime_ssCheck

private theorem pick_replicate (xs : List ℕ) :
    SSVerify.pick xs (List.replicate xs.length true) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [SSVerify.pick, List.replicate_succ, ih]

private theorem listNat_encode (as : List ℕ) :
    bitEncode as = as.flatMap (fun a => delimit (encodeNat a)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change delimit (encodeNat a) ++ bitEncode as = _
    rw [List.flatMap_cons, ih]

private theorem encodeSS_eq (as : List ℕ) (t : ℕ) :
    encodeSS as t = delimit (encodeNat t) ++ bitEncode as := by
  rw [encodeSS, listNat_encode]

private theorem sumTest_encode (as : List ℕ) (target : List Bool) :
    sumTest (bitEncode as) target = true ↔ as.sum = decodeNat target := by
  unfold sumTest
  rw [normalizeNat_eq_encode_decode]
  have he : bitEncode as = ((as.map encodeNat).map delimit).flatten := rfl
  rw [← encodeSS_eq, SSVerify.ssCheck_encode, he, marks_frames]
  simp [pick_replicate]

private theorem sumTest_sound {xs target : List Bool} {as : List ℕ}
    (hd : bitDecode xs = some as) (h : sumTest xs target = true) :
    as.sum = decodeNat target := by
  have htest := h
  unfold sumTest SSVerify.ssCheck at h
  split at h
  · rename_i zs t ht
    have he := SSVerify.decodeSS_eq_some.mp ht
    rw [encodeSS_eq] at he
    have htail := congrArg afterFrame he
    have hx : xs = bitEncode zs := by
      change afterFrame (delimit (encodeNat t) ++ bitEncode zs) =
        afterFrame (delimit (normalizeNat target) ++ xs) at htail
      simpa only [afterFrame_delimit] using htail.symm
    rw [hx, bitDecode_bitEncode, Option.some.injEq] at hd
    subst zs
    rw [hx] at htest
    exact (sumTest_encode as target).mp htest
  · contradiction

private def addTest (a b c : List Bool) : Bool :=
  sumTest (delimit (normalizeNat a) ++ delimit (normalizeNat b)) c

private theorem polyAddTest {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => addTest (a s) (b s) (c s) :=
  polySumTest
    (polyPack (ha.comp isPolyTime_normalizeNat)
      ((hb.comp isPolyTime_normalizeNat).comp polyDelimit)) hc

private theorem addTest_spec (a b c : List Bool) :
    addTest a b c = true ↔ decodeNat a + decodeNat b = decodeNat c := by
  unfold addTest
  rw [normalizeNat_eq_encode_decode, normalizeNat_eq_encode_decode]
  have he : bitEncode [decodeNat a, decodeNat b] =
      delimit (encodeNat (decodeNat a)) ++ delimit (encodeNat (decodeNat b)) := by
    simp only [listNat_encode, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [← he, sumTest_encode]
  simp

private def fld (n : ℕ) (s : List Bool) : List Bool := firstFrame ((afterFrame^[n]) s)

private theorem polyFld (n : ℕ) : IsPolyTime (fld n) := by
  induction n with
  | zero => exact polyFirstFrame
  | succ n ih =>
    change IsPolyTime (fun s => firstFrame ((afterFrame^[n + 1]) s))
    simp_rw [Function.iterate_succ_apply]
    exact polyAfterFrame.comp ih

private theorem polyRest (n : ℕ) : IsPolyTime (afterFrame^[n]) := by
  induction n with
  | zero =>
    have h : scan (fun (_ : Unit) (b : Bool) => ((), [b])) (fun _ => []) () = id := by
      funext bs
      induction bs with
      | nil => rfl
      | cons b bs ih => simp [scan, ih]
    change IsPolyTime (id : List Bool → List Bool)
    rw [← h]
    exact polyScan _ _ _
  | succ n ih =>
    change IsPolyTime (fun s => (afterFrame^[n + 1]) s)
    simp_rw [Function.iterate_succ_apply]
    exact polyAfterFrame.comp ih

private def leTest (a b : List Bool) : Bool := !(decide (decodeNat b < decodeNat a))

private theorem polyLe {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => leTest (a s) (b s) :=
  polyNotB (polyNatLt hb ha)

private theorem leTest_spec (a b : List Bool) :
    leTest a b = true ↔ decodeNat a ≤ decodeNat b := by
  simp [leTest]

/-- The final field of a row is the job's contribution to the objective. -/
private def contribution (row : List Bool) : List Bool := (afterFrame^[5]) row

private def localTest (job row : List Bool) : Bool :=
  decide (0 < decodeNat (fld 0 row)) &&
    decide (decodeNat (fld 1 row) < decodeNat (fld 2 row)) &&
    addTest (fld 2 row) (fld 0 job) (fld 4 row) &&
    leTest (fld 4 row) (fld 3 row) &&
    decide (decodeNat (contribution row) =
      if decodeNat (fld 1 job) ≤ decodeNat (fld 3 row) then
        decodeNat ((afterFrame^[2]) job) else 0)

private theorem polyLocalTest :
    IsPolyTime fun s => localTest (firstFrame s) (afterFrame s) := by
  have j := polyFirstFrame
  have r := polyAfterFrame
  have f (n : ℕ) := r.comp (polyFld n)
  have g (n : ℕ) := j.comp (polyFld n)
  have c := r.comp (polyRest 5)
  have hcost := polyIteB (polyLe (g 1) (f 3))
    (polyNatEq c (j.comp (polyRest 2))) (polyNatEq c (polyConst []))
  have hl := combine Bool.and (polyNatLt (polyConst []) (f 0)) (polyNatLt (f 1) (f 2))
  have h := combine Bool.and (combine Bool.and (combine Bool.and hl
    (polyAddTest (f 2) (g 0) (f 4))) (polyLe (f 4) (f 3))) hcost
  convert h using 2 with s
  simp only [localTest, Function.comp_apply, contribution]
  by_cases hs : decodeNat (fld 1 (firstFrame s)) ≤ decodeNat (fld 3 (afterFrame s))
  · simp [leTest, Nat.not_lt.mpr hs, hs, show decodeNat [] = 0 from rfl]
  · simp [leTest, Nat.lt_of_not_ge hs, hs, show decodeNat [] = 0 from rfl]

private def pairTest (a b : List Bool) : Bool :=
  decide (decodeNat (fld 0 a) = decodeNat (fld 0 b)) ||
    (!(decide (decodeNat (fld 1 a) = decodeNat (fld 1 b))) &&
     !(decide (decodeNat (fld 3 a) = decodeNat (fld 3 b))) &&
     (leTest (fld 4 a) (fld 2 b) || leTest (fld 4 b) (fld 2 a)))

private theorem polyPairTest :
    IsPolyTime fun s => pairTest (firstFrame s) (afterFrame s) := by
  have a (n : ℕ) := polyFirstFrame.comp (polyFld n)
  have b (n : ℕ) := polyAfterFrame.comp (polyFld n)
  exact combine Bool.or (polyNatEq (a 0) (b 0))
    (combine Bool.and (combine Bool.and (polyNotB (polyNatEq (a 1) (b 1)))
      (polyNotB (polyNatEq (a 3) (b 3))))
      (combine Bool.or (polyLe (a 4) (b 2)) (polyLe (b 4) (a 2))))

private def nextTest (a b : List Bool) : Bool :=
  decide (decodeNat (fld 0 b) = 0) || addTest (fld 0 a) [true] (fld 0 b)

private theorem polyNextTest :
    IsPolyTime fun s => nextTest (firstFrame s) (afterFrame s) :=
  combine Bool.or (polyNatEq (polyAfterFrame.comp (polyFld 0)) (polyConst []))
    (polyAddTest (polyFirstFrame.comp (polyFld 0)) (polyConst [true])
      (polyAfterFrame.comp (polyFld 0)))

private def costTest (a b : List Bool) : Bool :=
  decide (decodeNat (contribution a) = decodeNat b)

private def dummy : Row := (0, 0, 0, 0, 0, 0)

private def nextRows (rows : List Bool) : List Bool :=
  afterFrame rows ++ if rows.isEmpty then [] else bitEncode [dummy]

private theorem polyNextRows : IsPolyTime nextRows :=
  polyAppend polyAfterFrame (polyIte polyIsEmpty (polyConst []) (polyConst (bitEncode [dummy])))

private def checkRaw (x w : List Bool) : Bool :=
  let jobs := firstFrame x
  let rows := firstFrame w
  let costs := firstFrame (afterFrame w)
  let total := afterFrame (afterFrame w)
  all2 (fun _ => localTest) [] jobs rows &&
    all2 (fun _ => nextTest) [] rows (nextRows rows) &&
    allF (fun rs a => allF pairTest a rs) rows rows &&
    all2 (fun _ => costTest) [] rows costs &&
    sumTest costs total &&
    leTest total (afterFrame x)

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := InstanceData) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have jobs := hx.comp polyFirstFrame
  have rows := hw.comp polyFirstFrame
  have rest := hw.comp polyAfterFrame
  have costs := rest.comp polyFirstFrame
  have total := rest.comp polyAfterFrame
  have none := polyConst []
  have hlocal := polyAll2 (P := fun _ => localTest) (polyAfterFrame.comp polyLocalTest)
    none jobs rows
  have hnext := polyAll2 (P := fun _ => nextTest) (polyAfterFrame.comp polyNextTest) none rows
    (rows.comp polyNextRows)
  have hpair := polyAllF (P := fun rs a => allF pairTest a rs)
    (polyAllF polyPairTest polyAfterFrame polyFirstFrame) rows rows
  have hcost := polyAll2 (P := fun _ => costTest)
    (polyNatEq ((polyAfterFrame.comp polyFirstFrame).comp (polyRest 5))
      (polyAfterFrame.comp polyAfterFrame)) none rows costs
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hlocal hnext) hpair) hcost) (polySumTest costs total))
    (polyLe total (hx.comp polyAfterFrame))
  have hn := polyDecodable_nat
  have hi : PolyDecodable InstanceData :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hn))) hn
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn
      (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn))))))
      (polyDecodable_prod (polyDecodable_list hn) hn)
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) h) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, checkRaw, nextRows]

private def rowIndex (r : Row) := r.1
private def firstStart (r : Row) := r.2.1
private def robotStart (r : Row) := r.2.2.1
private def secondStart (r : Row) := r.2.2.2.1
private def robotEnd (r : Row) := r.2.2.2.2.1
private def lateWeight (r : Row) := r.2.2.2.2.2

private theorem decodeNat_of_decode {s : List Bool} {n : ℕ}
    (h : bitDecode s = some n) : decodeNat s = n :=
  Option.some.inj h

private theorem rowFields {s : List Bool} {r : Row} (h : bitDecode s = some r) :
    decodeNat (fld 0 s) = rowIndex r ∧ decodeNat (fld 1 s) = firstStart r ∧
    decodeNat (fld 2 s) = robotStart r ∧ decodeNat (fld 3 s) = secondStart r ∧
    decodeNat (fld 4 s) = robotEnd r ∧ decodeNat (contribution s) = lateWeight r := by
  obtain ⟨h0, h⟩ := decode_pair_fields h
  obtain ⟨h1, h⟩ := decode_pair_fields h
  obtain ⟨h2, h⟩ := decode_pair_fields h
  obtain ⟨h3, h⟩ := decode_pair_fields h
  obtain ⟨h4, h5⟩ := decode_pair_fields h
  exact ⟨decodeNat_of_decode h0, decodeNat_of_decode h1, decodeNat_of_decode h2,
    decodeNat_of_decode h3, decodeNat_of_decode h4, decodeNat_of_decode h5⟩

private abbrev Local (job : ℕ × ℕ × ℕ) (r : Row) : Prop :=
  0 < rowIndex r ∧ firstStart r < robotStart r ∧ robotStart r + job.1 = robotEnd r ∧
    robotEnd r ≤ secondStart r ∧
    lateWeight r = if job.2.1 ≤ secondStart r then job.2.2 else 0

private def Compatible (a b : Row) : Prop :=
  rowIndex a = rowIndex b ∨
    firstStart a ≠ firstStart b ∧ secondStart a ≠ secondStart b ∧
      (robotEnd a ≤ robotStart b ∨ robotEnd b ≤ robotStart a)

private def Next (a b : Row) : Prop :=
  rowIndex b = 0 ∨ rowIndex a + 1 = rowIndex b

private theorem localTest_eq {a b : List Bool} {job : ℕ × ℕ × ℕ} {r : Row}
    (ha : bitDecode a = some job) (hb : bitDecode b = some r) :
    localTest a b = decide (0 < rowIndex r ∧ firstStart r < robotStart r ∧
      robotStart r + job.1 = robotEnd r ∧ robotEnd r ≤ secondStart r ∧
      lateWeight r = if job.2.1 ≤ secondStart r then job.2.2 else 0) := by
  obtain ⟨h0, h⟩ := decode_pair_fields ha
  obtain ⟨h1, h2⟩ := decode_pair_fields h
  obtain ⟨i, a, r', b, e, w⟩ := rowFields hb
  apply Bool.eq_iff_iff.mpr
  simp only [localTest, Bool.and_eq_true, decide_eq_true_eq, addTest_spec, leTest_spec,
    i, a, r', b, e, w]
  simp only [show decodeNat (fld 0 _) = job.1 from decodeNat_of_decode h0,
    show decodeNat (fld 1 _) = job.2.1 from decodeNat_of_decode h1,
    show decodeNat ((afterFrame^[2]) _) = job.2.2 from decodeNat_of_decode h2, and_assoc]

private theorem pairTest_eq {a b : List Bool} {r s : Row}
    (ha : bitDecode a = some r) (hb : bitDecode b = some s) :
    pairTest a b = decide (rowIndex r = rowIndex s ∨
      firstStart r ≠ firstStart s ∧ secondStart r ≠ secondStart s ∧
        (robotEnd r ≤ robotStart s ∨ robotEnd s ≤ robotStart r)) := by
  obtain ⟨i, a₁, a₂, a₃, a₄, _⟩ := rowFields ha
  obtain ⟨j, b₁, b₂, b₃, b₄, _⟩ := rowFields hb
  apply Bool.eq_iff_iff.mpr
  simp [pairTest, leTest_spec, i, j, a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄, and_assoc]

private theorem nextTest_eq {a b : List Bool} {r s : Row}
    (ha : bitDecode a = some r) (hb : bitDecode b = some s) :
    nextTest a b = decide (rowIndex s = 0 ∨ rowIndex r + 1 = rowIndex s) := by
  apply Bool.eq_iff_iff.mpr
  simp [nextTest, addTest_spec, (rowFields ha).1, (rowFields hb).1,
    show decodeNat [true] = 1 from rfl]

private theorem costTest_eq {a b : List Bool} {r : Row} {n : ℕ}
    (ha : bitDecode a = some r) (hb : bitDecode b = some n) :
    costTest a b = decide (lateWeight r = n) := by
  rw [costTest, (rowFields ha).2.2.2.2.2, decodeNat_of_decode hb]

/-- Shift a list by one position, with a distinguished last row. -/
private def successors (rows : List Row) : List Row :=
  match rows with
  | [] => []
  | _ :: rs => rs ++ [dummy]

private theorem framed_mapM {α : Type} [BitstringEncoding α] (bs : List (List Bool)) :
    bitDecode (α := List α) ((bs.map delimit).flatten) = bs.mapM bitDecode := by
  change (undelimitBlocks ((bs.map delimit).flatten)).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some]

private theorem nextRows_decode {raw : List Bool} {rows : List Row}
    (h : bitDecode raw = some rows) : bitDecode (nextRows raw) = some (successors rows) := by
  change (undelimitBlocks raw).bind (List.mapM bitDecode) = _ at h
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hbs]
  cases bs with
  | nil =>
    simp at hm
    subst rows
    rfl
  | cons b bs =>
    simp only [List.map_cons, List.flatten_cons]
    have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
      cases b <;> rfl
    rw [nextRows, ite_eq_right (by simp [hne]), afterFrame_delimit]
    have he : (bs.map delimit).flatten ++ bitEncode [dummy] =
        (((bs ++ [bitEncode dummy]).map delimit).flatten) := by
      simp [show bitEncode [dummy] = delimit (bitEncode dummy) from rfl]
    rw [he, framed_mapM, List.mapM_append]
    cases hb : bitDecode (α := Row) b <;>
      cases ht : bs.mapM (bitDecode (α := Row)) <;> simp [List.mapM_cons, hb, ht] at hm
    subst rows
    simp [successors]

private theorem zip_all_iff {α β : Type} {as : List α} {bs : List β}
    (h : as.length = bs.length) {p : α → β → Bool} :
    ((as.zip bs).all (fun q => p q.1 q.2) = true) ↔
      ∀ (j : Fin as.length), p as[j.val] (bs[j.val]'(h ▸ j.isLt)) = true := by
  rw [List.all_eq_true]
  have hz : (as.zip bs).length = as.length := by simp [h]
  constructor
  · intro ht j
    have hj : j.val < (as.zip bs).length := hz.symm ▸ j.isLt
    have ht := ht (as.zip bs)[j.val] (List.getElem_mem hj)
    simpa only [List.getElem_zip] using ht
  · intro ht q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    simpa only [List.getElem_zip] using ht ⟨j, hz ▸ hj⟩

private theorem length_successors (rs : List Row) : (successors rs).length = rs.length := by
  cases rs <;> simp [successors]

private theorem successors_get {rs : List Row} {j : ℕ} (hj : j + 1 < rs.length) :
    (successors rs)[j]'(by rw [length_successors]; omega) = rs[j + 1] := by
  cases rs with
  | nil => simp at hj
  | cons r rs =>
    simp only [List.length_cons] at hj
    change (rs ++ [dummy])[j]'(by simp; omega) = rs[j]'(by omega)
    rw [List.getElem_append_left (by omega : j < rs.length)]

private theorem successors_last {rs : List Row} {j : ℕ}
    (hj : j < rs.length) (h : j + 1 = rs.length) :
    (successors rs)[j]'(by rwa [length_successors]) = dummy := by
  cases rs with
  | nil => simp at hj
  | cons r rs =>
    have he : j = rs.length := by simp at h; omega
    subst j
    simp [successors]

private theorem index_injective {rs : List Row}
    (hpos : ∀ j : Fin rs.length, 0 < rowIndex rs[j])
    (hnext : ∀ j : Fin rs.length,
      Next rs[j.val] ((successors rs)[j.val]'(by rw [length_successors]; exact j.isLt))) :
    Function.Injective (fun j : Fin rs.length => rowIndex rs[j]) := by
  have hstep (j : ℕ) (hj : j + 1 < rs.length) :
      rowIndex (rs[j]'(by omega)) + 1 = rowIndex rs[j + 1] := by
    have h := hnext ⟨j, by omega⟩
    change Next (rs[j]'(by omega))
      ((successors rs)[j]'(by rw [length_successors]; omega)) at h
    rw [successors_get hj] at h
    exact h.resolve_left (Nat.ne_of_gt (hpos ⟨j + 1, hj⟩))
  have hstrict (j k : ℕ) (hk : k < rs.length) (hjk : j < k) :
      rowIndex (rs[j]'(by omega)) < rowIndex rs[k] := by
    induction k with
    | zero => omega
    | succ k ih =>
      have he := hstep k hk
      by_cases h : j = k
      · subst j
        omega
      · have hh := ih (by omega) (by omega)
        omega
  intro j k h
  apply Fin.ext
  rcases lt_trichotomy j.val k.val with hjk | hjk | hjk
  · exact (ne_of_lt (hstrict _ _ k.isLt hjk) h).elim
  · exact hjk
  · exact (ne_of_lt (hstrict _ _ j.isLt hjk) h.symm).elim

/-- The verifier's mathematical conditions on decoded certificates. -/
private def Checks (i : InstanceData) (c : Certificate) : Prop :=
  let (rows, costs, total) := c
  (∃ h : i.1.length = rows.length, ∀ j : Job i, Local (i.1.get j) (rows[j.val]'(h ▸ j.isLt))) ∧
  (∀ j : Fin rows.length,
    Next rows[j.val] ((successors rows)[j.val]'(by rw [length_successors]; exact j.isLt))) ∧
  (∀ a ∈ rows, ∀ b ∈ rows, Compatible a b) ∧
  (∃ h : rows.length = costs.length,
    ∀ j : Fin rows.length, lateWeight rows[j.val] = costs[j.val]'(h ▸ j.isLt)) ∧
  costs.sum = total ∧ total ≤ i.2

private theorem zip_decide_iff {α β : Type} {as : List α} {bs : List β}
    (p : α → β → Prop) [∀ a b, Decidable (p a b)] :
    (as.length = bs.length ∧ (as.zip bs).all (fun q => decide (p q.1 q.2)) = true) ↔
      ∃ h : as.length = bs.length, ∀ j : Fin as.length, p as[j.val] (bs[j.val]'(by omega)) := by
  constructor
  · rintro ⟨h, ht⟩
    exact ⟨h, fun j => of_decide_eq_true ((zip_all_iff (p := fun a b => decide (p a b)) h).mp ht j)⟩
  · rintro ⟨h, ht⟩
    exact ⟨h, (zip_all_iff (p := fun a b => decide (p a b)) h).mpr (fun j => decide_eq_true (ht j))⟩

private theorem checkRaw_spec {x w : List Bool} {i : InstanceData} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    (checkRaw x w = true → Checks i c) ∧
    (w = bitEncode c → Checks i c → checkRaw x w = true) := by
  obtain ⟨js, bound⟩ := i
  obtain ⟨rs, cs, total⟩ := c
  obtain ⟨hjs, hk⟩ := decode_pair_fields hx
  obtain ⟨hrs, h⟩ := decode_pair_fields hw
  obtain ⟨hcs, ht⟩ := decode_pair_fields h
  have he := all2_decode (P := fun _ => localTest) (c := []) hjs hrs
    (fun _ _ _ _ => localTest_eq)
  have hn := all2_decode (P := fun _ => nextTest) (c := []) hrs (nextRows_decode hrs)
    (fun _ _ _ _ => nextTest_eq)
  have hc := all2_decode (P := fun _ => costTest) (c := []) hrs hcs (fun _ _ _ _ => costTest_eq)
  have hp := allF_decode (P := fun rows a => allF pairTest a rows)
    (c := firstFrame w) hrs (fun _ _ ha => allF_decode hrs (fun _ _ => pairTest_eq ha))
  simp only [checkRaw, he, hn, hc, hp, Bool.and_eq_true, decide_eq_true_eq,
    leTest_spec, decodeNat_of_decode ht, decodeNat_of_decode hk, Checks]
  have hn' : (rs.length = (successors rs).length ∧
      (rs.zip (successors rs)).all
        (fun q => decide (rowIndex q.2 = 0 ∨ rowIndex q.1 + 1 = rowIndex q.2)) = true) ↔
      ∀ j : Fin rs.length,
        Next rs[j.val] ((successors rs)[j.val]'(by rw [length_successors]; exact j.isLt)) := by
    simp only [length_successors, true_and]
    rw [zip_all_iff (p := fun a b => decide (rowIndex b = 0 ∨ rowIndex a + 1 = rowIndex b))
      (length_successors rs).symm]
    simp only [decide_eq_true_eq, Next]
  have hcost := zip_decide_iff (as := rs) (bs := cs) (fun a b => lateWeight a = b)
  constructor
  · rintro ⟨⟨⟨⟨⟨hl, hn⟩, hp⟩, hc⟩, hs⟩, hk⟩
    exact ⟨(zip_decide_iff _).mp hl, hn'.mp hn, by simpa [Compatible, List.all_eq_true] using hp,
      hcost.mp hc, (sumTest_sound hcs hs).trans (decodeNat_of_decode ht), hk⟩
  · rintro rfl ⟨hl, hn, hp, hc, hs, hk⟩
    refine ⟨⟨⟨⟨⟨(zip_decide_iff _).mpr hl, hn'.mpr hn⟩,
      by simpa [Compatible, List.all_eq_true] using hp⟩, hcost.mpr hc⟩, ?_⟩, hk⟩
    change sumTest (firstFrame (afterFrame (delimit (bitEncode rs) ++
      (delimit (bitEncode cs) ++ bitEncode total)))) (afterFrame (afterFrame
        (delimit (bitEncode rs) ++ (delimit (bitEncode cs) ++ bitEncode total)))) = true
    simpa only [firstFrame_delimit, afterFrame_delimit, sumTest_encode,
      BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using hs

private theorem late_sum {i : InstanceData} (s : Job i → ℕ) :
    (∑ j, if dueDate i j ≤ s j then weight i j else 0) =
      ∑ j ∈ Finset.univ.filter (fun j => dueDate i j < s j + 1), weight i j := by
  rw [Finset.sum_filter]
  simp only [Nat.lt_succ_iff]

private theorem checks_sound {i : InstanceData} {c : Certificate} (h : Checks i c) :
    RobotFlowShopUnitWeightedLateJobsFeasible i := by
  obtain ⟨rs, cs, total⟩ := c
  obtain ⟨⟨hlen, hlocal⟩, hnext, hpair, ⟨hclen, hcost⟩, hsum, htotal⟩ := h
  let r (j : Job i) : Row := rs[j.val]'(hlen ▸ j.isLt)
  let s (m : Fin 2) (j : Job i) := if m = 0 then firstStart (r j) else secondStart (r j)
  let ρ (j : Job i) := robotStart (r j)
  have hl (j : Job i) :
      0 < rowIndex (r j) ∧ firstStart (r j) < ρ j ∧
        ρ j + transportTime i j = robotEnd (r j) ∧ robotEnd (r j) ≤ secondStart (r j) ∧
        lateWeight (r j) = if dueDate i j ≤ secondStart (r j) then weight i j else 0 :=
    hlocal j
  have hpos (j : Fin rs.length) : 0 < rowIndex rs[j] :=
    (hlocal ⟨j.val, hlen.symm ▸ j.isLt⟩).1
  have hinj := index_injective hpos hnext
  have hs0 (j : Job i) : s 0 j = firstStart (r j) := rfl
  have hs1 (j : Job i) : s 1 j = secondStart (r j) := rfl
  have hr (j k : Job i) (hjk : j ≠ k) :
      firstStart (r j) ≠ firstStart (r k) ∧ secondStart (r j) ≠ secondStart (r k) ∧
        (robotEnd (r j) ≤ ρ k ∨ robotEnd (r k) ≤ ρ j) := by
    have hc := hpair (r j) (List.getElem_mem (hlen ▸ j.isLt))
      (r k) (List.getElem_mem (hlen ▸ k.isLt))
    apply hc.resolve_left
    intro he
    have h' := @hinj ⟨j.val, hlen ▸ j.isLt⟩ ⟨k.val, hlen ▸ k.isLt⟩ he
    exact hjk (Fin.ext (congrArg (fun k : Fin rs.length => k.val) h'))
  refine ⟨s, ρ, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro m
    refine ⟨?_, fun j k h => ?_⟩
    swap
    · change s m k + 1 ≤ s m j
      omega
    intro j k he
    by_contra hd
    have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with rfl | rfl
    · exact (hr j k hd).1 (by simpa only [hs0] using he)
    · exact (hr j k hd).2.1 (by simpa only [hs1] using he)
  · intro j
    rw [hs0, hs1]
    obtain ⟨_, h₁, h₂, h₃, _⟩ := hl j
    omega
  · intro j
    rw [hs0, hs1]
    obtain ⟨_, h₁, h₂, h₃, _⟩ := hl j
    omega
  · intro j k hjk
    rw [(hl j).2.2.1, (hl k).2.2.1]
    exact (hr j k hjk).2.2
  · rw [← late_sum (s 1)]
    have he : cs = List.ofFn (fun j : Job i => if dueDate i j ≤ s 1 j then weight i j else 0) := by
      apply List.ext_getElem
      · simpa using (hlen.trans hclen).symm
      · intro j hj _
        have jlt : j < i.1.length := (hlen.trans hclen).symm ▸ hj
        rw [List.getElem_ofFn]
        exact (hcost ⟨j, hclen.symm ▸ hj⟩).symm.trans (hl ⟨j, jlt⟩).2.2.2.2
    rw [he, List.sum_ofFn] at hsum
    exact hsum.le.trans htotal

private def jobCost (i : InstanceData) (σ : Fin 2 → Job i → ℕ) (j : Job i) : ℕ :=
  if dueDate i j ≤ σ 1 j then weight i j else 0

private def scheduleRow (i : InstanceData) (σ : Fin 2 → Job i → ℕ) (ρ : Job i → ℕ)
    (j : Job i) : Row :=
  (j.val + 1, σ 0 j, ρ j, σ 1 j, ρ j + transportTime i j, jobCost i σ j)

private def certificate (i : InstanceData) (σ : Fin 2 → Job i → ℕ) (ρ : Job i → ℕ) :
    Certificate :=
  (List.ofFn (scheduleRow i σ ρ), List.ofFn (jobCost i σ), ∑ j, jobCost i σ j)

private theorem checks_complete {i : InstanceData} {σ : Fin 2 → Job i → ℕ} {ρ : Job i → ℕ}
    (h : IsUnitRobotFlowShopSchedule (transportTime i) σ ρ)
    (hcost : (∑ j ∈ Finset.univ.filter (fun j => dueDate i j < σ 1 j + 1), weight i j) ≤ i.2) :
    Checks i (certificate i σ ρ) := by
  let rs := List.ofFn (scheduleRow i σ ρ)
  have hlen : i.1.length = rs.length := List.length_ofFn.symm
  have hindex (j : Fin rs.length) : rowIndex rs[j.val] = j.val + 1 := by
    simp [rs, scheduleRow, rowIndex]
  refine ⟨⟨hlen, ?_⟩, ?_, ?_, ⟨by simp, ?_⟩, List.sum_ofFn, ?_⟩
  · intro j
    change Local (i.1.get j) ((List.ofFn (scheduleRow i σ ρ))[j.val]'(hlen ▸ j.isLt))
    rw [List.getElem_ofFn]
    exact ⟨Nat.zero_lt_succ _, Nat.lt_of_succ_le (h.2.1 j).1, rfl, (h.2.1 j).2, rfl⟩
  · intro j
    change Next rs[j.val] ((successors rs)[j.val]'(by rw [length_successors]; exact j.isLt))
    have hjl : j.val < rs.length := j.isLt
    by_cases hj : j.val + 1 < rs.length
    · right
      rw [successors_get hj, hindex j]
      exact (hindex ⟨j.val + 1, hj⟩).symm
    · left
      rw [successors_last hjl (by omega)]
      rfl
  · intro a ha b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
    by_cases hjk : j = k
    · exact Or.inl (congrArg (fun j => rowIndex (scheduleRow i σ ρ j)) hjk)
    · exact Or.inr ⟨fun he => hjk ((h.1.1 0).1 he), fun he => hjk ((h.1.1 1).1 he), h.2.2 j k hjk⟩
  · intro j
    simp [scheduleRow, lateWeight]
  · exact le_trans (late_sum (σ 1)).le hcost

private theorem decodedNat_size {s : List Bool} {n : ℕ} (h : bitDecode s = some n) :
    n.size ≤ s.length + 1 := by
  simpa [normalizeNat_eq_encode_decode, decodeNat_of_decode h] using length_normalizeNat_le s

private theorem decodedJob_size {s : List Bool} {a : ℕ × ℕ × ℕ}
    (h : bitDecode s = some a) : a.1.size ≤ s.length + 1 ∧ a.2.2.size ≤ s.length + 1 := by
  obtain ⟨t, r, ht, hd, hr⟩ := decoded_pair_parts h
  obtain ⟨d, w, hw, _, hdw⟩ := decoded_pair_parts hr
  have hs := congrArg List.length ht
  have hds := congrArg List.length hw
  simp only [List.length_append, length_delimit] at hs hds
  exact ⟨(decodedNat_size hd).trans (by omega), (decodedNat_size hdw).trans (by omega)⟩

private theorem input_bounds {x : List Bool} {i : InstanceData} (h : bitDecode x = some i) :
    i.1.length ≤ x.length ∧
    (∀ j : Job i, transportTime i j < 2 ^ (x.length + 1) ∧ weight i j < 2 ^ (x.length + 1)) := by
  obtain ⟨p, _, e, hp, _⟩ := decoded_pair_parts h
  have hpx : p.length ≤ x.length := by rw [e, List.length_append, length_delimit]; omega
  refine ⟨(decoded_list_length_le hp).trans hpx, ?_⟩
  intro j
  have hn (f : (ℕ × ℕ × ℕ) → ℕ) (hf : ∀ s a, bitDecode s = some a →
      (f a).size ≤ s.length + 1) : (f (i.1.get j)).size ≤ x.length + 1 := by
    have hl : (i.1.map (fun a => (f a).size - 1)).sum ≤ p.length :=
      sum_le_of_decode _ (fun s a ha => by have := hf s a ha; omega) hp
    have hm : (f (i.1.get j)).size - 1 ∈ i.1.map (fun a => (f a).size - 1) :=
      List.mem_map.mpr ⟨_, List.get_mem _ j, rfl⟩
    have := List.le_sum_of_mem hm
    omega
  exact ⟨Nat.size_le.mp (hn (·.1) (fun _ _ h => (decodedJob_size h).1)),
    Nat.size_le.mp (hn (·.2.2) (fun _ _ h => (decodedJob_size h).2))⟩

private theorem row_encode_length (r : Row) :
    (bitEncode r).length = 2 * (rowIndex r).size + 2 * (firstStart r).size +
      2 * (robotStart r).size + 2 * (secondStart r).size + 2 * (robotEnd r).size +
      (lateWeight r).size + 5 := by
  change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
    (delimit (bitEncode r.2.2.1) ++ (delimit (bitEncode r.2.2.2.1) ++
      (delimit (bitEncode r.2.2.2.2.1) ++ bitEncode r.2.2.2.2.2))))).length = _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
    rowIndex, firstStart, robotStart, secondStart, robotEnd, lateWeight]
  omega

private theorem list_encode_length {α : Type} [BitstringEncoding α] (xs : List α) (m : ℕ)
    (h : ∀ a ∈ xs, (bitEncode a).length ≤ m) :
    (bitEncode xs).length ≤ xs.length * (2 * m + 1) := by
  induction xs with
  | nil => simp; rfl
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change (delimit (bitEncode a) ++ bitEncode xs).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem certificate_short {x : List Bool} {i : InstanceData}
    (hi : bitDecode x = some i) {σ : Fin 2 → Job i → ℕ} {ρ : Job i → ℕ}
    (hs : IsUnitRobotFlowShopSchedule (transportTime i) σ ρ)
    (hb : ∀ m j, σ m j ≤ ∑ k, (transportTime i k + 2))
    (hr : ∀ j, ρ j ≤ ∑ k, (transportTime i k + 2)) :
    (bitEncode (certificate i σ ρ)).length ≤ 400 * (x.length + 1) ^ 2 := by
  obtain ⟨hn, hj⟩ := input_bounds hi
  let n := x.length
  let m := 2 * n + 3
  have hpow : (2 : ℕ) ^ (n + 2) = 2 ^ (n + 1) * 2 := pow_succ _ _
  have hp : 2 ≤ 2 ^ (n + 1) := by rw [pow_succ]; have := pow_pos (by decide : 0 < (2 : ℕ)) n; omega
  have ht (j : Job i) : transportTime i j + 2 ≤ 2 ^ (n + 2) := by
    have := (hj j).1
    change transportTime i j < 2 ^ (n + 1) at this
    omega
  have hc (j : Job i) : jobCost i σ j ≤ 2 ^ (n + 2) := by
    have hw := (hj j).2
    change weight i j < 2 ^ (n + 1) at hw
    unfold jobCost
    split <;> omega
  have hsum (f : Job i → ℕ) (h : ∀ j, f j ≤ 2 ^ (n + 2)) :
      (∑ j, f j) < 2 ^ m := by
    calc
      (∑ j, f j) ≤ ∑ _ : Job i, 2 ^ (n + 2) := Finset.sum_le_sum fun j _ => h j
      _ = i.1.length * 2 ^ (n + 2) := by simp
      _ ≤ 2 ^ n * 2 ^ (n + 2) := Nat.mul_le_mul_right _ (hn.trans Nat.lt_two_pow_self.le)
      _ < 2 ^ m := by
        rw [← pow_add, show m = (n + (n + 2)) + 1 by dsimp [m]; omega, pow_succ]
        have := pow_pos (by decide : 0 < (2 : ℕ)) (n + (n + 2))
        omega
  have hfit : ∀ v ≤ ∑ j, (transportTime i j + 2), v.size ≤ m :=
    fun _ hv => Nat.size_le.mpr (hv.trans_lt (hsum _ ht))
  have hcost (j : Job i) : (jobCost i σ j).size ≤ m := by
    apply Nat.size_le.mpr
    exact (Finset.single_le_sum (f := jobCost i σ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      : jobCost i σ j ≤ ∑ k, jobCost i σ k).trans_lt (hsum _ hc)
  have hrow (j : Job i) : (bitEncode (scheduleRow i σ ρ j)).length ≤ 11 * m + 5 := by
    rw [row_encode_length]
    have hidx : (j.val + 1).size ≤ m := by
      apply Nat.size_le.mpr
      have hlt := (show j.val + 1 ≤ i.1.length by omega).trans hn
      exact (hlt.trans_lt Nat.lt_two_pow_self).trans_le
        (Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega))
    have he := hfit _ ((hs.2.1 j).2.trans (hb 1 j))
    have h₀ := hfit _ (hb 0 j)
    have h₁ := hfit _ (hb 1 j)
    have hρ := hfit _ (hr j)
    have hw := hcost j
    dsimp only [scheduleRow, rowIndex, firstStart, robotStart, secondStart, robotEnd, lateWeight]
    omega
  have hrows := list_encode_length (List.ofFn (scheduleRow i σ ρ)) (11 * m + 5)
    (fun _ ha => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha; exact hrow j)
  have hcosts := list_nat_encode_length_le (List.ofFn (jobCost i σ)) m
    (fun _ ha => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha; exact hcost j)
  have htotal := Nat.size_le.mpr (hsum _ hc)
  simp only [List.length_ofFn] at hrows hcosts
  change (delimit (bitEncode (List.ofFn (scheduleRow i σ ρ))) ++
    (delimit (bitEncode (List.ofFn (jobCost i σ))) ++ bitEncode (∑ j, jobCost i σ j))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hlen := hrows.trans (Nat.mul_le_mul_right _ hn)
  have hclen := hcosts.trans (Nat.mul_le_mul_right _ hn)
  change _ ≤ 400 * (n + 1) ^ 2
  change _ ≤ n * (2 * (11 * m + 5) + 1) at hlen
  change _ ≤ n * (2 * m + 1) at hclen
  dsimp [m] at *
  nlinarith

private theorem membershipProof : robotFlowShopUnitWeightedLateJobsDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 400 * (Polynomial.X + 1) ^ 2, verify, polyVerify, ?_⟩
  classical
  intro x
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  cases hx : bitDecode (α := InstanceData) x with
  | none =>
    simp [robotFlowShopUnitWeightedLateJobsDec, verify, hx]
  | some i =>
    have hdec : robotFlowShopUnitWeightedLateJobsDec x = true ↔
        RobotFlowShopUnitWeightedLateJobsFeasible i := by
      simp only [robotFlowShopUnitWeightedLateJobsDec, hx, decide_eq_true_eq, WellFormed, true_and]
    rw [hdec]
    constructor
    · intro hf
      obtain ⟨σ, ρ, hs, hcost, hb, hr⟩ := boundedSchedule hf
      let c := certificate i σ ρ
      have hd : bitDecode (bitEncode c) = some c := bitDecode_bitEncode c
      refine ⟨bitEncode c, certificate_short hx hs hb hr, ?_⟩
      simpa only [verify, hx, hd, Option.isSome_some, Bool.true_and] using
        (checkRaw_spec hx hd).2 rfl (checks_complete hs hcost)
    · rintro ⟨w, _, hw⟩
      cases hd : bitDecode (α := Certificate) w with
      | none => simp [verify, hx, hd] at hw
      | some c =>
        have hcheck : checkRaw x w = true := by simpa [verify, hx, hd] using hw
        exact checks_sound ((checkRaw_spec hx hd).1 hcheck)

end Helpers

/-- **F2;R1|p_ij=1;t_i|Σw_iU_i belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem robotFlowShopUnitWeightedLateJobs_mem_NP :
    robotFlowShopUnitWeightedLateJobsDec ∈ Cslib.Complexity.NP
    := by
  exact membershipProof

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobs
