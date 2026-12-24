/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.F3UnitChainsTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Nodup

/-!
# Membership in NP for three-machine unit flow shops with chains and total tardiness

Compressing the occupied start times to their ranks preserves every strict inequality and
can only decrease tardiness. This makes even a unary running total polynomial in the input
length. The verifier checks additions by counting concatenated frames; it never expands a
binary input number into unary. Two loops over certified indices check machine conflicts and
uniqueness of both arc endpoints. Strict increase in start time along arcs rules out cycles.
-/

namespace MetaMathlibExt.Complexity.NPComplete.F3UnitChainsTotalTardiness

open BitstringEncoding Computability ComplexityTheory
open F3UnitChainsLateJobs (IsSchedule)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open IsPolyTime (combine)

private abbrev Instance := F3UnitChainsTotalTardinessInstance

/-! ### A table of start times and partial sums

Each row has ten frames, indexed from zero: index, unary index, next index, three start times,
partial sum before the job, the same sum in unary, and unary allowances for the on-time and
late parts of the completion time. A unary number is a sequence of that many frames.
Only the outer framing and explicitly tested fields matter, even on a malformed certificate.
-/

private def cell (w : Bits) (j k : ℕ) : Bits :=
  frameAt (encodeNat k) (frameAt (encodeNat j) w)

private def value (w : Bits) (j k : ℕ) : ℕ := decodeNat (cell w j k)

private def key (r : Bits) : ℕ := decodeNat (firstFrame r)

private def present (w : Bits) (j : ℕ) : Bool :=
  frameLt (encodeNat j) w && decide (key (frameAt (encodeNat j) w) = j)

private def advance (w : Bits) (j : ℕ) : Bool :=
  frameCountEq (encodeNat j) (cell w j 1) &&
  frameCountEq (cell w j 2) (delimit [] ++ cell w j 1) && present w (value w j 2)

-- With |·| counting frames, |l| ≤ due and stop < |l| + |t| force |t| to cover the
-- tardiness. The two counts for u and u ++ t then charge at least that much to b - a.
private def charge (a b stop due u l t : Bits) : Bool :=
  frameCountEq a u && (undelimitBlocks l).isSome && (undelimitBlocks t).isSome &&
  !frameLt due l && frameLt stop (l ++ t) && frameCountEq b (u ++ t)

private def job (x w : Bits) (j : ℕ) : Bool :=
  decide (value w j 3 < value w j 4) && decide (value w j 4 < value w j 5) &&
  !decide (decodeNat (afterFrame (afterFrame x)) < value w (value w j 2) 6) &&
  charge (cell w j 6) (cell w (value w j 2) 6) (cell w j 5)
    (frameAt (encodeNat j) (firstFrame x)) (cell w j 7) (cell w j 8) (cell w j 9)

private def arcs (x : Bits) : Bits := firstFrame (afterFrame x)

private def src (x : Bits) (j : ℕ) : ℕ := key (frameAt (encodeNat j) (arcs x))

private def dst (x : Bits) (j : ℕ) : ℕ :=
  decodeNat (afterFrame (frameAt (encodeNat j) (arcs x)))

private def edge (x w : Bits) (j : ℕ) : Bool :=
  frameLt (encodeNat (src x j)) (firstFrame x) && frameLt (encodeNat (dst x j)) (firstFrame x) &&
  decide (value w (src x j) 5 < value w (dst x j) 3)

private def single (x w : Bits) (j : ℕ) : Bool :=
  (!(frameLt (encodeNat j) (firstFrame x) || frameLt (encodeNat j) (arcs x)) || advance w j) &&
  (!frameLt (encodeNat j) (firstFrame x) || job x w j) &&
  (!frameLt (encodeNat j) (arcs x) || edge x w j)

private def distinct (x w : Bits) (j k : ℕ) : Bool :=
  decide (j = k) ||
  ((!(frameLt (encodeNat j) (firstFrame x) && frameLt (encodeNat k) (firstFrame x)) ||
    (!decide (value w j 3 = value w k 3) && !decide (value w j 4 = value w k 4) &&
      !decide (value w j 5 = value w k 5))) &&
   (!(frameLt (encodeNat j) (arcs x) && frameLt (encodeNat k) (arcs x)) ||
    (!decide (src x j = src x k) && !decide (dst x j = dst x k))))

private def inner (c r : Bits) : Bool :=
  distinct (firstFrame c) (firstFrame (afterFrame c))
    (decodeNat (afterFrame (afterFrame c))) (key r)

private def outer (c r : Bits) : Bool :=
  single (firstFrame c) (afterFrame c) (key r) &&
    allF inner (delimit (firstFrame c) ++ (delimit (afterFrame c) ++ firstFrame r)) (afterFrame c)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome && present q.2 0 &&
    allF outer (delimit q.1 ++ q.2) q.2

/-! ### Time bound on the raw check -/

private theorem polyIndex : IsPolyTime (fun b => encodeNat (decodeNat b)) := by
  rw [← show Cslib.Complexity.FramedCNF.normalizeNat = fun b => encodeNat (decodeNat b) from
    funext Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private theorem polySingle {x w j : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w)
    (hj : IsPolyTime j) : IsPolyTime fun s => single (x s) (w s) (decodeNat (j s)) := by
  have hJ := hj.comp polyIndex
  have hd := hx.comp polyFirstFrame
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have ha := polyFrameAt hJ he
  have hu := (ha.comp polyFirstFrame).comp polyIndex
  have hv := (ha.comp polyAfterFrame).comp polyIndex
  have hc (k : ℕ) := polyFrameAt (polyConst (encodeNat k)) (polyFrameAt hJ hw)
  have hk := (hc 2).comp polyIndex
  have hb := polyFrameAt (polyConst (encodeNat 6)) (polyFrameAt hk hw)
  have hnext := combine Bool.and (polyFrameLt hk hw)
    (polyNatEq ((polyFrameAt hk hw).comp polyFirstFrame) (hc 2))
  have hstep := combine Bool.and (combine Bool.and (polyFrameCountEq hJ (hc 1))
    (polyFrameCountEq (hc 2) (polyPack (polyConst []) (hc 1)))) hnext
  have htallies := combine Bool.and
    (combine Bool.and (polyFrameCountEq (hc 6) (hc 7)) ((hc 8).comp polyUndelimitBlocksIsSome))
    ((hc 9).comp polyUndelimitBlocksIsSome)
  have hcost := combine Bool.and (combine Bool.and
    (combine Bool.and htallies (polyNotB (polyFrameLt (polyFrameAt hJ hd) (hc 8))))
    (polyFrameLt (hc 5) (polyAppend (hc 8) (hc 9))))
    (polyFrameCountEq hb (polyAppend (hc 7) (hc 9)))
  have hjob := combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt (hc 3) (hc 4))
    (polyNatLt (hc 4) (hc 5))) (polyNotB (polyNatLt ((hx.comp polyAfterFrame).comp polyAfterFrame)
      hb))) hcost
  have hedge := combine Bool.and (combine Bool.and (polyFrameLt hu hd) (polyFrameLt hv hd))
    (polyNatLt (polyFrameAt (polyConst (encodeNat 5)) (polyFrameAt hu hw))
      (polyFrameAt (polyConst (encodeNat 3)) (polyFrameAt hv hw)))
  have h := combine Bool.and (combine Bool.and
    (combine Bool.or (polyNotB (combine Bool.or (polyFrameLt hJ hd) (polyFrameLt hJ he))) hstep)
    (combine Bool.or (polyNotB (polyFrameLt hJ hd)) hjob))
    (combine Bool.or (polyNotB (polyFrameLt hJ he)) hedge)
  exact h

private theorem polyInner : IsPolyTime fun s => inner (firstFrame s) (afterFrame s) := by
  have hx := polyFirstFrame.comp polyFirstFrame
  have hw := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hj := (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame
  have hk := polyAfterFrame.comp polyFirstFrame
  have hd := hx.comp polyFirstFrame
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hJ := hj.comp polyIndex
  have hK := hk.comp polyIndex
  have sep (m : ℕ) := polyNotB (polyNatEq
    (polyFrameAt (polyConst (encodeNat m)) (polyFrameAt hJ hw))
    (polyFrameAt (polyConst (encodeNat m)) (polyFrameAt hK hw)))
  have a := polyFrameAt hJ he
  have b := polyFrameAt hK he
  exact combine Bool.or (polyNatEq hj hk) (combine Bool.and
    (combine Bool.or (polyNotB (combine Bool.and (polyFrameLt hJ hd) (polyFrameLt hK hd)))
      (combine Bool.and (combine Bool.and (sep 3) (sep 4)) (sep 5)))
    (combine Bool.or (polyNotB (combine Bool.and (polyFrameLt hJ he) (polyFrameLt hK he)))
      (combine Bool.and (polyNotB (polyNatEq (a.comp polyFirstFrame) (b.comp polyFirstFrame)))
        (polyNotB (polyNatEq (a.comp polyAfterFrame) (b.comp polyAfterFrame))))))

private theorem polyVerify : IsPolyTime verify := by
  have hx := polyFirstFrame.comp polyFirstFrame
  have hw := polyFirstFrame.comp polyAfterFrame
  have hr := polyAfterFrame.comp polyFirstFrame
  have ho : IsPolyTime fun s => outer (firstFrame s) (afterFrame s) :=
    combine Bool.and (polySingle hx hw hr)
      (polyAllF (P := inner) polyInner (polyPack hx (polyPack hw hr)) hw)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  have z := polyConst (encodeNat 0)
  have hn := polyDecodable_nat
  have hdec : PolyDecodable Instance := polyDecodable_prod (polyDecodable_list hn)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn)
  have h := combine Bool.and (combine Bool.and (hdec _ x) (combine Bool.and (polyFrameLt z w)
    (polyNatEq ((polyFrameAt z w).comp polyFirstFrame) z)))
    (polyAllF (P := outer) ho (polyPack x w) w)
  apply polyFromRaw h
  rintro ⟨a, b⟩
  simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    decode_encodeNat, verify, present, key]
  rfl

/-! ### Reading the checks on arbitrary input strings -/

variable {x w : Bits} {i : Instance}

private theorem checks (hx : bitDecode x = some i) {rs : List Bits}
    (hw : undelimitBlocks w = some rs) :
    verify (x, w) = true ↔ present w 0 = true ∧ ∀ r ∈ rs, single x w (key r) = true ∧
      ∀ s ∈ rs, distinct x w (key r) (key s) = true := by
  simp only [verify, hx, Option.isSome_some, Bool.true_and, allF, hw, List.all_eq_true,
    outer, inner, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, key]

private theorem key_mem {rs : List Bits} (hw : undelimitBlocks w = some rs) {j : ℕ}
    (hj : present w j = true) : ∃ r ∈ rs, key r = j := by
  simp only [present, frameLt, frameAt, hw, decode_encodeNat, Bool.and_eq_true,
    decide_eq_true_eq] at hj
  exact ⟨rs.getD j [], by rw [List.getD_eq_getElem _ _ hj.1]; exact List.getElem_mem _, hj.2⟩

private theorem advance_spec {j : ℕ} (h : advance w j = true) :
    value w j 2 = j + 1 ∧ present w (j + 1) = true := by
  unfold advance at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  have he : value w j 2 = j + 1 := by
    unfold value
    rw [frameCountEq, blocks_delimit] at h₂
    rw [frameCountEq] at h₁
    cases hu : undelimitBlocks (cell w j 1) <;>
      simp [hu, decode_encodeNat] at h₁ h₂
    omega
  exact ⟨he, he ▸ h₃⟩

private theorem charge_spec {a b stop due u l t : Bits} (h : charge a b stop due u l t = true) :
    decodeNat a + (decodeNat stop + 1 - decodeNat due) ≤ decodeNat b := by
  simp only [charge, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨ha, ⟨ls, hl⟩⟩, ⟨ts, ht⟩⟩, hd⟩, hs⟩, hb⟩ := h
  have append {p : Bits} {ps : List Bits} (hp : undelimitBlocks p = some ps) :
      undelimitBlocks (p ++ t) = some (ps ++ ts) := by
    rw [blocks_decode_sound hp, blocks_decode_sound ht, ← List.flatten_append, ← List.map_append,
      undelimitBlocks_flatten_delimit]
  rw [frameCountEq] at ha
  cases hu : undelimitBlocks u with
  | none => simp [hu] at ha
  | some us =>
    simp only [frameLt, frameCountEq, append hu, append hl, hu, hl, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, List.length_append] at ha hd hs hb
    omega

private theorem single_spec (hx : bitDecode x = some i) (j : ℕ) :
    single x w j = true ↔
      (j < max i.1.length i.2.1.length → advance w j = true) ∧
      (j < i.1.length → job x w j = true) ∧ (j < i.2.1.length → edge x w j = true) := by
  obtain ⟨hd, hr⟩ := decode_pair_fields hx
  have he := (decode_pair_fields hr).1
  simp only [single, arcs, frameLt_decode hd, frameLt_decode he, decode_encodeNat,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not, lt_max_iff]
  tauto

private theorem distinct_spec (hx : bitDecode x = some i) (j k : ℕ) :
    distinct x w j k = true ↔ j ≠ k →
      (j < i.1.length → k < i.1.length → value w j 3 ≠ value w k 3 ∧
        value w j 4 ≠ value w k 4 ∧ value w j 5 ≠ value w k 5) ∧
      (j < i.2.1.length → k < i.2.1.length → src x j ≠ src x k ∧ dst x j ≠ dst x k) := by
  obtain ⟨hd, hr⟩ := decode_pair_fields hx
  have he := (decode_pair_fields hr).1
  simp only [distinct, arcs, frameLt_decode hd, frameLt_decode he, decode_encodeNat,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    decide_eq_true_eq, ne_eq]
  tauto

private theorem due_eq (hx : bitDecode x = some i) (j : Fin i.1.length) :
    decodeNat (frameAt (encodeNat j) (firstFrame x)) = i.1.get j := by
  have he := frameAt_decode (decode_pair_fields hx).1 (j := encodeNat j)
    (by rw [decode_encodeNat]; exact j.isLt)
  simp only [decode_encodeNat] at he
  exact Option.some.inj he

private theorem job_spec (hx : bitDecode x = some i) (j : Fin i.1.length)
    (hn : value w j 2 = j.val + 1) (h : job x w j = true) :
    value w j 3 < value w j 4 ∧ value w j 4 < value w j 5 ∧
    value w (j.val + 1) 6 ≤ i.2.2 ∧
    value w j 6 + (value w j 5 + 1 - i.1.get j) ≤ value w (j.val + 1) 6 := by
  obtain ⟨hd, hr⟩ := decode_pair_fields hx
  have hk : decodeNat (afterFrame (afterFrame x)) = i.2.2 :=
    Option.some.inj (decode_pair_fields hr).2
  have hdj := due_eq hx j
  simp only [job, hn, hk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩ := h
  exact ⟨h₀, h₁, h₂, hdj ▸ charge_spec h₃⟩

private theorem endpoints (hx : bitDecode x = some i) (j : Fin i.2.1.length) :
    src x j = (i.2.1.get j).1 ∧ dst x j = (i.2.1.get j).2 := by
  have he := (decode_pair_fields (decode_pair_fields hx).2).1
  have hj := frameAt_decode he (j := encodeNat j) (by rw [decode_encodeNat]; exact j.isLt)
  simp only [decode_encodeNat] at hj
  obtain ⟨ha, hb⟩ := decode_pair_fields hj
  exact ⟨Option.some.inj ha, Option.some.inj hb⟩

private theorem edge_spec (hx : bitDecode x = some i) (j : Fin i.2.1.length) :
    edge x w j = true ↔ (i.2.1.get j).1 < i.1.length ∧ (i.2.1.get j).2 < i.1.length ∧
      value w (i.2.1.get j).1 5 < value w (i.2.1.get j).2 3 := by
  simp only [edge, (endpoints hx j).1, (endpoints hx j).2, frameLt_decode (decode_pair_fields hx).1,
    decode_encodeNat, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-! ### Soundness -/

private theorem sound (hx : bitDecode x = some i) (h : verify (x, w) = true) :
    WellFormed i ∧ F3UnitChainsTotalTardinessFeasible i := by
  obtain ⟨rs, hw⟩ : ∃ rs, undelimitBlocks w = some rs := by
    cases he : undelimitBlocks w with
    | none => simp [verify, allF, he] at h
    | some rs => exact ⟨rs, rfl⟩
  obtain ⟨h₀, hall⟩ := (checks hx hw).mp h
  let m := max i.1.length i.2.1.length
  -- The loop cannot skip an index: the row at position j points to one labelled j+1.
  have covers (j : ℕ) (hj : j ≤ m) : ∃ r ∈ rs, key r = j := by
    induction j with
    | zero => exact key_mem hw h₀
    | succ j ih =>
      obtain ⟨r, hr, he⟩ := ih (Nat.le_of_succ_le hj)
      have hs := (hall r hr).1
      rw [he] at hs
      exact key_mem hw (advance_spec (((single_spec hx j).mp hs).1 hj)).2
  have one (j : ℕ) (hj : j < m) : single x w j = true := by
    obtain ⟨r, hr, rfl⟩ := covers j hj.le
    exact (hall r hr).1
  have two (j k : ℕ) (hj : j < m) (hk : k < m) : distinct x w j k = true := by
    obtain ⟨r, hr, rfl⟩ := covers j hj.le
    obtain ⟨s, hs, rfl⟩ := covers k hk.le
    exact (hall r hr).2 s hs
  have jobs (j : Fin i.1.length) := by
    have hj : j.val < m := j.isLt.trans_le (le_max_left _ _)
    have hs := (single_spec hx j).mp (one j hj)
    exact job_spec hx j (advance_spec (hs.1 hj)).1 (hs.2.1 j.isLt)
  have edges (a : ℕ × ℕ) (ha : a ∈ i.2.1) :
      a.1 < i.1.length ∧ a.2 < i.1.length ∧ value w a.1 5 < value w a.2 3 := by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    have hj : j.val < m := j.isLt.trans_le (le_max_right _ _)
    exact (edge_spec hx j).mp (((single_spec hx j).mp (one j hj)).2.2 j.isLt)
  have inj (j k : Fin i.2.1.length) (hjk : j ≠ k) :
      (i.2.1.get j).1 ≠ (i.2.1.get k).1 ∧ (i.2.1.get j).2 ≠ (i.2.1.get k).2 := by
    have hp := two j k (j.isLt.trans_le (le_max_right _ _)) (k.isLt.trans_le (le_max_right _ _))
    have he := ((distinct_spec hx j k).mp hp (mt Fin.ext hjk)).2 j.isLt k.isLt
    rwa [(endpoints hx j).1, (endpoints hx k).1, (endpoints hx j).2, (endpoints hx k).2] at he
  constructor
  · refine ⟨List.nodup_iff_injective_get.mpr ?_, fun a ha => ⟨(edges a ha).1, (edges a ha).2.1⟩,
      ?_, ?_, ?_⟩
    · intro j k h
      exact of_not_not fun hne => (inj j k hne).1 (congrArg Prod.fst h)
    · intro a ha b hb he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hb
      exact congrArg _ (show j = k from of_not_not fun hne => (inj j k hne).1 he)
    · intro a ha b hb he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hb
      exact congrArg _ (show j = k from of_not_not fun hne => (inj j k hne).2 he)
    · have increases {a b : ℕ} (p : Relation.TransGen (fun u v => (u, v) ∈ i.2.1) a b) :
          value w a 3 < value w b 3 := by
        induction p using Relation.TransGen.trans_induction_on with
        | single h =>
          obtain ⟨ha, _, he⟩ := edges _ h
          have hs := jobs ⟨_, ha⟩
          exact (hs.1.trans hs.2.1).trans he
        | trans _ _ h₁ h₂ => exact h₁.trans h₂
      exact fun a p => (lt_irrefl _ (increases p))
  · refine ⟨fun j k => value w j (3 + k.val), ⟨fun j => ⟨(jobs j).1, (jobs j).2.1⟩, ?_, ?_⟩, ?_⟩
    · intro k a b hab
      have hp := two a b (a.isLt.trans_le (le_max_left _ _)) (b.isLt.trans_le (le_max_left _ _))
      obtain ⟨h₃, h₄, h₅⟩ := ((distinct_spec hx a b).mp hp (mt Fin.ext hab)).1 a.isLt b.isLt
      fin_cases k
      · exact lt_or_gt_of_ne h₃
      · exact lt_or_gt_of_ne h₄
      · exact lt_or_gt_of_ne h₅
    · exact fun a b hab => (edges _ hab).2.2
    · let f (j : ℕ) := value w j 5 + 1 - i.1.getD j 0
      have bound (n : ℕ) (hn : n ≤ i.1.length) :
          ∑ j ∈ Finset.range n, f j ≤ value w n 6 := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ]
          refine (Nat.add_le_add_right (ih (by omega)) _).trans ?_
          dsimp only [f]
          rw [List.getD_eq_getElem _ _ hn]
          exact (jobs ⟨n, hn⟩).2.2.2
      calc
        _ = ∑ j : Fin i.1.length, f j := by
          apply Finset.sum_congr rfl
          intro j _
          dsimp only [f]
          rw [List.getD_eq_get]
          rfl
        _ = ∑ j ∈ Finset.range i.1.length, f j := Fin.sum_univ_eq_sum_range f _
        _ ≤ i.2.2 := by
          by_cases hn : i.1.length = 0
          · simp [hn]
          obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero hn
          exact (bound _ le_rfl).trans (he.symm ▸ (jobs ⟨n, by omega⟩).2.2.1)

/-! ### Short certificates -/

private theorem compress (hf : F3UnitChainsTotalTardinessFeasible i) :
    ∃ S : Fin i.1.length → Fin 3 → ℕ, IsSchedule i.1.length i.2.1 S ∧
      (∑ j, (S j 2 + 1 - i.1.get j)) ≤ i.2.2 ∧ ∀ j k, S j k ≤ 3 * i.1.length := by
  obtain ⟨S, hs, hb⟩ := hf
  let times := Finset.univ.image (fun p : Fin i.1.length × Fin 3 => S p.1 p.2)
  let rank (t : ℕ) := (times.filter (· < t)).card
  have strict {j k t} (hlt : S j k < t) : rank (S j k) < rank t := by
    apply Finset.card_lt_card
    refine ⟨fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,
      (Finset.mem_filter.mp ha).2.trans hlt⟩, fun h => ?_⟩
    have hm : S j k ∈ times := Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _, rfl⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hm, hlt⟩))).2
  refine ⟨fun j k => rank (S j k), ⟨fun j => ⟨strict (hs.1 j).1, strict (hs.1 j).2⟩,
    fun k j l h => (hs.2.1 k j l h).imp strict strict, fun j l h => strict (hs.2.2 j l h)⟩,
    le_trans (Finset.sum_le_sum ?_) hb, ?_⟩
  · intro j _
    have hr : rank (S j 2) ≤ S j 2 := by
      apply le_trans _ (Finset.card_range (S j 2)).le
      apply Finset.card_le_card
      exact fun t ht => Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
    exact Nat.sub_le_sub_right (Nat.succ_le_succ hr) _
  · intro j k
    exact (Finset.card_filter_le times _).trans (Finset.card_image_le.trans (by
      simp [Fintype.card_prod, Nat.mul_comm]))

private def tally (n : ℕ) : Bits := List.replicate n false

private theorem tally_blocks (n : ℕ) : undelimitBlocks (tally n) = some (List.replicate n []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change undelimitBlocks (delimit [] ++ tally n) = _
    rw [blocks_delimit, ih, List.replicate_succ]
    rfl

private theorem charge_tally {a s : ℕ} {due : Bits} {d : ℕ} (hd : decodeNat due = d) :
    charge (encodeNat a) (encodeNat (a + (s + 1 - d))) (encodeNat s) due
      (tally a) (tally (min (s + 1) d)) (tally (s + 1 - d)) = true := by
  have append (m n : ℕ) : tally m ++ tally n = tally (m + n) := (List.replicate_add ..).symm
  simp only [charge, frameCountEq, frameLt, append, tally_blocks, List.length_replicate,
    decode_encodeNat, hd, Option.isSome_some, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, eq_self, true_and, and_true]
  omega

variable (i) (S : Fin i.1.length → Fin 3 → ℕ)

private def slot (j : ℕ) (k : Fin 3) : ℕ := if h : j < i.1.length then S ⟨j, h⟩ k else 0

private def total (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (slot i S j 2 + 1 - i.1.getD j 0)

private def fields (j : ℕ) : List Bits :=
  let c := slot i S j 2 + 1
  let d := i.1.getD j 0
  [encodeNat j, tally j, encodeNat (j + 1), encodeNat (slot i S j 0), encodeNat (slot i S j 1),
    encodeNat (slot i S j 2), encodeNat (total i S j), tally (total i S j),
    tally (min c d), tally (c - d)]

private def row (j : ℕ) : Bits := ((fields i S j).map delimit).flatten

private def width := max i.1.length i.2.1.length

private def rows := (List.range (width i + 1)).map (row i S)

private def table : Bits := ((rows i S).map delimit).flatten

private theorem key_row (j : ℕ) : key (row i S j) = j := by
  unfold key row fields
  simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, decode_encodeNat]

private theorem lookup {j : ℕ} (hj : j ≤ width i) :
    frameAt (encodeNat j) (table i S) = row i S j := by
  have h : j < (rows i S).length := by simp [rows]; omega
  simp only [frameAt, table, undelimitBlocks_flatten_delimit, decode_encodeNat]
  rw [List.getD_eq_getElem _ _ h]
  simp [rows]

private theorem present_table {j : ℕ} (hj : j ≤ width i) : present (table i S) j = true := by
  rw [present, lookup i S hj, key_row]
  simp only [table, frameLt, undelimitBlocks_flatten_delimit, decode_encodeNat]
  simp [rows, hj]

private theorem cell_table {j : ℕ} (hj : j ≤ width i) (k : ℕ) :
    cell (table i S) j k = (fields i S j).getD k [] := by
  rw [cell, lookup i S hj]
  simp only [row, frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]

private theorem table_time (j : Fin i.1.length) (k : Fin 3) :
    value (table i S) j (3 + k.val) = S j k := by
  have hj : j.val ≤ width i := j.isLt.le.trans (le_max_left _ _)
  rw [value, cell_table i S hj]
  have h : (fields i S j).getD (3 + k.val) [] = encodeNat (slot i S j k) := by
    fin_cases k <;> rfl
  rw [h, decode_encodeNat]
  simp [slot, j.isLt]

private theorem table_advance {j : ℕ} (hj : j < width i) : advance (table i S) j = true := by
  rw [advance, value, cell_table i S hj.le, cell_table i S hj.le]
  change frameCountEq (encodeNat j) (tally j) &&
    frameCountEq (encodeNat (j + 1)) (delimit [] ++ tally j) &&
    present (table i S) (decodeNat (encodeNat (j + 1))) = true
  simp [frameCountEq, blocks_delimit, tally_blocks, decode_encodeNat, present_table i S hj]

private theorem table_job (hx : bitDecode x = some i) (hs : IsSchedule i.1.length i.2.1 S)
    (hb : (∑ j, (S j 2 + 1 - i.1.get j)) ≤ i.2.2) (j : Fin i.1.length) :
    job x (table i S) j = true := by
  have hj : j.val < width i := j.isLt.trans_le (le_max_left _ _)
  have hn := (advance_spec (table_advance i S hj)).1
  have hk : decodeNat (afterFrame (afterFrame x)) = i.2.2 :=
    Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).2
  have ha : total i S (j.val + 1) ≤ i.2.2 := by
    apply le_trans (b := total i S i.1.length)
    · exact Finset.sum_le_sum_of_subset (Finset.range_mono j.isLt)
    unfold total
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [slot, List.getD_eq_get] using hb
  have hsum : total i S (j.val + 1) = total i S j + (slot i S j 2 + 1 - i.1.get j) := by
    rw [total, Finset.sum_range_succ, List.getD_eq_get]
    rfl
  simp only [job, hn, hk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact (table_time i S j 0).symm ▸ (table_time i S j 1).symm ▸ (hs.1 j).1
  · exact (table_time i S j 1).symm ▸ (table_time i S j 2).symm ▸ (hs.1 j).2
  · rw [value, cell_table i S hj]
    change decodeNat (encodeNat (total i S (j.val + 1))) ≤ _
    rwa [decode_encodeNat]
  · simp only [cell_table i S hj, cell_table i S hj.le]
    change charge (encodeNat (total i S j)) (encodeNat (total i S (j.val + 1)))
      (encodeNat (slot i S j 2)) _ (tally (total i S j))
      (tally (min (slot i S j 2 + 1) (i.1.getD j 0)))
      (tally (slot i S j 2 + 1 - i.1.getD j 0)) = true
    rw [List.getD_eq_get, hsum]
    exact charge_tally (due_eq hx j)

private theorem complete (hx : bitDecode x = some i) (hw : WellFormed i)
    (hs : IsSchedule i.1.length i.2.1 S) (hb : (∑ j, (S j 2 + 1 - i.1.get j)) ≤ i.2.2) :
    verify (x, table i S) = true := by
  obtain ⟨hnd, hbounds, hout, hin, _⟩ := hw
  apply (checks hx (undelimitBlocks_flatten_delimit (rows i S))).mpr
  refine ⟨present_table i S (Nat.zero_le _), ?_⟩
  intro r hr
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
  rw [key_row]
  constructor
  · apply (single_spec hx j).mpr
    refine ⟨table_advance i S, fun h => table_job i S hx hs hb ⟨j, h⟩, ?_⟩
    intro h
    let p : Fin i.2.1.length := ⟨j, h⟩
    apply (edge_spec hx p).mpr
    have hm := List.get_mem i.2.1 p
    obtain ⟨ha, hb'⟩ := hbounds _ hm
    refine ⟨ha, hb', ?_⟩
    let a : Fin i.1.length := ⟨_, ha⟩
    let b : Fin i.1.length := ⟨_, hb'⟩
    change value (table i S) a (3 + (2 : Fin 3).val) < value (table i S) b (3 + (0 : Fin 3).val)
    rw [table_time, table_time]
    exact hs.2.2 a b hm
  · intro s hsr
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hsr
    rw [key_row, distinct_spec hx]
    intro hjk
    constructor
    · intro hj hk
      let a : Fin i.1.length := ⟨j, hj⟩
      let b : Fin i.1.length := ⟨k, hk⟩
      have sep (l : Fin 3) : value (table i S) j (3 + l.val) ≠ value (table i S) k (3 + l.val) := by
        rw [table_time i S a l, table_time i S b l]
        exact (hs.2.1 l a b (fun he => hjk (congrArg Fin.val he))).elim
          (fun h => Nat.ne_of_lt h) (fun h => (Nat.ne_of_lt h).symm)
      exact ⟨sep 0, sep 1, sep 2⟩
    · intro hj hk
      let a : Fin i.2.1.length := ⟨j, hj⟩
      let b : Fin i.2.1.length := ⟨k, hk⟩
      have ne : i.2.1.get a ≠ i.2.1.get b := fun he =>
        hjk (congrArg Fin.val (List.nodup_iff_injective_get.mp hnd he))
      have ha := List.get_mem i.2.1 a
      have hb' := List.get_mem i.2.1 b
      rw [(endpoints hx a).1, (endpoints hx b).1, (endpoints hx a).2, (endpoints hx b).2]
      exact ⟨fun he => ne (hout _ ha _ hb' he), fun he => ne (hin _ ha _ hb' he)⟩

private theorem table_length (hx : bitDecode x = some i) (hS : ∀ j k, S j k ≤ 3 * i.1.length) :
    (table i S).length ≤ (x.length + 1) *
      (2 * (10 * (2 * ((x.length + 1) * (3 * x.length + 1)) + 1)) + 1) := by
  have hd := decoded_fst_list_length_le hx
  have hm : width i ≤ x.length := max_le hd (decoded_middle_list_length_le hx)
  let B := (x.length + 1) * (3 * x.length + 1)
  have hb : 3 * x.length + 1 ≤ B := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hslot (j k) : slot i S j k ≤ 3 * x.length := by
    unfold slot
    split
    · exact (hS _ _).trans (Nat.mul_le_mul_left _ hd)
    · exact Nat.zero_le _
  have hrow (j : ℕ) (hj : j ≤ width i) : (row i S j).length ≤ 10 * (2 * B + 1) := by
    have hs : total i S j ≤ B := by
      apply le_trans (Finset.sum_le_card_nsmul _ _ (3 * x.length + 1) ?_)
      · rw [Finset.card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      · intro a _
        exact (Nat.sub_le _ _).trans (Nat.succ_le_succ (hslot a 2))
    have sizes (p : Bits) (hp : p ∈ fields i S j) : p.length ≤ B := by
      have hsize (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
      have h₀ := hslot j 0
      have h₁ := hslot j 1
      have h₂ := hslot j 2
      simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [tally, List.length_replicate, BinaryNatEncoding.length_encodeNat] <;>
        first | exact (hsize _).trans (by omega) | omega
    rw [row, List.length_flatten]
    apply le_trans (List.sum_le_length_nsmul _ (2 * B + 1) ?_)
    · simp [fields]
    · intro n hn
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      rw [length_delimit]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (sizes p hp)) _
  rw [table, List.length_flatten]
  apply le_trans (List.sum_le_length_nsmul _ (2 * (10 * (2 * B + 1)) + 1) ?_)
  · rw [List.length_map, List.length_map, rows, List.length_map, List.length_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)
  · intro n hn
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    rw [length_delimit]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hrow j (Nat.le_of_lt_succ
      (List.mem_range.mp hj)))) _

/-- **FLOW SHOP `F3|p_ij=1;chains|ΣT_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem f3UnitChainsTotalTardiness_mem_NP :
    f3UnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨(X + 1) * (2 * (10 * (2 * ((X + 1) * (3 * X + 1)) + 1)) + 1),
      verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [f3UnitChainsTotalTardinessDec, verify, hx]
  | some i =>
    simp only [f3UnitChainsTotalTardinessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨S, hs, hb, hS⟩ := compress hf
      exact ⟨table i S, by simpa using table_length i S hx hS, complete i S hx hw hs hb⟩
    · rintro ⟨w, _, h⟩
      exact sound hx h

end MetaMathlibExt.Complexity.NPComplete.F3UnitChainsTotalTardiness
