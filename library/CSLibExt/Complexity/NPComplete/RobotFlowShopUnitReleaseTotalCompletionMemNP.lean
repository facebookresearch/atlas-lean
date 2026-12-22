/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin

/-!
# NP membership for the unit robot flow shop with release dates and total completion time

The certificate gives one row per job in input order. Besides the two machine starts and the
robot's departure and arrival, a row gives the running sum of completion times. Each increment
is positive, so two rows have the same sum exactly when they refer to the same job. This lets
the pairwise check skip the diagonal without skipping duplicate jobs. The bound on total
completion time bounds all five fields of each row of a feasible schedule.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletion

open UnitFlowShopTransportationDelaysReleaseTimes
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Instance := UnitFlowShopTransportationDelaysReleaseTimesInstance
private abbrev Bits := List Bool

/-- The four event times of a job and the sum through that job. -/
private structure Row where
  first : ℕ
  depart : ℕ
  arrive : ℕ
  second : ℕ
  total : ℕ

/-- Interpret every payload, including a truncated one, as a row. Only the resulting numbers
matter for soundness. The empty payload gives zero in every field. -/
private def readRow (p : Bits) : Row :=
  ⟨decodeNat (firstFrame p), decodeNat (firstFrame (afterFrame p)),
    decodeNat (firstFrame (afterFrame (afterFrame p))),
    decodeNat (firstFrame (afterFrame (afterFrame (afterFrame p)))),
    decodeNat (afterFrame (afterFrame (afterFrame (afterFrame p))))⟩

private def writeRow (r : Row) : Bits :=
  delimit (encodeNat r.first) ++ (delimit (encodeNat r.depart) ++
    (delimit (encodeNat r.arrive) ++ (delimit (encodeNat r.second) ++ encodeNat r.total)))

private theorem read_write (r : Row) : readRow (writeRow r) = r := by
  simp [readRow, writeRow]

private def fits (K release duration : ℕ) (r : Row) : Bool :=
  !decide (r.first < release) && decide (r.first < r.depart) &&
    decide (r.depart + duration = r.arrive) && !decide (r.second < r.arrive) &&
    decide (0 < r.total) && !decide (K < r.total)

private def localTest (bound job p : Bits) : Bool :=
  fits (decodeNat bound) (decodeNat (firstFrame job)) (decodeNat (afterFrame job)) (readRow p)

/-- The check also sees a final dummy row with total zero. Real rows must have positive totals. -/
private def nextTest (_ctx p q : Bits) : Bool :=
  decide ((readRow q).total = 0) ||
    decide ((readRow p).total + (readRow q).second + 1 = (readRow q).total)

private def compatible (r s : Row) : Bool :=
  decide (r.total = s.total) ||
    (!decide (r.first = s.first) && !decide (r.second = s.second) &&
      (!decide (s.depart < r.arrive) || !decide (r.depart < s.arrive)))

private def pairTest (p q : Bits) : Bool := compatible (readRow p) (readRow q)

/-- Check the jobs against the rows, adjacent rows against one another and all pairs of rows. -/
private def verify (input : Bits × Bits) : Bool :=
  let x := input.1
  let w := input.2
  (bitDecode (α := Instance) x).isSome && all2 localTest (afterFrame x) (firstFrame x) w &&
    all2 nextTest [] (delimit [] ++ w) (w ++ delimit []) &&
    allF (fun rows p => allF pairTest p rows) w w

/-! ### Running time -/

open Cslib.Complexity.Karp Cslib.Complexity.FramedCNF in
/-- Test a sum with a fixed offset by selecting all three summands in SUBSET-SUM. -/
private theorem polyOffset (k : ℕ) {a b c : Bits → Bits} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) + k = decodeNat (c s)) := by
  have norm {f : Bits → Bits} (hf : IsPolyTime f) :
      IsPolyTime fun s => encodeNat (decodeNat (f s)) := by
    simpa only [Function.comp_def, normalizeNat_eq_encode_decode] using
      hf.comp NormalizeMachine.isPolyTime_normalizeNat
  have h : IsPolyTime fun s =>
      encodeSS [decodeNat (a s), decodeNat (b s), k] (decodeNat (c s)) := by
    simpa only [encodeSS, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      polyPack (norm hc) (polyPack (norm ha)
        (polyPack (norm hb) (polyConst (delimit (encodeNat k)))))
  have ht := (StreamScan.polyPair h (polyConst [true, true, true])).comp isPolyTime_ssCheck
  convert ht using 2 with s
  rw [Bool.eq_iff_iff, Function.comp_apply, SSVerify.ssCheck_encode]
  simp [SSVerify.pick, Nat.add_assoc]

private theorem polyVerify : IsPolyTime verify := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  -- For a lockstep test the input starts with the context and job (or previous row).
  -- After dropping these two frames, four further drops reach the running total.
  have h₁ := A.comp F
  have h₂ := A.comp A
  have h₃ := h₂.comp A
  have h₄ := h₃.comp A
  have h₅ := h₄.comp A
  have h₆ := h₅.comp A
  have zero := polyConst []
  have localTime : IsPolyTime fun s => localTest (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNotB (polyNatLt (h₂.comp F) (h₁.comp F))) (polyNatLt (h₂.comp F) (h₃.comp F)))
      (polyOffset 0 (h₃.comp F) (h₁.comp A) (h₄.comp F)))
      (polyNotB (polyNatLt (h₅.comp F) (h₄.comp F)))) (polyNatLt zero h₆))
      (polyNotB (polyNatLt F h₆))
  have nextTime : IsPolyTime fun s => nextTest (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatEq h₆ zero)
      (polyOffset 1 ((((h₁.comp A).comp A).comp A).comp A) (h₅.comp F) h₆)
  have d := F.comp A
  have e := d.comp A
  have b := e.comp A
  have pairTime : IsPolyTime fun s => pairTest (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (b.comp A) h₅)
      (combine Bool.and (combine Bool.and (polyNotB (polyNatEq (F.comp F) h₁))
        (polyNotB (polyNatEq (b.comp F) (h₄.comp F))))
        (combine Bool.or (polyNotB (polyNatLt (h₂.comp F) (e.comp F)))
          (polyNotB (polyNatLt (d.comp F) (h₃.comp F)))))
  have unpack : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := F.comp unpack
  have w := A.comp unpack
  have dec : PolyDecodable Instance := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat
  have raw := combine Bool.and (combine Bool.and (combine Bool.and (dec _ x)
    (polyAll2 localTime (x.comp A) (x.comp F) w))
    (polyAll2 nextTime zero (polyPack zero w) (StreamScan.polyAppend w (polyConst (delimit [])))))
    (polyAllF (P := fun rows p => allF pairTest p rows) (polyAllF pairTime A F) w w)
  refine polyFromRaw raw ?_
  rintro ⟨u, v⟩
  have enc : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Reading a certificate -/

private def frames (rows : List Bits) : Bits := (rows.map delimit).flatten

private theorem lockstep (P : Bits → Bits → Bits → Bool) (c : Bits) (xs ys : List Bits) :
    all2 P c (frames xs) (frames ys) = true ↔ xs.length = ys.length ∧
      ∀ k < xs.length, P c (xs.getD k []) (ys.getD k []) = true := by
  rw [frames, frames, all2_frames, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.forall_mem_iff_getElem]
  refine and_congr_right fun h => ?_
  have hl : (xs.zip ys).length = xs.length := by simp [h]
  constructor
  · intro ha k hk
    have hp := ha k (hl.symm ▸ hk)
    rw [List.getElem_zip] at hp
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (h ▸ hk)]
    exact hp
  · intro ha k hk
    have hp := ha k (hl ▸ hk)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hp
    rw [List.getElem_zip]
    exact hp

private def rowAt (rows : List Bits) (k : ℕ) : Row := readRow (rows.getD k [])

/-- Total after the first `k` jobs, using the dummy initial row at `k = 0`. -/
private def counted (rows : List Bits) (k : ℕ) : ℕ := (readRow (([] :: rows).getD k [])).total

private theorem counted_succ (rows : List Bits) (k : ℕ) :
    counted rows (k + 1) = (rowAt rows k).total := by
  simp [counted, rowAt]

private theorem adjacent (rows : List Bits) :
    all2 nextTest [] (delimit [] ++ frames rows) (frames rows ++ delimit []) = true ↔
      ∀ k < rows.length, (rowAt rows k).total = 0 ∨
        counted rows k + (rowAt rows k).second + 1 = (rowAt rows k).total := by
  have h : frames rows ++ delimit [] = frames (rows ++ [[]]) := by simp [frames]
  rw [h, show delimit [] ++ frames rows = frames ([] :: rows) from rfl, lockstep]
  simp only [List.length_cons, List.length_append, List.length_nil, eq_self, true_and,
    nextTest, Bool.or_eq_true, decide_eq_true_eq]
  have he (k : ℕ) (hk : k < rows.length) : (rows ++ [[]]).getD k [] = rows.getD k [] := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hk,
      List.getD_eq_getElem _ _ hk]
  constructor
  · intro ha k hk
    simpa only [he k hk, rowAt, counted] using ha k (by omega)
  · intro ha k hk
    by_cases hl : k < rows.length
    · rw [he k hl]
      exact ha k hl
    · left
      rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_concat_length (by omega)]
      rfl

private theorem pairs (rows : List Bits) :
    allF (fun w p => allF pairTest p w) (frames rows) (frames rows) = true ↔
      ∀ j < rows.length, ∀ k < rows.length, compatible (rowAt rows j) (rowAt rows k) = true := by
  simp only [allF, frames, undelimitBlocks_flatten_delimit, List.all_eq_true,
    List.forall_mem_iff_getElem]
  simp only [rowAt, pairTest]
  exact forall_congr' fun j => forall_congr' fun hj => forall_congr' fun k =>
    forall_congr' fun hk => by rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]

private def Valid (i : Instance) (rows : List Bits) : Prop :=
  rows.length = i.1.length ∧
  (∀ j : Job i, fits i.2 (releaseDate i j) (delay i j) (rowAt rows j) = true) ∧
  (∀ k < rows.length, (rowAt rows k).total = 0 ∨
    counted rows k + (rowAt rows k).second + 1 = (rowAt rows k).total) ∧
  ∀ j < rows.length, ∀ k < rows.length, compatible (rowAt rows j) (rowAt rows k) = true

private theorem verify_frames {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (rows : List Bits) : verify (x, frames rows) = true ↔ Valid i rows := by
  obtain ⟨hjobs, hK⟩ := decode_pair_fields hx
  change (undelimitBlocks (firstFrame x)).bind (List.mapM bitDecode) = some i.1 at hjobs
  obtain ⟨js, hjs, hm⟩ := Option.bind_eq_some_iff.mp hjobs
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have hk : decodeNat (afterFrame x) = i.2 := Option.some.inj hK
  simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    blocks_decode_sound hjs, adjacent, pairs, Valid, and_assoc]
  rw [show (js.map delimit).flatten = frames js from rfl, lockstep, and_assoc]
  have he (k : ℕ) (h : k < i.1.length) :
      localTest (afterFrame x) (js.getD k []) (rows.getD k []) =
        fits i.2 (releaseDate i ⟨k, h⟩) (delay i ⟨k, h⟩) (rowAt rows k) := by
    have hj : k < js.length := hf.length_eq.symm ▸ h
    have hd : bitDecode (js.getD k []) = some (i.1.get ⟨k, h⟩) := by
      rw [List.getD_eq_getElem _ _ hj]
      exact hf.get hj h
    obtain ⟨hr, ht⟩ := decode_pair_fields hd
    unfold localTest
    rw [hk, show decodeNat _ = _ from Option.some.inj hr,
      show decodeNat _ = _ from Option.some.inj ht]
    rfl
  rw [hf.length_eq, eq_comm (a := i.1.length)]
  simp only [Fin.forall_iff]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  exact forall_congr' fun k => forall_congr' fun h => by rw [he k h]

/-! ### Soundness -/

private theorem fits_iff (K d t : ℕ) (r : Row) : fits K d t r = true ↔
    d ≤ r.first ∧ r.first < r.depart ∧ r.depart + t = r.arrive ∧ r.arrive ≤ r.second ∧
    0 < r.total ∧ r.total ≤ K := by
  simp [fits, and_assoc]

private theorem compatible_iff (r s : Row) : compatible r s = true ↔
    r.total = s.total ∨ (r.first ≠ s.first ∧ r.second ≠ s.second ∧
      (r.arrive ≤ s.depart ∨ s.arrive ≤ r.depart)) := by
  simp [compatible, and_assoc]

/-- The extra unit of processing on the second machine makes this sum strictly increasing. -/
private def cost (b : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, (b k + 1)

private theorem cost_step (b : ℕ → ℕ) (n : ℕ) : cost b (n + 1) = cost b n + b n + 1 := by
  simp [cost, Finset.sum_range_succ, Nat.add_assoc]

private theorem cost_strict (b : ℕ → ℕ) : StrictMono (cost b) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [cost_step]
  omega

private theorem sound {i : Instance} {rows : List Bits} (h : Valid i rows) :
    RobotFlowShopUnitReleaseTotalCompletionFeasible i := by
  obtain ⟨hlen, hf, hc, hp⟩ := h
  simp only [fits_iff] at hf
  let r := rowAt rows
  let b (k : ℕ) := (r k).second
  have running (n : ℕ) (hn : n ≤ i.1.length) : counted rows n = cost b n := by
    induction n with
    | zero => simp [cost]; rfl
    | succ n ih =>
      have hpos := (hf ⟨n, hn⟩).2.2.2.2.1
      have hs := (hc n (by omega)).resolve_left (Nat.ne_of_gt hpos)
      rw [counted_succ, ← hs, ih (by omega), cost_step]
  have separate (j k : Job i) (hne : j ≠ k) :
      (r j).first ≠ (r k).first ∧ (r j).second ≠ (r k).second ∧
        ((r j).arrive ≤ (r k).depart ∨ (r k).arrive ≤ (r j).depart) := by
    have hpair := (compatible_iff _ _).mp (hp j (hlen.symm ▸ j.isLt) k (hlen.symm ▸ k.isLt))
    refine hpair.resolve_left fun he => hne (Fin.ext ?_)
    rw [← counted_succ, ← counted_succ, running _ j.isLt, running _ k.isLt] at he
    exact Nat.succ.inj ((cost_strict b).injective he)
  let σ (m : Fin 2) (j : Job i) := if m = 0 then (r j).first else b j
  refine ⟨σ, fun j => (r j).depart, ⟨⟨?_, ?_⟩, ?_, ?_⟩, fun j => (hf j).1, ?_⟩
  · intro m
    refine ⟨fun j k he => by_contra fun hne => ?_, fun _ _ hlt => hlt⟩
    by_cases hm : m = 0
    · exact (separate j k hne).1 (by simpa [σ, hm] using he)
    · exact (separate j k hne).2.1 (by simpa [σ, hm, b] using he)
  · intro j
    obtain ⟨-, h₁, h₂, h₃, -⟩ := hf j
    exact (Nat.add_le_add_right h₁ (delay i j)).trans (h₂.le.trans h₃)
  · intro j
    obtain ⟨-, h₁, h₂, h₃, -⟩ := hf j
    exact ⟨h₁, h₂.le.trans h₃⟩
  · intro j k hne
    rw [(hf j).2.2.1, (hf k).2.2.1]
    exact (separate j k hne).2.2
  · change ∑ j : Job i, (b j + 1) ≤ i.2
    rw [Fin.sum_univ_eq_sum_range (fun k => b k + 1)]
    change cost b i.1.length ≤ i.2
    rw [← running _ le_rfl]
    have hb (n : ℕ) (hn : n ≤ i.1.length) : counted rows n ≤ i.2 := by
      cases n with
      | zero => exact Nat.zero_le _
      | succ n => rw [counted_succ]; exact (hf ⟨n, hn⟩).2.2.2.2.2
    exact hb _ le_rfl

/-! ### Completeness and certificate size -/

private theorem complete {i : Instance} (h : RobotFlowShopUnitReleaseTotalCompletionFeasible i) :
    ∃ rows, Valid i rows ∧ ∀ p ∈ rows, (delimit p).length ≤ 18 * i.2.size + 9 := by
  obtain ⟨σ, ρ, ⟨⟨hm, -⟩, hr, hd⟩, hrel, hK⟩ := h
  let b (k : ℕ) := if hk : k < i.1.length then σ 1 ⟨k, hk⟩ else 0
  have hb (j : Job i) : b j = σ 1 j := by simp [b]
  have bound : cost b i.1.length ≤ i.2 := by
    unfold cost
    rw [← Fin.sum_univ_eq_sum_range (fun k => b k + 1)]
    simpa only [hb] using hK
  let entry (j : Job i) : Row := ⟨σ 0 j, ρ j, ρ j + delay i j, σ 1 j, cost b (j + 1 : ℕ)⟩
  let rows := List.ofFn fun j : Job i => writeRow (entry j)
  have hl : rows.length = i.1.length := List.length_ofFn
  have read (j : Job i) : rowAt rows j = entry j := by
    rw [rowAt, List.getD_eq_getElem _ _ (hl.symm ▸ j.isLt)]
    simp [rows, read_write]
  have prev (k : ℕ) (hk : k ≤ i.1.length) : counted rows k = cost b k := by
    cases k with
    | zero => simp [cost]; rfl
    | succ k => rw [counted_succ, read ⟨k, hk⟩]
  have total (j : Job i) : (entry j).total ≤ i.2 :=
    ((cost_strict b).monotone j.isLt).trans bound
  refine ⟨rows, ⟨hl, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    rw [read, fits_iff]
    refine ⟨hrel j, (hr j).1, rfl, (hr j).2, ?_, total j⟩
    change 0 < cost b (j.val + 1)
    rw [cost_step]
    omega
  · intro k hk
    let j : Job i := ⟨k, hl ▸ hk⟩
    right
    rw [read j, prev k (by omega)]
    exact (congrArg (fun a => cost b k + a + 1) (hb j).symm).trans (cost_step b k).symm
  · intro k hk l hl'
    let j : Job i := ⟨k, hl ▸ hk⟩
    let j' : Job i := ⟨l, hl ▸ hl'⟩
    rw [read j, read j', compatible_iff]
    by_cases hj : j = j'
    · left; rw [hj]
    · exact Or.inr ⟨(hm 0).1.ne hj, (hm 1).1.ne hj, hd j j' hj⟩
  · intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    have ht := total j
    change cost b (j.val + 1) ≤ i.2 at ht
    rw [cost_step, hb] at ht
    obtain ⟨h₀, h₁⟩ := hr j
    have ha := Nat.size_le_size (show σ 0 j ≤ i.2 by omega)
    have hd' := Nat.size_le_size (show ρ j ≤ i.2 by omega)
    have he := Nat.size_le_size (show ρ j + delay i j ≤ i.2 by omega)
    have hb' := Nat.size_le_size (show σ 1 j ≤ i.2 by omega)
    have hs := Nat.size_le_size (total j)
    simp only [writeRow, length_delimit, List.length_append, BinaryNatEncoding.length_encodeNat]
    dsimp only [entry] at hs ⊢
    omega

private theorem short {x : Bits} {i : Instance} (hx : bitDecode x = some i) {rows : List Bits}
    (hl : rows.length = i.1.length) (h : ∀ p ∈ rows, (delimit p).length ≤ 18 * i.2.size + 9) :
    (frames rows).length ≤ 27 * (x.length + 1) ^ 2 := by
  have hn : rows.length ≤ x.length := hl.trans_le (decoded_fst_list_length_le hx)
  have hk : i.2.size ≤ x.length + 1 := by
    obtain ⟨u, v, rfl, -, hv⟩ := decoded_pair_parts hx
    have he : decodeNat v = i.2 := Option.some.inj hv
    rw [← he, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, List.length_append]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le v).trans (by omega)
  have ha := ((rows.map delimit).map List.length).sum_le_length_nsmul (18 * i.2.size + 9)
    (by simpa using h)
  rw [List.length_map, List.length_map, smul_eq_mul] at ha
  rw [frames, List.length_flatten]
  exact ha.trans ((Nat.mul_le_mul hn (show 18 * i.2.size + 9 ≤ 27 * (x.length + 1) by omega)).trans
    (by nlinarith))

/-- **F2;R1|p_ij=1;t_i;r_i|ΣC_i belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem robotFlowShopUnitReleaseTotalCompletion_mem_NP :
    robotFlowShopUnitReleaseTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 27 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [robotFlowShopUnitReleaseTotalCompletionDec, hx, verify]
  | some i =>
    simp only [robotFlowShopUnitReleaseTotalCompletionDec, hx, decide_eq_true_eq, WellFormed,
      true_and]
    constructor
    · intro h
      obtain ⟨rows, hv, hs⟩ := complete h
      refine ⟨frames rows, ?_, (verify_frames hx rows).mpr hv⟩
      simpa using short hx hv.1 hs
    · rintro ⟨w, -, hw⟩
      cases he : undelimitBlocks w with
      | none => simp [verify, all2, he] at hw
      | some rows =>
        rw [show w = frames rows from blocks_decode_sound he] at hw
        exact sound ((verify_frames hx rows).mp hw)

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletion
