/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitTotalTardinessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SSVerifierSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Total tardiness in a unit flow shop with a single robot

`robotFlowShopUnitTotalTardiness_mem_NP` proves membership in NP. Each job's completion
is bounded by its due date plus the budget. The certificate gives the schedule and an
allowance for each job, with unused budget recorded as a final accounting adjustment.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitTotalTardiness

section Helpers

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameCount
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Inst := RobotFlowShopUnitTotalTardinessInstance

private def frames (rs : List Bits) : Bits := (rs.map delimit).flatten

private def total (k xs : Bits) : Bool :=
  Karp.SSVerify.ssCheck (delimit (normalizeNat k) ++ xs) (frameMarks xs)

private theorem ssForm (ns : List ℕ) (k : ℕ) :
    Karp.encodeSS ns k = delimit (encodeNat k) ++ bitEncode ns := by
  unfold Karp.encodeSS
  congr 1
  change _ = ((ns.map bitEncode).map delimit).flatten
  rw [List.map_map, List.flatMap_def]
  rfl

private theorem total_iff (k xs : Bits) :
    total k xs = true ↔ ∃ ns : List ℕ, xs = bitEncode ns ∧ ns.sum = decodeNat k := by
  have hc (ns : List ℕ) : total k (bitEncode ns) = true ↔ ns.sum = decodeNat k := by
    have hm : frameMarks (bitEncode ns) = List.replicate ns.length true := by
      change frameMarks ((ns.map bitEncode).map delimit).flatten = _
      simpa only [List.length_map] using frameMarks_frames (ns.map bitEncode)
    rw [total, hm, normalizeNat_eq_encode_decode, ← ssForm, Karp.SSVerify.ssCheck_encode,
      Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl]
  constructor
  · intro h
    have hs := h
    unfold total Karp.SSVerify.ssCheck at hs
    split at hs
    next ns t hd =>
      have he := Karp.SSVerify.decodeSS_eq_some.mp hd
      rw [ssForm, normalizeNat_eq_encode_decode] at he
      have hx := congrArg afterFrame he
      simp only [afterFrame_delimit] at hx
      exact ⟨ns, hx.symm, (hc ns).mp (hx.symm ▸ h)⟩
    next => contradiction
  · rintro ⟨ns, rfl, he⟩
    exact (hc ns).mpr he

private def plus (x y z : Bits) : Bool :=
  total z (delimit (normalizeNat x) ++ delimit (normalizeNat y))

private theorem plus_iff (x y z : Bits) :
    plus x y z = true ↔ decodeNat x + decodeNat y = decodeNat z := by
  have he : delimit (normalizeNat x) ++ delimit (normalizeNat y) =
      bitEncode [decodeNat x, decodeNat y] := by
    simp only [normalizeNat_eq_encode_decode]
    change _ = delimit _ ++ (delimit _ ++ [])
    rw [List.append_nil]
    rfl
  rw [plus, he, total_iff]
  constructor
  · rintro ⟨ns, hn, hs⟩
    have h := congrArg (bitDecode (α := List ℕ)) hn
    simp only [bitDecode_bitEncode, Option.some.injEq] at h
    simpa [← h] using hs
  · intro h
    exact ⟨_, rfl, by simpa using h⟩

private def same (x y : Bits) : Bool :=
  decide (decodeNat (x ++ [true]) = decodeNat (y ++ [true]))

private theorem same_iff (x y : Bits) : same x y = true ↔ x = y := by
  rw [same, decide_eq_true_eq]
  constructor
  · intro h
    have he := congrArg encodeNat h
    simpa [← normalizeNat_eq_encode_decode, normalizeNat] using he
  · rintro rfl
    rfl

-- A row stores the two machine starts, the robot start and finish, the allowance
-- and the due date extended by that allowance.
private def a (s : Bits) := firstFrame s
private def b (s : Bits) := firstFrame (afterFrame s)
private def r (s : Bits) := firstFrame (afterFrame (afterFrame s))
private def e (s : Bits) := firstFrame (afterFrame (afterFrame (afterFrame s)))
private def c (s : Bits) := firstFrame (afterFrame (afterFrame (afterFrame (afterFrame s))))
private def z (s : Bits) := afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s))))

private def fits (_ p s : Bits) : Bool :=
  decide (decodeNat (a s) < decodeNat (r s)) &&
  plus (r s) (firstFrame p) (e s) && !decide (decodeNat (b s) < decodeNat (e s)) &&
  plus (afterFrame p) (c s) (z s) && decide (decodeNat (b s) < decodeNat (z s))

private def apart (s t : Bits) : Bool :=
  same s t || (!decide (decodeNat (a s) = decodeNat (a t)) &&
    !decide (decodeNat (b s) = decodeNat (b t)) &&
    (!decide (decodeNat (r t) < decodeNat (e s)) ||
     !decide (decodeNat (r s) < decodeNat (e t))))

private def charge (_ p s : Bits) : Bool := decide (decodeNat p = decodeNat (c s))

private def checkRows (x rows money : Bits) : Bool :=
  countCheck false rows [true, true] &&
  allF (fun rs s => allF apart s rs) rows rows &&
  all2 fits [] (firstFrame x) rows &&
  all2 charge [] (afterFrame money) rows &&
  total (afterFrame x) money

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome &&
  checkRows q.1 (firstFrame q.2) (afterFrame q.2)

private theorem polyTotal {k xs : Bits → Bits} (hk : IsPolyTime k) (hx : IsPolyTime xs) :
    IsPolyTime fun s => total (k s) (xs s) :=
  (polyPair (polyPack (hk.comp NormalizeMachine.isPolyTime_normalizeNat) hx)
    (hx.comp (polyScan marksStep (fun _ => []) false))).comp Karp.isPolyTime_ssCheck

private theorem polyPlus {x y z : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y)
    (hz : IsPolyTime z) : IsPolyTime fun s => plus (x s) (y s) (z s) :=
  polyTotal hz (polyPack (hx.comp NormalizeMachine.isPolyTime_normalizeNat)
    ((hy.comp NormalizeMachine.isPolyTime_normalizeNat).comp polyDelimit))

private theorem polyRows {x rows money : Bits → Bits} (hx : IsPolyTime x)
    (hr : IsPolyTime rows) (hm : IsPolyTime money) :
    IsPolyTime fun s => checkRows (x s) (rows s) (money s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have B : IsPolyTime b := A.comp F
  have R : IsPolyTime r := (A.comp A).comp F
  have E : IsPolyTime e := ((A.comp A).comp A).comp F
  have C : IsPolyTime c := (((A.comp A).comp A).comp A).comp F
  have Z : IsPolyTime z := (((A.comp A).comp A).comp A).comp A
  have hp : IsPolyTime fun s => apart (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (polyAppend F (polyConst [true]))
      (polyAppend A (polyConst [true]))) (combine Bool.and
      (combine Bool.and (polyNotB (polyNatEq (F.comp F) (A.comp F)))
        (polyNotB (polyNatEq (F.comp B) (A.comp B))))
      (combine Bool.or (polyNotB (polyNatLt (A.comp R) (F.comp E)))
        (polyNotB (polyNatLt (F.comp R) (A.comp E)))))
  have hpair := polyAllF (P := fun rs s => allF apart s rs)
    (polyAllF hp A F) hr hr
  have S := A.comp A
  have P := A.comp F
  have hf : IsPolyTime fun s => fits (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (polyNatLt (S.comp F) (S.comp R))
        (polyPlus (S.comp R) (P.comp F) (S.comp E)))
      (polyNotB (polyNatLt (S.comp B) (S.comp E))))
      (polyPlus (P.comp A) (S.comp C) (S.comp Z))) (polyNatLt (S.comp B) (S.comp Z))
  have hn := (polyPair hr (polyConst [true, true])).comp (isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hn hpair)
    (polyAll2 hf (polyConst []) (hx.comp F) hr))
    (polyAll2 (P := charge) (polyNatEq P (S.comp C)) (polyConst []) (hm.comp A) hr))
    (polyTotal (hx.comp A) hm)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hd : PolyDecodable Inst := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat
  refine polyFromRaw (combine Bool.and (hd _ hx)
    (polyRows hx (hw.comp polyFirstFrame) (hw.comp polyAfterFrame))) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private def valid (p : ℕ × ℕ) (s : Bits) : Prop :=
  decodeNat (a s) < decodeNat (r s) ∧
  decodeNat (r s) + p.1 = decodeNat (e s) ∧
  decodeNat (e s) ≤ decodeNat (b s) ∧
  p.2 + decodeNat (c s) = decodeNat (z s) ∧
  decodeNat (b s) < decodeNat (z s)

private theorem fits_iff {u : Bits} {p : ℕ × ℕ} (h : bitDecode u = some p) (s : Bits) :
    fits [] u s = true ↔ valid p s := by
  obtain ⟨ht, hd⟩ := decode_pair_fields h
  have ht' : decodeNat (firstFrame u) = p.1 := Option.some.inj ht
  have hd' : decodeNat (afterFrame u) = p.2 := Option.some.inj hd
  simp [fits, valid, plus_iff, ht', hd', and_assoc]

private theorem jobs_iff {u rows : Bits} {ps : List (ℕ × ℕ)} {ss : List Bits}
    (hu : bitDecode u = some ps) (hr : undelimitBlocks rows = some ss) :
    all2 fits [] u rows = true ↔
      ∃ f : Fin ps.length → Bits, ss = List.ofFn f ∧ ∀ j, valid (ps.get j) (f j) := by
  change (undelimitBlocks u).bind (List.mapM bitDecode) = some ps at hu
  obtain ⟨us, he, hm⟩ := Option.bind_eq_some_iff.mp hu
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [all2, he, hr]
  clear he hr hm hu
  induction hf generalizing ss with
  | nil =>
    cases ss with
    | nil => exact ⟨fun _ => ⟨Fin.elim0, by simp, fun j => Fin.elim0 j⟩, fun _ => rfl⟩
    | cons s ss => simp
  | @cons v p vs ps hv _ ih =>
    cases ss with
    | nil => simp [List.ofFn_succ]
    | cons s ss =>
      have ih' := @ih ss
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ih'
      simp only [List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        decide_eq_true_eq, fits_iff hv]
      constructor
      · rintro ⟨hl, h0, hrest⟩
        obtain ⟨f, rfl, hf⟩ := ih'.mp ⟨by omega, hrest⟩
        refine ⟨Fin.cons s f, by simp [List.ofFn_succ], fun j => ?_⟩
        refine Fin.cases ?_ (fun j => ?_) j
        · exact h0
        · exact hf j
      · rintro ⟨f, hf, hv'⟩
        rw [List.ofFn_succ, List.cons.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        obtain ⟨hl, hrest⟩ := ih'.mpr ⟨fun j => f j.succ, rfl, fun j => hv' j.succ⟩
        exact ⟨by omega, hv' 0, hrest⟩

private def cost (s : Bits) := decodeNat (c s)

private theorem charges_iff {rows : Bits} {ss : List Bits}
    (hr : undelimitBlocks rows = some ss) (ns : List ℕ) :
    all2 charge [] (bitEncode ns) rows = true ↔ ns = ss.map cost := by
  have he : undelimitBlocks (bitEncode ns) = some (ns.map bitEncode) :=
    undelimitBlocks_flatten_delimit _
  simp only [all2, he, hr, Bool.and_eq_true, decide_eq_true_eq, List.length_map]
  clear he hr
  induction ns generalizing ss with
  | nil => cases ss <;> simp
  | cons n ns ih =>
    have hn : decodeNat (bitEncode n) = n := Option.some.inj (bitDecode_bitEncode n)
    cases ss with
    | nil => simp
    | cons s ss =>
      have ih' := @ih ss
      simp only [List.length_cons, List.map_cons, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, List.cons.injEq, charge, decide_eq_true_eq, hn] at ih' ⊢
      constructor
      · rintro ⟨hl, h0, hrest⟩
        exact ⟨h0, ih'.mp ⟨by omega, hrest⟩⟩
      · rintro ⟨h0, hrest⟩
        obtain ⟨hl, hr'⟩ := ih'.mpr hrest
        exact ⟨by omega, h0, hr'⟩

private theorem money_iff {rows : Bits} {ss : List Bits}
    (hr : undelimitBlocks rows = some ss) (k money : Bits) :
    (all2 charge [] (afterFrame money) rows = true ∧ total k money = true) ↔
      ∃ ns : List ℕ, money = bitEncode ns ∧ ns.sum = decodeNat k ∧ ns.tail = ss.map cost := by
  rw [total_iff]
  have ht (ns : List ℕ) : afterFrame (bitEncode ns) = bitEncode ns.tail := by
    cases ns with
    | nil => rfl
    | cons n ns => exact afterFrame_delimit (bitEncode n) (bitEncode ns)
  constructor
  · rintro ⟨hc, ns, rfl, hs⟩
    rw [ht, charges_iff hr] at hc
    exact ⟨ns, rfl, hs, hc⟩
  · rintro ⟨ns, rfl, hs, hc⟩
    exact ⟨by rw [ht, charges_iff hr, hc], ns, rfl, hs⟩

private theorem distinct_iff {rows : Bits} {ss : List Bits}
    (hr : undelimitBlocks rows = some ss) :
    countCheck false rows [true, true] = true ↔ ss.Nodup := by
  rw [List.nodup_iff_count_le_one]
  simp only [countCheck, hr, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not,
    List.length_cons, List.length_nil, not_le]
  constructor
  · intro h s
    by_cases hs : s ∈ ss
    · have := h s hs
      omega
    · rw [List.count_eq_zero_of_not_mem hs]
      omega
  · intro h s _
    have := h s
    omega

private theorem pairs_iff {rows : Bits} {n : ℕ} {f : Fin n → Bits}
    (hr : undelimitBlocks rows = some (List.ofFn f)) :
    allF (fun rs s => allF apart s rs) rows rows = true ↔
      ∀ j k, apart (f j) (f k) = true := by
  simp [allF, hr, List.mem_ofFn]

private theorem apart_iff (s t : Bits) :
    apart s t = true ↔ s = t ∨
      (decodeNat (a s) ≠ decodeNat (a t) ∧ decodeNat (b s) ≠ decodeNat (b t)) ∧
      (decodeNat (e s) ≤ decodeNat (r t) ∨ decodeNat (e t) ≤ decodeNat (r s)) := by
  simp [apart, same_iff]

private theorem sound {i : Inst} {x rows money : Bits} (hx : bitDecode x = some i)
    (h : checkRows x rows money = true) : RobotFlowShopUnitTotalTardinessFeasible i := by
  obtain ⟨hp, hk⟩ := decode_pair_fields hx
  have hk' : decodeNat (afterFrame x) = i.2 := Option.some.inj hk
  simp only [checkRows, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hn, ha⟩, hj⟩, hc⟩, ht⟩ := h
  cases hr : undelimitBlocks rows with
  | none => simp [countCheck, hr] at hn
  | some ss =>
    obtain ⟨f, rfl, hv⟩ := (jobs_iff hp hr).mp hj
    have hi := List.nodup_ofFn.mp ((distinct_iff hr).mp hn)
    have hd (j k : Job i) (hne : j ≠ k) :=
      ((apart_iff _ _).mp ((pairs_iff hr).mp ha j k)).resolve_left (hi.ne hne)
    obtain ⟨ns, _, hs, he⟩ := (money_iff hr _ _).mp ⟨hc, ht⟩
    have hsum : ∑ j, cost (f j) ≤ i.2 := by
      have hle : ns.tail.sum ≤ ns.sum := by cases ns <;> simp
      rw [he, List.map_ofFn, List.sum_ofFn, hs, hk'] at hle
      exact hle
    let σ : Fin 2 → Job i → ℕ := fun m j =>
      if m = 0 then decodeNat (a (f j)) else decodeNat (b (f j))
    refine ⟨σ, fun j => decodeNat (r (f j)), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro m
      refine ⟨fun j k heq => ?_, fun _ _ hlt => hlt⟩
      by_contra hne
      have h := (hd j k hne).1
      fin_cases m
      · exact h.1 heq
      · exact h.2 heq
    · intro j
      have h := hv j
      simp only [valid] at h
      change decodeNat (a (f j)) + 1 + (i.1.get j).1 ≤ decodeNat (b (f j))
      omega
    · intro j
      obtain ⟨h₁, h₂, h₃, _⟩ := hv j
      exact ⟨h₁, h₂.le.trans h₃⟩
    · intro j k hne
      simpa only [transportTime, (hv j).2.1, (hv k).2.1] using (hd j k hne).2
    · refine le_trans (Finset.sum_le_sum fun j _ => ?_) hsum
      obtain ⟨_, _, _, hz, hb⟩ := hv j
      change decodeNat (b (f j)) + 1 - (i.1.get j).2 ≤ decodeNat (c (f j))
      omega

private def row (u v w t d : ℕ) : Bits :=
  delimit (encodeNat u) ++ (delimit (encodeNat v) ++ (delimit (encodeNat w) ++
    (delimit (encodeNat (w + t)) ++ (delimit (encodeNat (v + 1 - d)) ++
      encodeNat (d + (v + 1 - d))))))

private theorem row_fields (u v w t d : ℕ) :
    decodeNat (a (row u v w t d)) = u ∧ decodeNat (b (row u v w t d)) = v ∧
    decodeNat (r (row u v w t d)) = w ∧ decodeNat (e (row u v w t d)) = w + t ∧
    cost (row u v w t d) = v + 1 - d ∧
    decodeNat (z (row u v w t d)) = d + (v + 1 - d) := by
  simp [a, b, r, e, cost, c, z, row]

private theorem size_right {α : Type} [BitstringEncoding α] {p : α × ℕ} {x : Bits}
    (hx : bitDecode x = some p) : p.2.size ≤ x.length := by
  obtain ⟨l, u, rfl, _, hu⟩ := decoded_pair_parts hx
  have he : decodeNat u = p.2 := Option.some.inj hu
  have h := length_normalizeNat_le u
  rw [normalizeNat_eq_encode_decode, he, BinaryNatEncoding.length_encodeNat] at h
  rw [List.length_append, length_delimit]
  omega

private theorem data_size {i : Inst} {x : Bits} (hx : bitDecode x = some i) (j : Job i) :
    (dueDate i j + i.2).size ≤ x.length + 1 := by
  have hd : (dueDate i j).size ≤ x.length := by
    have hs := sum_le_of_decode (fun p : ℕ × ℕ => p.2.size)
      (fun _ _ h => size_right h) (decode_pair_fields hx).1
    have h := (List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem i.1 j)
      (f := fun p : ℕ × ℕ => p.2.size))).trans hs
    exact h.trans (by have := length_frames x; omega)
  have h₁ := Nat.size_le.mp hd
  have h₂ := Nat.size_le.mp (size_right hx)
  rw [Nat.size_le, pow_succ]
  omega

private theorem row_length {u v w t d k m : ℕ} (hu : u + 1 ≤ w) (hw : w + t ≤ v)
    (hv : v + 1 - d ≤ k) (hm : (d + k).size ≤ m) :
    (row u v w t d).length ≤ 11 * m + 5 := by
  have bound (n : ℕ) (h : n ≤ d + k) := (Nat.size_le_size h).trans hm
  have h₁ := bound u (by omega)
  have h₂ := bound v (by omega)
  have h₃ := bound w (by omega)
  have h₄ := bound (w + t) (by omega)
  have h₅ := bound (v + 1 - d) (by omega)
  have h₆ := bound (d + (v + 1 - d)) (by omega)
  simp only [row, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  omega

private theorem frames_length (ss : List Bits) (m : ℕ) (h : ∀ s ∈ ss, s.length ≤ m) :
    (frames ss).length ≤ ss.length * (2 * m + 1) := by
  induction ss with
  | nil => simp [frames]
  | cons s ss ih =>
    have ht := ih fun t ht => h t (by simp [ht])
    have hs := h s (by simp)
    change (delimit s ++ frames ss).length ≤ _
    have hm : (ss.length + 1) * (2 * m + 1) = ss.length * (2 * m + 1) + (2 * m + 1) :=
      Nat.succ_mul _ _
    rw [List.length_append, length_delimit, List.length_cons, hm]
    omega

private theorem complete {i : Inst} {x : Bits} (hx : bitDecode x = some i)
    (h : RobotFlowShopUnitTotalTardinessFeasible i) :
    ∃ w : Bits, w.length ≤ 2 * (x.length * (2 * (11 * (x.length + 1) + 5) + 1)) + 1 +
      (x.length + 1) * (2 * x.length + 1) ∧ verify (x, w) = true := by
  obtain ⟨σ, ρ, ⟨⟨hm, _⟩, ht, hr⟩, hs⟩ := h
  let f (j : Job i) := row (σ 0 j) (σ 1 j) (ρ j) (transportTime i j) (dueDate i j)
  have fields (j : Job i) := row_fields (σ 0 j) (σ 1 j) (ρ j) (transportTime i j) (dueDate i j)
  have ha (j : Job i) : decodeNat (a (f j)) = σ 0 j := (fields j).1
  have hb (j : Job i) : decodeNat (b (f j)) = σ 1 j := (fields j).2.1
  have hw (j : Job i) : decodeNat (r (f j)) = ρ j := (fields j).2.2.1
  have he (j : Job i) : decodeNat (e (f j)) = ρ j + transportTime i j := (fields j).2.2.2.1
  have hc (j : Job i) : cost (f j) = σ 1 j + 1 - dueDate i j := (fields j).2.2.2.2.1
  have hinj : Function.Injective f := by
    intro j k hjk
    apply (hm 0).1
    rw [← ha, ← ha, hjk]
  let ss := List.ofFn f
  let cs := ss.map cost
  let ns := (i.2 - cs.sum) :: cs
  have hcs : cs.sum ≤ i.2 := by
    simpa only [cs, ss, List.map_ofFn, List.sum_ofFn, Function.comp_apply, hc] using
      (show ∑ j, cost (f j) ≤ i.2 by simpa only [hc] using hs)
  have hns : ns.sum = i.2 := by simp [ns, Nat.sub_add_cancel hcs]
  refine ⟨delimit (frames ss) ++ bitEncode ns, ?_, ?_⟩
  · have hj := decoded_fst_list_length_le hx
    have hrows : (frames ss).length ≤ x.length * (2 * (11 * (x.length + 1) + 5) + 1) := by
      apply le_trans (frames_length ss (11 * (x.length + 1) + 5) ?_)
      · exact Nat.mul_le_mul_right _ (by simpa [ss] using hj)
      intro s hmem
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmem
      have hjc := (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)).trans hs
      exact row_length (ht j).1 (ht j).2 hjc (data_size hx j)
    have hn : (bitEncode ns).length ≤ (x.length + 1) * (2 * x.length + 1) := by
      refine (list_nat_encode_length_le ns x.length ?_).trans (Nat.mul_le_mul_right _ ?_)
      · intro n hn
        exact (Nat.size_le_size ((List.le_sum_of_mem hn).trans hns.le)).trans (size_right hx)
      · simpa [ns, cs, ss] using hj
    rw [List.length_append, length_delimit]
    omega
  · have hd : undelimitBlocks (frames ss) = some (List.ofFn f) :=
      undelimitBlocks_flatten_delimit _
    obtain ⟨hp, hk⟩ := decode_pair_fields hx
    have hk' : decodeNat (afterFrame x) = i.2 := Option.some.inj hk
    simp only [verify, hx, Option.isSome_some, Bool.true_and, firstFrame_delimit,
      afterFrame_delimit, checkRows, Bool.and_eq_true]
    rw [and_assoc]
    refine ⟨⟨⟨(distinct_iff hd).mpr (List.nodup_ofFn.mpr hinj), (pairs_iff hd).mpr ?_⟩,
      (jobs_iff hp hd).mpr ⟨f, rfl, ?_⟩⟩, (money_iff hd _ _).mpr ⟨ns, rfl, hns.trans hk'.symm,
        rfl⟩⟩
    · intro j k
      rw [apart_iff, ha, ha, hb, hb, he, he, hw, hw]
      by_cases hjk : j = k
      · exact Or.inl (congrArg f hjk)
      · exact Or.inr ⟨⟨(hm 0).1.ne hjk, (hm 1).1.ne hjk⟩, hr j k hjk⟩
    · intro j
      have hz : decodeNat (z (f j)) = dueDate i j + (σ 1 j + 1 - dueDate i j) :=
        (fields j).2.2.2.2.2
      unfold valid
      rw [ha, hw, he, hb, hz]
      refine ⟨(ht j).1, rfl, (ht j).2, ?_, by omega⟩
      exact congrArg (dueDate i j + ·) (hc j)

end Helpers

open Polynomial BitstringEncoding in
/-- **F2;R1|p_ij=1;t_i|ΣT_i belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem robotFlowShopUnitTotalTardiness_mem_NP :
    robotFlowShopUnitTotalTardinessDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨C 2 * (X * (C 2 * (C 11 * (X + 1) + C 5) + 1)) + 1 +
    (X + 1) * (C 2 * X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [robotFlowShopUnitTotalTardinessDec, hx, verify]
  | some i =>
    simp only [robotFlowShopUnitTotalTardinessDec, hx, decide_eq_true_eq, WellFormed,
      true_and, eval_add, eval_mul, eval_C, eval_X, eval_one]
    refine ⟨complete hx, ?_⟩
    rintro ⟨w, _, hw⟩
    exact sound hx (Bool.and_eq_true_iff.mp hw).2

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitTotalTardiness
