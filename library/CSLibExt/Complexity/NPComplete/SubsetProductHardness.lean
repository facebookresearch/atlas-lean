/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SubsetProductDefs
public import CSLibExt.Computability.Complexity.Karp.SubsetSum
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Logic.Godel.GodelBetaFunction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# SUBSET SUM reduces to SUBSET PRODUCT

We prove the polynomial-time many-one reduction via coprime weights for VERTEX COVER.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SubsetProduct

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyDecode polyEncode polySize)

/-! ### Coprime labels for the columns of the VERTEX COVER reduction -/

-- The last label counts vertices. The other m labels count incidences and slack on each pair.
private def label (m q : ℕ) := (q + 1) * m.factorial + 1

private theorem label_gt (m q : ℕ) : 1 < label m q := by
  have := Nat.factorial_pos m
  unfold label
  exact Nat.lt_add_of_pos_left (by positivity)

private theorem column_le {m : ℕ} {d e : ℕ → ℕ}
    (h : ∏ q ∈ Finset.range (m + 1), label m q ^ d q =
      ∏ q ∈ Finset.range (m + 1), label m q ^ e q) {i : ℕ} (hi : i ≤ m) : d i ≤ e i := by
  have hi' := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  have hd := Finset.dvd_prod_of_mem (fun q => label m q ^ d q) hi'
  rw [h, ← Finset.prod_erase_mul _ _ hi'] at hd
  apply (Nat.pow_dvd_pow_iff_le_right (label_gt m i)).mp
  refine Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_prod_right_iff.mpr ?_) hd
  intro j hj
  obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
  rw [Finset.mem_range] at hj
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.pow_right
  rcases lt_or_gt_of_ne hne with hji | hij
  · exact (Nat.coprime_mul_succ (Nat.dvd_factorial (by omega) (by omega))).symm
  · exact Nat.coprime_mul_succ (Nat.dvd_factorial (by omega) (by omega))

private def code (m k : ℕ) (d : ℕ → ℕ) :=
  label m m ^ k * ∏ q ∈ Finset.range m, label m q ^ d q

private theorem code_eq_iff {m a b : ℕ} {d e : ℕ → ℕ} :
    code m a d = code m b e ↔ a = b ∧ ∀ q < m, d q = e q := by
  have expand (k : ℕ) (f : ℕ → ℕ) : code m k f =
      ∏ q ∈ Finset.range (m + 1), label m q ^ (if q = m then k else f q) := by
    rw [code, mul_comm, Finset.prod_range_succ, ite_eq_left rfl]
    refine congrArg (· * label m m ^ k) (Finset.prod_congr rfl fun q hq => ?_)
    rw [ite_eq_right (Finset.mem_range.mp hq).ne]
  constructor
  · intro h
    rw [expand, expand] at h
    have he (i : ℕ) (hi : i ≤ m) := le_antisymm (column_le h hi) (column_le h.symm hi)
    exact ⟨by simpa using he m le_rfl, fun i hi => by simpa [hi.ne] using he i hi.le⟩
  · rintro ⟨rfl, he⟩
    exact congrArg (label m m ^ a * ·) (Finset.prod_congr rfl fun q hq => by
      rw [he q (Finset.mem_range.mp hq)])

-- Each item (unlike the target) has only digits 0 and 1 in base 4, so read the even bits.
private def row (m : ℕ) (w : Bits) :=
  ∏ q ∈ Finset.range (m + 1), if w.getD (2 * q) false then label m q else 1

private theorem even_bit (w : Bits) (q : ℕ) :
    (w.flatMap (fun b => [b, false]) ++ [true]).getD (2 * q) false =
      (w ++ [true]).getD q false := by
  induction w generalizing q with
  | nil =>
    cases q with
    | zero => rfl
    | succ q => rw [Nat.mul_succ]; rfl
  | cons b w ih =>
    cases q with
    | zero => rfl
    | succ q => rw [Nat.mul_succ]; exact ih q

private theorem vertex_row (n : ℕ) (bits : Bits) (v : ℕ) :
    row (pairs n).length (encodeNat (vtxNum n bits v)) =
      label (pairs n).length (pairs n).length * ∏ q ∈ Finset.range (pairs n).length,
        label (pairs n).length q ^ (if touches n bits v q then 1 else 0) := by
  let m := (pairs n).length
  let w := (List.range m).map (touches n bits v)
  have hw : w.length = m := by simp [w]
  rw [row, EmitSS.vtxNum_eq_bitsVal, EmitSS.encodeNat_bitsVal _ (by simp),
    Finset.prod_range_succ, mul_comm]
  have ht : (w.flatMap (fun b => [b, false]) ++ [true]).getD (2 * m) false = true := by
    rw [even_bit, List.getD_append_right _ _ _ _ hw.le, hw, Nat.sub_self]
    rfl
  rw [ite_eq_left ht]
  refine congrArg (label m m * ·) (Finset.prod_congr rfl fun q hq => ?_)
  have hq' : q < m := Finset.mem_range.mp hq
  rw [even_bit w q, List.getD_append _ _ _ _ (by omega : q < w.length),
    EmitSS.getD_map_range _ hq']
  cases touches n bits v q <;> simp

private theorem edge_row (m : ℕ) (bits : Bits) (q : ℕ) (hq : q < m) :
    row m (encodeNat (edgeNum bits q)) = if bits.getD q false then label m q else 1 := by
  unfold edgeNum row pairDigit
  split
  · rw [show 4 ^ q = 2 ^ (2 * q) by rw [pow_mul]; rfl, Emit3.encodeNat_two_pow]
    refine (Finset.prod_eq_single_of_mem q (Finset.mem_range.mpr (by omega)) ?_).trans ?_
    · intro j _ hj
      rw [ite_eq_right]
      rcases lt_or_gt_of_ne hj with h | h
      · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_replicate _ (by omega)]
        decide
      · rw [List.getD_eq_default _ _ (by simp; omega)]
        decide
    · rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.sub_self]
      rfl
  · change (∏ j ∈ Finset.range (m + 1), if ([] : Bits).getD (2 * j) false then label m j
      else 1) = 1
    simp

private def weight (m a : ℕ) := row m (encodeNat a)

private theorem product_columns (n : ℕ) (bits : Bits) (S F : Finset ℕ)
    (hF : F ⊆ Finset.range (pairs n).length) :
    (∏ v ∈ S, weight (pairs n).length (vtxNum n bits v)) *
        (∏ q ∈ F, weight (pairs n).length (edgeNum bits q)) =
      code (pairs n).length S.card fun q =>
        (∑ v ∈ S, if touches n bits v q then 1 else 0) +
          if q ∈ F ∧ bits.getD q false then 1 else 0 := by
  let m := (pairs n).length
  have edges : (∏ q ∈ F, weight m (edgeNum bits q)) = ∏ q ∈ Finset.range m,
      label m q ^ (if q ∈ F ∧ bits.getD q false then 1 else 0) := by
    refine Eq.trans ?_ (Finset.prod_subset hF ?_)
    · apply Finset.prod_congr rfl
      intro q hq
      rw [weight, edge_row m bits q (Finset.mem_range.mp (hF hq))]
      cases bits.getD q false <;> simp [hq]
    · intro q _ hq
      simp [hq]
  rw [edges]
  simp only [weight, vertex_row, Finset.prod_mul_distrib, Finset.prod_const, code, pow_add]
  rw [Finset.prod_comm (s := S), mul_assoc]
  simp only [Finset.prod_pow_eq_pow_sum, m]

-- Compare on the same sublist: the low columns have at most two endpoints and one slack
-- digit, so the base-4 expansion is carry-free. The top column has no such bound.
private theorem hit_iff {n k : ℕ} {bits : Bits} {l : List ℕ} (hl : l.Sublist (ssNums n bits)) :
    l.sum = ssTarget k n bits ↔ (l.map (weight (pairs n).length)).prod =
      code (pairs n).length k (fun q => if bits.getD q false then 2 else 0) := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.sublist_append_iff.mp hl
  obtain ⟨vs, hv, rfl⟩ := List.sublist_map_iff.mp h₁
  obtain ⟨qs, hq, rfl⟩ := List.sublist_map_iff.mp h₂
  have hF : qs.toFinset ⊆ Finset.range (pairs n).length := fun q h =>
    Finset.mem_range.mpr (List.mem_range.mp (hq.subset (List.mem_toFinset.mp h)))
  have dv := List.nodup_range.sublist hv
  have dq := List.nodup_range.sublist hq
  rw [List.sum_append, ← List.sum_toFinset _ dv, ← List.sum_toFinset _ dq,
    sum_vtxNum_add_sum_edgeNum hF, ssTarget_eq, List.map_append, List.prod_append,
    List.map_map, List.map_map, ← List.prod_toFinset _ dv, ← List.prod_toFinset _ dq]
  simp only [Function.comp_def]
  rw [product_columns _ _ _ _ hF, code_eq_iff, add_sum_digits_eq_iff]
  · intro q h
    rw [sum_touches_eq h]
    split_ifs <;> omega
  · intro q _
    split <;> decide

private def target (k : ℕ) (bits : Bits) :=
  code bits.length k (fun q => if bits.getD q false then 2 else 0)

private theorem correct_rows (k n : ℕ) (bits : Bits) (hb : bits.length = (pairs n).length) :
    subsetSumDec (encodeSS (ssNums n bits) (ssTarget k n bits)) =
      subsetProductDec (bitEncode ((ssNums n bits).map (weight bits.length), target k bits)) := by
  have hw : WellFormed ((ssNums n bits).map (weight bits.length), target k bits) := by
    intro a ha
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
    unfold weight row
    refine Finset.prod_pos fun q _ => ?_
    split
    · exact lt_trans Nat.zero_lt_one (label_gt _ _)
    · exact Nat.zero_lt_one
  have dec (i : SubsetProductInstance) :
      subsetProductDec (bitEncode i) = true ↔ WellFormed i ∧ SubsetProductFeasible i := by
    simp [subsetProductDec, bitDecode_bitEncode]
  rw [Bool.eq_iff_iff, subsetSumDec_encodeSS_eq_true, dec, and_iff_right hw]
  simp only [SubsetProductFeasible, target, hb]
  constructor
  · rintro ⟨l, hl, he⟩
    exact ⟨_, hl.map _, (hit_iff hl).mp he⟩
  · rintro ⟨w, hw', he⟩
    obtain ⟨l, hl, rfl⟩ := List.sublist_map_iff.mp hw'
    exact ⟨_, hl, (hit_iff hl).mpr he⟩

/-! ### Multiplying a list of binary factors in polynomial time -/

-- The first frame contains the unprocessed list. Consuming the next factor pays for
-- the increase in the width of the accumulator, even when the input is not canonical.
private def multiplyStep (s : Bits) : Bits :=
  let xs := firstFrame s
  if xs.isEmpty then s else
    delimit (afterFrame xs) ++ encodeNat (decodeNat (firstFrame xs) * decodeNat (afterFrame s))

private theorem multiply_bound (s : Bits) : (multiplyStep s).length ≤ s.length + 3 := by
  have hm (x y : Bits) : (encodeNat (decodeNat x * decodeNat y)).length ≤
      (x.length + 1) + (y.length + 1) := by
    have hx := length_normalizeNat_le x
    have hy := length_normalizeNat_le y
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at hx hy
    rw [BinaryNatEncoding.length_encodeNat, Nat.size_le, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp hx) (Nat.size_le.mp hy)
  have := hm (firstFrame (firstFrame s)) (afterFrame s)
  have := length_frames s
  have := length_frames (firstFrame s)
  simp only [multiplyStep]
  split
  · omega
  · rw [List.length_append, length_delimit]
    omega

private theorem multiply_run (xs : List ℕ) (a t : ℕ) (ht : xs.length ≤ t) :
    afterFrame (multiplyStep^[t] (delimit (bitEncode xs) ++ encodeNat a)) =
      encodeNat (xs.prod * a) := by
  induction xs generalizing a t with
  | nil =>
    rw [Function.iterate_fixed (f := multiplyStep) (by
      simp [multiplyStep, show bitEncode ([] : List ℕ) = [] from rfl])]
    simp
  | cons x xs ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      have he : bitEncode (x :: xs) = delimit (encodeNat x) ++ bitEncode xs := rfl
      have step : multiplyStep (delimit (bitEncode (x :: xs)) ++ encodeNat a) =
          delimit (bitEncode xs) ++ encodeNat (x * a) := by
        simp [multiplyStep, he, SSVerify.delimit_ne_nil, decode_encodeNat]
      rw [Function.iterate_succ_apply, step, ih _ t (by simpa using ht), List.prod_cons,
        mul_left_comm, mul_assoc]

private theorem polyProduct {f : Bits → List ℕ}
    (hf : IsPolyTime fun s => bitEncode (f s)) : IsPolyTime fun s => encodeNat (f s).prod := by
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have hs : IsPolyTime multiplyStep :=
    polyIte (polyFirstFrame.comp polyIsEmpty) hid
      (polyPack (polyFirstFrame.comp polyAfterFrame)
        (polyEncodeMul (polyFirstFrame.comp polyFirstFrame) polyAfterFrame))
  have loop := hs.iterate 9 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := multiply_bound s
    omega
  have h := (polyPack hf (polyConst (encodeNat 1))).comp (loop.comp polyAfterFrame)
  convert h using 2 with s
  simp only [Function.comp_apply]
  rw [multiply_run _ _ _ ?_, mul_one]
  have hl := length_le_length_flatten_delimit ((f s).map bitEncode)
  rw [List.length_map] at hl
  change (f s).length ≤ (bitEncode (f s)).length at hl
  rw [length_bitEncode_bits, List.length_append, length_delimit]
  omega

private theorem polyRangeProduct {n : Bits → ℕ} {f : Bits → ℕ → ℕ}
    (hn : IsPolyTime fun x => List.replicate (n x) false)
    (hf : IsPolyTime fun s => encodeNat (f (afterFrame s) (firstFrame s).length)) :
    IsPolyTime fun x => encodeNat (∏ q ∈ Finset.range (n x), f x q) := by
  have h := polyFlatMapRange (f := fun x i => delimit (encodeNat (f x i))) hn (hf.comp polyDelimit)
  have hh : IsPolyTime fun x => bitEncode ((List.range (n x)).map (f x)) := by
    simpa only [bitEncode_eq_flatMap, List.flatMap_map, BinaryNatEncoding.bitEncode_nat] using h
  simpa only [← List.prod_toFinset _ List.nodup_range, List.toFinset_range] using polyProduct hh

/-! ### Computing labels, rows and the target -/

private theorem binaryLength {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => encodeNat (f s).length := by
  convert (hf.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame using 2 with s
  simpa using (firstFrame_delimit (encodeNat (f s).length) []).symm

private theorem polyLookup {w : Bits → Bits} {i : Bits → ℕ} (hw : IsPolyTime w)
    (hi : IsPolyTime fun s => encodeNat (i s)) :
    IsPolyTime fun s => (w s).getD (i s) false := by
  convert polyHead (polyFrameAt hi (hw.comp polyEncode)) using 2 with s
  change _ = (frameAt (encodeNat (i s)) (((w s).map bitEncode).map delimit).flatten).headD false
  rw [frameAt, undelimitBlocks_flatten_delimit]
  simp only [decode_encodeNat, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (w s)[i s]? <;> rfl

private theorem polyLabel {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => encodeNat (label (u s).length (v s).length) := by
  have succ {w : Bits → Bits} (hw : IsPolyTime w) :
      IsPolyTime fun s => encodeNat ((w s).length + 1) := by
    simpa using binaryLength (polyAppend hw (polyConst [false]))
  have fact : IsPolyTime fun s => encodeNat (u s).length.factorial := by
    simp_rw [← Finset.prod_range_add_one_eq_factorial]
    exact polyRangeProduct (f := fun _ q => q + 1)
      (by simpa [Function.comp_def] using hu.comp (polySize Polynomial.X)) (succ polyFirstFrame)
  simpa only [decode_encodeNat, label] using
    polyEncodeAdd (polyEncodeMul (succ hv) fact) (polyConst (encodeNat 1))

private theorem polyRow {u w : Bits → Bits} (hu : IsPolyTime u) (hw : IsPolyTime w) :
    IsPolyTime fun s => encodeNat (row (u s).length (w s)) := by
  unfold row
  refine polyRangeProduct (n := fun s => (u s).length + 1)
    (f := fun s q => if (w s).getD (2 * q) false then label (u s).length q else 1) ?_ ?_
  · simpa [Function.comp_def] using (polyAppend hu (polyConst [false])).comp (polySize Polynomial.X)
  · have hd : IsPolyTime fun s => encodeNat (2 * (firstFrame s).length) := by
      simpa [two_mul] using binaryLength (polyAppend polyFirstFrame polyFirstFrame)
    have h := polyIte (polyLookup (polyAfterFrame.comp hw) hd)
      (polyLabel (polyAfterFrame.comp hu) polyFirstFrame) (polyConst (encodeNat 1))
    convert h using 2 with s
    simp only [Function.comp_apply]
    split <;> rfl

private theorem polyTarget {u b : Bits → Bits} (hu : IsPolyTime u) (hb : IsPolyTime b) :
    IsPolyTime fun s => encodeNat (target (u s).length (b s)) := by
  have count : IsPolyTime fun s => encodeNat (label (b s).length (b s).length ^ (u s).length) := by
    have h := polyRangeProduct (n := fun s => (u s).length)
      (f := fun s _ => label (b s).length (b s).length)
      (by simpa [Function.comp_def] using hu.comp (polySize Polynomial.X))
      (polyAfterFrame.comp (polyLabel hb hb))
    simpa using h
  have edges : IsPolyTime fun s => encodeNat (∏ q ∈ Finset.range (b s).length,
      label (b s).length q ^ (if (b s).getD q false then 2 else 0)) := by
    refine polyRangeProduct (n := fun s => (b s).length)
      (f := fun s q => label (b s).length q ^ (if (b s).getD q false then 2 else 0))
      (by simpa [Function.comp_def] using hb.comp (polySize Polynomial.X)) ?_
    have hl := polyLabel (polyAfterFrame.comp hb) polyFirstFrame
    have h := polyIte (polyLookup (polyAfterFrame.comp hb) (binaryLength polyFirstFrame))
      (polyEncodeMul hl hl) (polyConst (encodeNat 1))
    convert h using 2 with s
    simp only [Function.comp_apply, decode_encodeNat]
    split <;> simp [pow_two]
  simpa only [target, code, decode_encodeNat] using polyEncodeMul count edges

private def rows (m : ℕ) (xs : Bits) : Bits :=
  (List.range (marks [false] xs).length).flatMap fun i =>
    delimit (encodeNat (row m (frameAt (encodeNat i) xs)))

private theorem polyRows {b xs : Bits → Bits} (hb : IsPolyTime b) (hx : IsPolyTime xs) :
    IsPolyTime fun s => rows (b s).length (xs s) := by
  have hcount : IsPolyTime fun s => marks [false] (xs s) := hx.comp (polyBlocks _ _ _)
  refine polyFlatMapRange (n := fun s => (marks [false] (xs s)).length)
    (f := fun s i => delimit (encodeNat (row (b s).length (frameAt (encodeNat i) (xs s)))))
    (by simpa [Function.comp_def] using hcount.comp (polySize Polynomial.X)) ?_
  exact (polyRow (polyAfterFrame.comp hb)
    (polyFrameAt (binaryLength polyFirstFrame) (polyAfterFrame.comp hx))).comp polyDelimit

private theorem rows_encode (m : ℕ) (as : List ℕ) :
    rows m (bitEncode as) = bitEncode (as.map (weight m)) := by
  let ws := as.map encodeNat
  have h : bitEncode as = (ws.map delimit).flatten := rfl
  rw [rows, h, marks_frames, List.flatten_replicate_singleton, List.length_replicate]
  simp only [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
  rw [← List.flatMap_map (fun i => ws.getD i []) (fun w => delimit (encodeNat (row m w))),
    EmitClique.map_getD_range]
  simp only [ws, bitEncode_eq_flatMap, BinaryNatEncoding.bitEncode_nat, List.flatMap_map, weight]

/-! ### The map on all bit strings -/

-- Read the unary k directly, skipping n. `reduceSS` performs the validity check.
private def projectStep : Option Bool → Bool → Option Bool × Bits
  | some true, true => (some true, [true, false])
  | some true, false => (some false, [false])
  | some false, b => (if b then some false else none, [])
  | none, b => (none, [b])

private def project := scan projectStep (fun _ => []) (some true)

private theorem project_kg (k n : ℕ) (bits : Bits) :
    project (encodeKG k n bits) = delimit (List.replicate k false) ++ bits := by
  have copy : scan projectStep (fun _ => []) none bits = bits := by
    induction bits <;> simp_all [scan, projectStep]
  have skip : scan projectStep (fun _ => []) (some false) (List.replicate n true ++ false :: bits)
      = bits := by
    induction n <;> simp_all [List.replicate_succ, scan, projectStep]
  unfold project encodeKG
  induction k <;> simp_all [List.replicate_succ, scan, projectStep, delimit]

-- On malformed graph inputs `reduceSS` returns the empty list with target 1. Reject any
-- such list with nonzero target; a valid empty list with target 0 must still be accepted.
private def transform (p y : Bits) : Bits :=
  if (afterFrame y).isEmpty && !(firstFrame y).isEmpty then [] else
    delimit (rows (afterFrame p).length (afterFrame y)) ++
      encodeNat (target (firstFrame p).length (afterFrame p))

private theorem polyTransform : IsPolyTime fun x => transform (project x) (reduceSS x) := by
  have hp : IsPolyTime project := polyScan _ _ _
  have hx := isPolyTime_reduceSS.comp polyAfterFrame
  have hb := hp.comp polyAfterFrame
  exact polyIte (IsPolyTime.combine (fun a b => a && !b) (hx.comp polyIsEmpty)
    ((isPolyTime_reduceSS.comp polyFirstFrame).comp polyIsEmpty)) (polyConst [])
    (polyPack (polyRows hb hx) (polyTarget (hp.comp polyFirstFrame) hb))

private theorem transform_correct (x : Bits) :
    vertexCoverDec x = subsetProductDec (transform (project x) (reduceSS x)) := by
  have reject : subsetProductDec [] = false := by
    have h : bitDecode (α := SubsetProductInstance) [] = none := rfl
    simp [subsetProductDec, h]
  have bad (p : Bits) : subsetSumDec noSS = subsetProductDec (transform p noSS) := by
    rw [subsetSumDec_noSS]
    exact reject.symm
  rw [vertexCoverDec_eq_subsetSumDec_reduceSS]
  unfold reduceSS
  split
  next k n bits hx =>
    split
    next hb =>
      rw [decodeKG_eq_some_iff] at hx
      subst x
      have enc (as : List ℕ) (t : ℕ) : encodeSS as t = delimit (encodeNat t) ++ bitEncode as := by
        simp [encodeSS, bitEncode_eq_flatMap]
      rw [project_kg, transform]
      simp only [enc, afterFrame_delimit, firstFrame_delimit, List.length_replicate, rows_encode]
      split
      next h =>
        obtain ⟨hl, ht⟩ := Bool.and_eq_true_iff.mp h
        have he : ssNums n bits = [] := by
          have hnil : bitEncode (ssNums n bits) = bitEncode ([] : List ℕ) := List.isEmpty_iff.mp hl
          simpa only [bitDecode_bitEncode, Option.some.injEq] using
            congrArg (bitDecode (α := List ℕ)) hnil
        have ht' : ssTarget k n bits ≠ 0 := by simpa [Emit3.encodeNat_eq_nil] using ht
        rw [← enc, reject, Bool.eq_false_iff, ne_eq, subsetSumDec_encodeSS_eq_true, he]
        rintro ⟨l, hl', hs⟩
        rw [List.sublist_nil.mp hl', List.sum_nil] at hs
        exact ht' hs.symm
      · rw [← enc]
        exact correct_rows k n bits hb
    · exact bad _
  · exact bad _

/-- **SUBSET SUM reduces to SUBSET PRODUCT.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), SUBSET PRODUCT. -/
public theorem subsetSumDec_polyManyOneRed_subsetProduct :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.subsetSumDec subsetProductDec :=
  (vertexCoverDec_npHard _ subsetSumDec_mem_NP).trans ⟨_, polyTransform, transform_correct⟩

end MetaMathlibExt.Complexity.NPComplete.SubsetProduct
